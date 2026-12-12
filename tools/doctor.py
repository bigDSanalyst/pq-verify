#!/usr/bin/env python3
"""Is the pinned vector bundle sound, and is a NIST update safe to pin?

Run it when the watcher reports that NIST changed a vector file, and any time
you want to know the state of the pinned vectors. By default it reads and
writes nothing but a scratch directory; only `--apply` changes the repository.

  python3 tools/doctor.py                  the pinned bundle, offline
  python3 tools/doctor.py --candidate      fetch what NIST changed and test it
  python3 tools/doctor.py --candidate-dir D   the same, from files already on disk
  python3 tools/doctor.py --candidate --apply   re-pin, unless a check refuses it
                                           (--help lists them, under --apply)

WHAT IT MAY AND MAY NOT DO
  It computes; it does not advise. Every line is derived from the bundle, the
  manifest, the watcher's state and the suites it runs, so a green check never
  asserts something it did not compute. An agent should run doctor and report
  what it returns (`--json`), not read the vector files and narrate them.

  Rules are imported, not restated: key sizes come from pq_verify.core, the
  tracked file list and fingerprints from tools/check_vectors.py. A rule stated
  twice is a rule that will disagree with itself.

WHY IT EXISTS
  pq-verify 2.8.0 shipped NIST vectors whose invalid ML-KEM keys were 416
  bytes over length, so every "invalid key" check passed on length alone. NIST
  had already fixed it; the bundle was never re-cut, and nothing ran the checks
  a re-pin needs. Each check below is one of those steps.

STATUSES
  ok      nothing owed
  DECIDE  a decision is owed, not a fault: typically "NIST moved; wait or pin"
  WARN    works, but something is unfinished or could not be confirmed
  BLOCK   wrong now: do not pin, or the pinned bundle itself is unsound

EXIT
  0  no BLOCK        1  at least one BLOCK        2  could not run
"""
import argparse
import contextlib
import datetime
import gzip
import hashlib
import io
import json
import os
import shutil
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))
sys.path.insert(0, str(REPO / "tools"))
import check_vectors as W                                     # noqa: E402
from pq_verify.core import _VECTOR_BUNDLES, _bundle_name      # noqa: E402

OK, DECIDE, WARN, BLOCK = "ok", "DECIDE", "WARN", "BLOCK"
STABLE_DAYS = 14          # NIST has reverted files within a day; wait this long
REFERENCES = ("kyber-py", "dilithium-py", "slh-dsa")
SUITES = {                # the runner for each vector directory prefix: module, function
    "ML-KEM": ("pq_verify.core", "pqverify_acvp"),
    "ML-DSA": ("pq_verify.core", "pqverify_mldsa_acvp"),
    "SLH-DSA": ("pq_verify.core", "pqverify_slhdsa_acvp"),
    "LMS": ("pq_verify.hbs_suite", "pqverify_lms_acvp"),
}
# A candidate file that does not have the form the checks read stops them with
# one of these; it is reported (BLOCK), not raised.
_MALFORMED = (AttributeError, IndexError, KeyError, TypeError, ValueError)
SUITE_SIGGEN = {"SLH-DSA": "SLH-DSA-sigGen-"}   # opt-in groups a re-pin must run


class Check:
    """One computed finding. `fix` is a command or an act, never an opinion.

    `repairs`, on a BLOCK of the pinned bundle, names the files whose re-pin
    repairs it: --apply lets that BLOCK through only when the candidate
    replaces every one of them. A BLOCK without it refuses --apply."""

    def __init__(self, key, status, headline, detail="", fix="", repairs=None):
        self.key, self.status = key, status
        self.headline, self.detail, self.fix = headline, detail, fix
        self.repairs = frozenset(repairs) if repairs else None

    def as_dict(self):
        return {"check": self.key, "status": self.status, "headline": self.headline,
                "detail": self.detail, "fix": self.fix}


# ─────────────────────────────── inputs ───────────────────────────────

def paths(repo):
    v = Path(repo) / "pq_verify" / "vectors"
    t = Path(repo) / "tools" / "vector_state"
    return {"bundle": v / "acvp_vectors.json.gz", "manifest": v / "MANIFEST.json",
            "bundles": {name: v / name for name in _VECTOR_BUNDLES},
            "baseline": t / "baseline.json", "history": t / "history.json"}


def load_json(p, default=None):
    try:
        with open(p) as fh:
            return json.load(fh)
    except (OSError, ValueError):
        return default


def load_bundle(p):
    """One archive, or every archive when given paths()["bundles"], merged:
    {"DIR/file.json": parsed JSON, or NIST's text verbatim}. A missing
    archive contributes nothing, so check_manifest names what it lacked."""
    if isinstance(p, dict):
        out = {}
        for q in p.values():
            if Path(q).exists():
                out.update(load_bundle(q))
        return out
    with gzip.open(p, "rt") as fh:
        return json.load(fh)


def raw_of(entry):
    """The bytes a bundle entry stands for: verbatim entries are NIST's file
    text; parsed ones are re-serialised (their sha256 is not NIST's)."""
    return entry.encode() if isinstance(entry, str) else json.dumps(entry).encode()


def doc_of(entry):
    return json.loads(entry) if isinstance(entry, str) else entry


def write_bundle(path, entries, verbatim):
    """Deterministic: the same entries give byte-identical archives."""
    with open(path, "wb") as fh:
        with gzip.GzipFile(filename=Path(path).name[:-3], mode="wb", fileobj=fh,
                           mtime=0, compresslevel=9) as g:
            g.write(json.dumps(entries, separators=(",", ":"),
                               sort_keys=verbatim).encode())


def tracked():
    return [f"{d}/{f}" for d, files in W.TARGETS.items() for f in files]


# ─────────────────────────────── checks ───────────────────────────────

def check_manifest(bundle, manifest):
    """The manifest is what the watcher and every report cite; it must cover
    the bundle exactly and say which NIST commit each file came from."""
    missing = sorted(set(bundle) - set(manifest))
    extra = sorted(set(manifest) - set(bundle))
    nocommit = sorted(k for k, v in manifest.items() if not v.get("nist_commit"))
    # Verbatim entries are NIST's bytes, so their digest is checkable offline.
    altered = sorted(k for k, v in bundle.items() if isinstance(v, str) and k in manifest
                     and (hashlib.sha256(v.encode()).hexdigest() != manifest[k]["sha256"]
                          or len(v.encode()) != manifest[k]["bytes"]))
    if not (missing or extra or nocommit or altered):
        verbatim = sum(isinstance(v, str) for v in bundle.values())
        return Check("manifest", OK,
                     f"MANIFEST.json covers all {len(bundle)} bundled files, "
                     f"each with its NIST commit"
                     + (f"; {verbatim} verbatim file(s) match their sha256"
                        if verbatim else ""))
    parts = []
    if missing:
        parts.append(f"bundled but not in the manifest: {', '.join(missing)}")
    if extra:
        parts.append(f"in the manifest but not bundled: {', '.join(extra)}")
    if nocommit:
        parts.append(f"no nist_commit recorded: {', '.join(nocommit)}")
    if altered:
        parts.append(f"content differs from its pinned sha256: {', '.join(altered)}")
    # A re-pin rewrites a file's manifest entry, commit included, and a
    # verbatim file's text; it never reviews a file the manifest lacks, nor
    # puts one it only names through the suites.
    repairs = None if (missing or extra) else set(altered) | set(nocommit)
    return Check("manifest", BLOCK, "MANIFEST.json does not describe the bundle",
                 "; ".join(parts) + ". Reports cite the manifest as the vector "
                 "revision, so they would name vectors that were not used.",
                 "for each file listed, record its NIST commit (find it with "
                 "git -C ACVP-Server log -1 -- gen-val/json-files/<file>); "
                 "--apply fills the manifest only for files it re-pins",
                 repairs=repairs)


def check_watched(bundle):
    """The bundle must be the files the watcher tracks, no more and no fewer:
    one it does not track can change upstream with nobody told, and one it
    tracks that is not bundled is a file no suite reads. With neither archive
    there, the manifest check has nothing to compare and used to pass."""
    unwatched = sorted(set(bundle) - set(tracked()))
    unbundled = sorted(set(tracked()) - set(bundle))
    if not unwatched and not unbundled:
        return Check("watched", OK,
                     f"the bundle holds the {len(bundle)} files the watcher tracks, and no other")
    if unwatched and not unbundled:
        return Check("watched", BLOCK,
                     f"{len(unwatched)} bundled file(s) the watcher never checks",
                     ", ".join(unwatched) + " can change upstream with nobody told.",
                     "add them to TARGETS in tools/check_vectors.py")
    heads, why = [], []
    if unbundled:
        heads.append(f"{len(unbundled)} file(s) the watcher tracks are not in the bundle"
                     + (" (no bundle was found)" if not bundle else ""))
        why.append(", ".join(unbundled) + ": no suite reads them, and a run says "
                   "nothing of it")
    if unwatched:
        heads.append(f"{len(unwatched)} bundled file(s) the watcher never checks")
        why.append(", ".join(unwatched) + " can change upstream with nobody told")
    return Check("watched", BLOCK, "; ".join(heads), ". ".join(why) + ".",
                 "restore the archives from git (git checkout -- pq_verify/vectors); "
                 "a file added to TARGETS is pinned by hand, with its MANIFEST.json entry")


def check_parse(bundle):
    """Verbatim entries are NIST's text, kept as given, and the suites parse
    it. A digest that matches says the bytes are the pinned ones, not that
    they parse: one that does not stops every suite that reads it."""
    bad = []
    for name, v in sorted(bundle.items()):
        if isinstance(v, str):
            try:
                json.loads(v)
            except ValueError as e:
                bad.append(f"{name} ({e})")
    if not bad:
        return Check("parse:pinned", OK, "every bundled file is valid JSON")
    return Check("parse:pinned", BLOCK, f"{len(bad)} bundled file(s) are not valid JSON",
                 "; ".join(bad) + ". The suites that read them stop on them.",
                 "restore the archive from git (git checkout -- pq_verify/vectors)",
                 repairs={b.split(" (", 1)[0] for b in bad})


def keycheck_problems(files):
    """Every key-check key must have its parameter set's exact FIPS 203 length.
    An over-length 'invalid' key is rejected on length alone, so it does not
    exercise the modulus or hash check it is labelled as testing."""
    from pq_verify.core import _KEM_SIZES
    out = []
    for name, doc in files.items():
        if not name.startswith("ML-KEM-encapDecap") or not isinstance(doc, dict):
            continue
        for g in doc.get("testGroups", []):
            fn, ps = g.get("function"), g.get("parameterSet")
            if fn not in ("encapsulationKeyCheck", "decapsulationKeyCheck"):
                continue
            if ps not in _KEM_SIZES:
                out.append(f"{name}: unknown parameter set {ps!r}")
                continue
            ek_n, dk_n = _KEM_SIZES[ps][0], _KEM_SIZES[ps][1]
            for t in g.get("tests", []):
                for field, want in (("ek", ek_n), ("dk", dk_n)):
                    if field in t and len(t[field]) // 2 != want:
                        out.append(f"{name} tcId {t.get('tcId')} ({ps}, {fn}): "
                                   f"{field} is {len(t[field]) // 2} bytes, "
                                   f"FIPS 203 says {want}")
    return out


def check_keycheck(files, label):
    bad = keycheck_problems(files)
    if not bad:
        return Check(f"keycheck:{label}", OK,
                     f"{label}: every key-check key has its FIPS 203 length")
    # The pinned bundle's are repaired by re-pinning NIST's corrected files:
    # what the doctor exists for (2.8.0). A candidate's are its own fault.
    repairs = ({n for n, d in files.items() if keycheck_problems({n: d})}
               if label == "pinned" else None)
    return Check(f"keycheck:{label}", BLOCK,
                 f"{label}: {len(bad)} key-check key(s) have the wrong length",
                 "; ".join(bad[:5]) + (" …" if len(bad) > 5 else "") +
                 ". A wrong-length invalid key is rejected on length alone, so "
                 "the check it is labelled as testing never runs.",
                 "do not pin this revision; report it to NIST (usnistgov/ACVP-Server)",
                 repairs=repairs)


def reference_pins(repo):
    """{dist: version} from constraints-reference.txt, the versions CI pins,
    or None if the file cannot be read."""
    try:
        text = (Path(repo) / "constraints-reference.txt").read_text()
    except (OSError, UnicodeDecodeError):
        return None
    pins = {}
    for line in text.splitlines():
        line = line.split("#", 1)[0].strip()
        if "==" in line:
            name, ver = line.split("==", 1)
            pins[name.strip().lower()] = ver.strip()
    return pins


def check_references(repo=REPO):
    """The suites are only as good as the reference implementations that
    answer them. Name the versions, so a result says what produced it, and
    flag any that differ from the versions CI pins."""
    from importlib import metadata
    have, missing = {}, []
    for r in REFERENCES:
        try:
            have[r] = metadata.version(r)
        except metadata.PackageNotFoundError:
            missing.append(r)
    vers = ", ".join(f"{k} {v}" for k, v in have.items())
    pins = reference_pins(repo)
    drift = [f"{k} {v} (CI pins {pins[k]})" for k, v in have.items()
             if pins and k in pins and pins[k] != v]
    # Without the pins, drift cannot be seen: an unreadable file, or one that
    # pins nothing for a reference, used to give ok.
    unpinned = [] if pins is None else sorted(k for k in have if k not in pins)
    if not missing and not drift and pins is not None and not unpinned:
        return Check("references", OK, f"reference implementations: {vers} (as CI pins)"), have
    # Report every problem at once: a missing library must not hide that the
    # ones present differ from CI (it did, in the first version of this check).
    heads, why = [], []
    if drift:
        heads.append(f"reference implementation(s) differ from CI: {', '.join(drift)}")
        why.append("results here may differ from CI's, and a candidate shown to "
                   "pass here is not shown to pass there")
    if missing:
        heads.append(f"missing reference implementation(s): {', '.join(missing)}")
        why.append("suites that need them cannot run, so a candidate cannot be "
                   "shown to pass them")
    if pins is None:
        heads.append("constraints-reference.txt could not be read")
        why.append("so whether these are the versions CI runs is not known")
    elif unpinned:
        heads.append(f"constraints-reference.txt pins no version of {', '.join(unpinned)}")
        why.append("so whether CI runs the same version is not known")
    return Check("references", WARN, "; ".join(heads),
                 "; ".join(why) + (f". Present: {vers}" if vers else ""),
                 "pip install -c constraints-reference.txt "
                 + " ".join(REFERENCES)), have


def check_edge_manifest(repo=REPO):
    """The Wycheproof/CCTV bundle matches EDGE_MANIFEST.json, offline."""
    import pin_edge_vectors as E
    v = Path(repo) / "pq_verify" / "vectors"
    bundle, manifest = v / "edge_vectors.json.gz", v / "EDGE_MANIFEST.json"
    if not bundle.exists() or not manifest.exists():
        return Check("edge:manifest", BLOCK, "the edge-case bundle or its manifest is missing",
                     fix="python3 tools/pin_edge_vectors.py")
    problems = E.verify(bundle, manifest)
    if problems:
        return Check("edge:manifest", BLOCK,
                     f"{len(problems)} edge-case file(s) do not match EDGE_MANIFEST.json",
                     "\n".join(problems[:10]), "python3 tools/pin_edge_vectors.py")
    m = json.loads(manifest.read_text())
    src = ", ".join(f"{k} {s['commit'][:7]}" for k, s in sorted(m["sources"].items()))
    return Check("edge:manifest", OK, f"edge-case vectors: {len(m['files'])} files match "
                 f"EDGE_MANIFEST.json ({src})")


def check_hbs_manifest(repo=REPO):
    """The non-NIST LMS/XMSS bundle matches HBS_MANIFEST.json, offline."""
    import pin_hbs_vectors as P
    v = Path(repo) / "pq_verify" / "vectors"
    bundle, manifest = v / "hbs_vectors.json.gz", v / "HBS_MANIFEST.json"
    if not bundle.exists() or not manifest.exists():
        return Check("hbs:manifest", BLOCK, "the LMS/XMSS bundle or its manifest is missing",
                     fix="python3 tools/pin_hbs_vectors.py")
    problems = P.verify(bundle, manifest)
    if problems:
        return Check("hbs:manifest", BLOCK,
                     f"{len(problems)} LMS/XMSS file(s) do not match HBS_MANIFEST.json",
                     "\n".join(problems[:10]), "python3 tools/pin_hbs_vectors.py")
    m = json.loads(manifest.read_text())
    src = ", ".join(f"{k} {s['commit'][:7]}" for k, s in sorted(m["sources"].items()))
    return Check("hbs:manifest", OK, f"LMS/XMSS vectors: {len(m['files'])} files match "
                 f"HBS_MANIFEST.json ({src})")


def check_fndsa_manifest(repo=REPO):
    """The FN-DSA (draft track) bundle matches FNDSA_MANIFEST.json and the
    sha256 PQClean publishes for each file, offline."""
    import pin_fndsa_vectors as P
    v = Path(repo) / "pq_verify" / "vectors"
    bundle, manifest = v / "fndsa_vectors.json.gz", v / "FNDSA_MANIFEST.json"
    if not bundle.exists() or not manifest.exists():
        return Check("fndsa:manifest", BLOCK, "the FN-DSA bundle or its manifest is missing",
                     fix="python3 tools/pin_fndsa_vectors.py")
    problems = P.verify(bundle, manifest)
    if problems:
        return Check("fndsa:manifest", BLOCK,
                     f"{len(problems)} FN-DSA file(s) do not match their pinned sha256",
                     "\n".join(problems[:10]), "python3 tools/pin_fndsa_vectors.py")
    m = json.loads(manifest.read_text())
    return Check("fndsa:manifest", OK, f"FN-DSA vectors (draft track): {len(m['files'])} files "
                 f"match FNDSA_MANIFEST.json and PQClean "
                 f"{m['sources']['pqclean']['commit'][:7]}'s META.yml")


def check_mceliece_manifest(repo=REPO):
    """The Classic McEliece KAT bundle matches MCELIECE_MANIFEST.json, which
    records the nistkat-sha256 PQClean publishes for each set, offline. That
    the entries are the KATs is proved by pq-verify --mceliece."""
    import pin_mceliece_vectors as P
    v = Path(repo) / "pq_verify" / "vectors"
    bundle, manifest = v / "mceliece_kat.json.gz", v / "MCELIECE_MANIFEST.json"
    if not bundle.exists() or not manifest.exists():
        return Check("mceliece:manifest", BLOCK,
                     "the Classic McEliece bundle or its manifest is missing",
                     fix="python3 tools/pin_mceliece_vectors.py")
    problems = P.verify(bundle, manifest)
    if problems:
        return Check("mceliece:manifest", BLOCK, f"{len(problems)} problem(s) with the "
                     "Classic McEliece KAT bundle", "\n".join(problems[:10]),
                     "python3 tools/pin_mceliece_vectors.py")
    m = json.loads(manifest.read_text())
    return Check("mceliece:manifest", OK, f"Classic McEliece KATs (not FIPS): "
                 f"{len(m['published_nistkat_sha256'])} sets match MCELIECE_MANIFEST.json "
                 f"(PQClean {m['source']['commit'][:7]})")


def check_hqc_manifest(repo=REPO):
    """HQC_MANIFEST.json covers every profile and set, offline. That the
    reference reproduces the submitters' answers is proved by pq-verify --hqc."""
    path = Path(repo) / "pq_verify" / "vectors" / "HQC_MANIFEST.json"
    if not path.exists():
        return Check("hqc:manifest", BLOCK, "the HQC manifest is missing",
                     fix="python3 tools/pin_hqc_vectors.py")
    from pq_verify import hqc as H
    problems = H.manifest_problems(path)
    if problems:
        return Check("hqc:manifest", BLOCK, f"{len(problems)} problem(s) with the HQC "
                     "manifest", "\n".join(problems[:10]), "python3 tools/pin_hqc_vectors.py")
    m = json.loads(path.read_text())
    return Check("hqc:manifest", OK, "HQC code layer (standard not final): "
                 + ", ".join(f"{p} @ {s['commit'][:7]}" for p, s in sorted(m["sources"].items()))
                 + " pinned for every set")


def check_reference_edges():
    """Run the edge-case vectors against the installed references and hold
    the result to KNOWN_REFERENCE_DEFECTS: a new disagreement BLOCKs, a known
    one WARNs until a release fixes it, a fixed one asks to be removed."""
    from pq_verify import edge as EG
    r = EG.reference_run()
    if r is None:
        return Check("references:edge", WARN, "edge-case vectors not run: no reference "
                     "implementation installed", fix='pip install "pq-verify[full]"')
    unknown, known = [], {}
    for ps, res in r["sets"].items():
        for f in res["failures"]:
            if f.get("known_defect"):
                known.setdefault(res["reference"], []).append(f"{ps} {f['case']}")
            else:
                unknown.append(f"{ps} [{res['reference']}] {f['stage']}: {f['case']} "
                               f"{f['flags']} -- {f['detail']}")
    stale = [f"{n} {v}" for (n, v) in EG.KNOWN_REFERENCE_DEFECTS
             if EG._reference_version(n) == v and n not in known
             and any(res["reference"] == n for res in r["sets"].values())]
    if unknown:
        return Check("references:edge", BLOCK,
                     f"a reference disagrees with Wycheproof/CCTV on {len(unknown)} "
                     f"case(s) not in KNOWN_REFERENCE_DEFECTS",
                     "\n".join(unknown[:10]),
                     "pq-verify --edge-cases; if the vector is right the reference is "
                     "wrong: record it in pq_verify/edge.py KNOWN_REFERENCE_DEFECTS "
                     "with the upstream fix")
    if stale:
        return Check("references:edge", WARN,
                     f"known defect no longer reproduces: {', '.join(stale)}",
                     fix="remove the entry from pq_verify/edge.py KNOWN_REFERENCE_DEFECTS")
    if known:
        lines = []
        for name, cases in known.items():
            d = EG.KNOWN_REFERENCE_DEFECTS[(name, EG._reference_version(name))]
            lines.append(f"{name} {EG._reference_version(name)}: {d['summary']} "
                         f"({len(cases)} vector(s)); {d['upstream']}")
        return Check("references:edge", WARN,
                     f"edge cases {r['passed']}/{r['total']}: only known reference "
                     f"defects fail", "\n".join(lines),
                     "when a release contains the upstream fix, bump "
                     "constraints-reference.txt to it; the KNOWN_REFERENCE_DEFECTS "
                     "entry stays, for anyone still on this version")
    return Check("references:edge", OK, f"edge cases {r['passed']}/{r['total']} against "
                 f"the installed references ({r['vectors']})")


def record_date(baseline, history):
    """How current the watcher's record of NIST is: the oldest day on which
    any file's recorded bytes were seen there, or None if one is undated."""
    days = [history.get(k, {}).get(fp.get("sha256"), {}).get("last_seen")
            for k, fp in baseline.items()]
    return min(days) if days and all(days) else None


def check_upstream_state(manifest, baseline, history):
    """Offline: does the watcher's record of NIST show it moved away from what
    is pinned? The record on main moves with each re-pin (--apply writes it);
    the weekly watcher reports NIST's later changes in an issue, but cannot
    record them, because main takes changes only through pull requests."""
    moved = sorted(k for k in manifest
                   if k in baseline and baseline[k]["sha256"] != manifest[k]["sha256"])
    if not baseline:
        return Check("upstream", WARN, "the watcher has no baseline yet",
                     "nothing records what NIST currently publishes",
                     "python3 tools/check_vectors.py"), moved
    if not moved:
        when = record_date(baseline, history)
        return Check("upstream", OK,
                     "the pinned bundle matches the watcher's record of NIST"
                     + (f", as of {when}" if when else ", which is undated"),
                     "the record moves with each re-pin; whether NIST has changed "
                     "since is what the weekly watcher reports in an issue, and "
                     "what --candidate checks"), moved
    since = [history.get(k, {}).get(baseline[k]["sha256"], {}).get("first_seen")
             for k in moved]
    since = sorted(s for s in since if s)
    return Check("upstream", DECIDE,
                 f"NIST changed {len(moved)} pinned file(s) since the bundle was cut",
                 ", ".join(moved) + (f"; first seen {since[0]}" if since else ""),
                 "python3 tools/doctor.py --candidate"), moved


# ─────────────────────────── candidate review ───────────────────────────

def fetch_candidate(names, dest):
    """Download NIST's current copy of `names` into dest/<name>."""
    for n in names:
        raw = W._fetch(W.BASE + n)
        p = Path(dest) / n
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(raw)


def nist_commit(name):
    """The ACVP-Server commit that last changed `name`, or None. Uses the
    public GitHub API; offline or rate-limited, the caller reports WARN."""
    import urllib.request
    url = ("https://api.github.com/repos/usnistgov/ACVP-Server/commits?per_page=1"
           "&path=gen-val/json-files/" + name)
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "pq-verify-doctor"})
        with urllib.request.urlopen(req, timeout=30) as r:
            d = json.loads(r.read())
        c = d[0]
        return {"sha": c["sha"][:7], "date": c["commit"]["committer"]["date"][:10],
                "message": c["commit"]["message"].splitlines()[0]}
    except Exception:
        return None


def run_suites(vector_dir, prefixes, opts=None):
    """{prefix: {passed, total, groups, verified, missing, skipped}} for each
    suite, or an error string. `verified`, `missing` (groups of the pinned
    bundle the vectors lacked) and `skipped` are the suite's own verdict,
    which passed == total alone does not give. Output is swallowed; the doctor
    reports, the suites do not."""
    import importlib
    out = {}
    for pre in prefixes:
        try:                       # the runner too: LMS's used to be looked up where it is not
            module, name = SUITES[pre]
            fn = getattr(importlib.import_module(module), name)
            with contextlib.redirect_stdout(io.StringIO()):
                r = fn(vector_dir=str(vector_dir), **(opts or {}).get(pre, {}))
            if r is None:
                out[pre] = "could not run (reference implementation missing)"
                continue
            out[pre] = {"passed": r["passed"], "total": r["total"],
                        "groups": {k: tuple(v) for k, v in (r.get("detail") or {}).items()},
                        "verified": bool(r.get("verified")),
                        "missing": sorted(str(g) for g in r.get("missing") or ()),
                        "skipped": r.get("skipped") or 0}
        except Exception as e:                       # a malformed file, typically
            out[pre] = f"{type(e).__name__}: {e}"
    return out


def lengthonly_control(files):
    """Negative control: a checker that tests length and nothing else must be
    FOOLED by every invalid encapsulation key (each has the correct length and
    is invalid only by content). Any invalid key it rejects was rejected on
    length alone, so it tests nothing a length check does not -- exactly the
    defect of NIST c924096. Returns (rejected_on_length, invalid_total)."""
    from pq_verify.core import _KEM_SIZES
    by_length = total = 0
    for name, doc in files.items():
        if not name.endswith("encapDecap-FIPS203/internalProjection.json"):
            continue
        for g in doc.get("testGroups", []):
            if g.get("function") != "encapsulationKeyCheck":
                continue
            n = _KEM_SIZES[g["parameterSet"]][0]
            for t in g.get("tests", []):
                if not t["testPassed"]:
                    total += 1
                    by_length += len(t["ek"]) // 2 != n
    return by_length, total


def _malformed_check(name, exc):
    return Check(f"form:{name}", BLOCK, f"{name} is not in the form NIST publishes",
                 f"{type(exc).__name__}: {exc}",
                 "do not pin; compare it with the pinned file (NIST may be mid-publish)")


def review_candidate(bundle, manifest, history, cand_dir, have_refs):
    """Checks for a candidate: NIST's current files layered over the bundle."""
    checks = []
    cand_dir = Path(cand_dir)
    changed = {}
    for name in sorted(manifest):
        p = cand_dir / name
        if not p.exists():
            continue
        raw = p.read_bytes()
        if hashlib.sha256(raw).hexdigest() != manifest[name]["sha256"]:
            changed[name] = raw
    if not changed:
        checks.append(Check("candidate", OK,
                            "NIST's files match the pinned bundle: nothing to pin"))
        return checks, {}, None

    # Structure: what changed, per file.
    lines = []
    for name, raw in changed.items():
        try:
            old = W.fingerprint(raw_of(bundle[name])) if name in bundle else None
            if old:
                old["sha256"] = manifest[name]["sha256"]
            lines += W.describe_change(name, old, W.fingerprint(raw), {})
        except _MALFORMED as e:
            checks.append(_malformed_check(name, e))
            return checks, changed, None
    checks.append(Check("candidate", DECIDE,
                        f"{len(changed)} file(s) differ from the pinned bundle",
                        " | ".join(l.strip() for l in lines)))

    # Two full trees in scratch: the pinned bundle as loose files, and the
    # same overlaid with NIST's changed files. Both run through --vector-dir,
    # so the only difference between the two results is the change.
    scratch = Path(tempfile.mkdtemp(prefix="pqv-doctor-"))
    pinned_tree, work = scratch / "pinned", scratch / "candidate"
    cand_files = {}
    try:
        for name, doc in bundle.items():
            q = pinned_tree / name
            q.parent.mkdir(parents=True, exist_ok=True)
            q.write_bytes(raw_of(doc))
            p = work / name
            p.parent.mkdir(parents=True, exist_ok=True)
            if name in changed:
                p.write_bytes(changed[name])
                try:
                    cand_files[name] = json.loads(changed[name])
                except ValueError as e:
                    checks.append(Check(f"parse:{name}", BLOCK,
                                        f"{name} is not valid JSON", str(e),
                                        "do not pin; NIST may be mid-publish"))
                    return checks, changed, None
            else:
                p.write_bytes(raw_of(doc))
                try:
                    cand_files[name] = doc_of(doc)
                except ValueError as e:              # a pinned verbatim file (parse:pinned)
                    checks.append(Check(f"parse:{name}", BLOCK,
                                        f"the pinned {name} is not valid JSON", str(e),
                                        "restore the archive from git "
                                        "(git checkout -- pq_verify/vectors)"))
                    return checks, changed, None

        # Each file in the form the checks below read: a field missing from a
        # test, or a list where a group should be, stopped the doctor with a
        # traceback instead of naming the file.
        for name, doc in cand_files.items():
            try:
                keycheck_problems({name: doc})
                lengthonly_control({name: doc})
            except _MALFORMED as e:
                checks.append(_malformed_check(name, e))
                return checks, changed, None

        checks.append(check_keycheck(cand_files, "candidate"))

        by_length, total = lengthonly_control(cand_files)
        if total:
            checks.append(Check(
                "control", OK if by_length == 0 else BLOCK,
                f"negative control: a length-only checker is fooled by all "
                f"{total} invalid encapsulation keys, so they test content"
                if by_length == 0 else
                f"negative control: {by_length}/{total} invalid encapsulation "
                f"keys are rejected on length alone",
                "" if by_length == 0 else
                "those vectors cannot show whether an implementation performs "
                "the FIPS 203 §7.2 modulus check",
                "" if by_length == 0 else "do not pin this revision"))

        # Side by side: the pinned bundle and the candidate, same suites.
        prefixes = sorted({p for p in SUITES for n in changed if n.startswith(p + "-")})
        # A changed sigGen file is checked by signing it: ~30 min, but a re-pin
        # of answers nobody recomputed is what this review exists to stop.
        opts = {p: {"siggen": True} for p in SUITE_SIGGEN
                if any(n.startswith(SUITE_SIGGEN[p]) for n in changed)}
        pinned = run_suites(pinned_tree, prefixes, opts)
        cand = run_suites(work, prefixes, opts)
        for pre in prefixes:
            a, b = pinned.get(pre), cand.get(pre)
            key = f"suite:{pre}"
            if isinstance(b, str):
                st = WARN if "missing" in b else BLOCK
                checks.append(Check(key, st, f"{pre}: the candidate could not be run", b,
                                    'pip install "pq-verify[full]"' if st == WARN
                                    else "do not pin until it parses and runs"))
                continue
            p, t, groups = b["passed"], b["total"], b["groups"]
            was = f"{a['passed']}/{a['total']}" if isinstance(a, dict) else "n/a"
            # Groups the pinned bundle has and the candidate lacks: the suite
            # scored the rest in full, and the gate used to read that as a pass.
            lost = sorted(set(b["missing"]) - set(a["missing"])) if isinstance(a, dict) else []
            if p == t and t > 0 and b["verified"] and not lost:
                checks.append(Check(key, OK, f"{pre}: candidate {p}/{t} "
                                             f"(pinned {was})"))
                continue
            why = []
            bad = [f"{g} {v[0]}/{v[1]}" for g, v in groups.items() if v[0] != v[1]]
            if bad:
                why.append("Failing: " + ", ".join(bad) + ". Either the reference "
                           "implementation or NIST's new answers are wrong; pinning "
                           "would ship a red suite.")
            if t == 0:
                why.append("It ran no vectors: the suite does not read the candidate's files.")
            if lost:
                why.append(f"The candidate lacks {len(lost)} group(s) the pinned bundle has: "
                           + ", ".join(lost) + "; pinning would drop them from every run.")
            if b["skipped"]:
                why.append(f"{b['skipped']} test(s) the suite could not run.")
            if not why:
                why.append("The suite did not verify it.")
            checks.append(Check(
                key, BLOCK, f"{pre}: candidate {p}/{t} (pinned {was})"
                            + (f", {len(lost)} group(s) gone" if lost else ""),
                " ".join(why),
                "compare the candidate against NIST's commit message before deciding"))
    finally:
        shutil.rmtree(scratch, ignore_errors=True)

    # Stability is checked in run(), once a commit given with --commit can date
    # a change too.

    # Provenance: which NIST commit, so MANIFEST can cite it.
    commits = {}
    for name in changed:
        c = nist_commit(name)
        if c:
            commits[name] = c
    unknown = [n for n in changed if n not in commits]
    if unknown:
        checks.append(Check(
            "provenance", WARN,
            f"could not identify the NIST commit for {len(unknown)} file(s)",
            "the GitHub API was unreachable or rate-limited; MANIFEST.json "
            "must cite the commit each file came from",
            "git clone --filter=blob:none https://github.com/usnistgov/ACVP-Server "
            "&& git -C ACVP-Server log -1 --format='%h %cs %s' -- "
            "gen-val/json-files/<file>; then --apply --commit <file>=<sha>@<date>"))
    else:
        checks.append(Check("provenance", OK, "NIST commits: " + "; ".join(
            f"{n.split('/')[0]} {c['sha']} ({c['date']}) \"{c['message']}\""
            for n, c in commits.items())))
    return checks, changed, commits


def check_stable(changed, history, commits, today=None):
    """Has each change held at NIST for STABLE_DAYS? NIST has reverted these
    files within a day before.

    A change is dated by the NIST commit that made it and, where the watcher
    recorded one, by its first sighting of those bytes; the later date counts,
    since the bytes cannot have been published before either. It used to be
    dated by the watcher alone. The watcher records its sightings by pushing
    to main, which takes changes only through pull requests, so no sighting
    was ever recorded and every change stayed "never seen", whatever its age.
    A change that nothing dates is not stable."""
    today = today or datetime.date.today()
    young, undated, since_all = [], [], []
    for name, raw in sorted(changed.items()):
        dates = []
        c = (commits or {}).get(name) or {}
        if c.get("date"):
            dates.append((datetime.date.fromisoformat(c["date"]),
                          f"NIST commit {c.get('sha', '?')}"))
        seen = (history.get(name, {}).get(hashlib.sha256(raw).hexdigest(), {})
                .get("first_seen"))
        if seen:
            dates.append((datetime.date.fromisoformat(seen), "first seen by the watcher"))
        if not dates:
            undated.append(name)
            continue
        since, by = max(dates)
        since_all.append(since)
        age = (today - since).days
        if age < STABLE_DAYS:
            young.append((since + datetime.timedelta(days=STABLE_DAYS),
                          f"{name} ({age} days: since {since}, {by})"))
    if not young and not undated:
        return Check("stable", OK, f"every change has held for {STABLE_DAYS}+ days "
                                   f"(the latest since {max(since_all)})")
    parts, fix = [], []
    if young:
        ready = max(d for d, _ in young)
        parts.append(f"{len(young)} change(s) younger than {STABLE_DAYS} days, "
                     f"held long enough on {ready}")
        fix.append(f"wait until {ready} and re-run; NIST has reverted these files before")
    if undated:
        parts.append(f"{len(undated)} change(s) nothing dates")
        fix.append("date each by its NIST commit: --commit FILE=SHA@DATE, from "
                   "git -C ACVP-Server log -1 --format='%h %cs' -- gen-val/json-files/FILE")
    detail = "; ".join([t for _, t in young]
                       + [f"{n} (no dated NIST commit, never seen by the watcher)"
                          for n in undated])
    return Check("stable", DECIDE, "; ".join(parts), detail, "; ".join(fix))


# ─────────────────────────────── apply ───────────────────────────────

def apply_candidate(repo, bundle, manifest, changed, commits):
    """Re-cut the archives and manifest. Deterministic: the same inputs produce
    byte-identical files, so the diff a reviewer sees is only the change.
    Only the archives holding a changed file are rewritten; the SLH-DSA
    signature archive keeps NIST's text verbatim, the main one parsed JSON."""
    P = paths(repo)
    touched = set()
    for name, raw in changed.items():
        verbatim = isinstance(bundle.get(name), str) or bool(_VECTOR_BUNDLES[_bundle_name(name)])
        bundle[name] = raw.decode() if verbatim else json.loads(raw)
        manifest[name] = {"bytes": len(raw),
                          "sha256": hashlib.sha256(raw).hexdigest(),
                          "nist_commit": commits[name]["sha"]}
        touched.add(_bundle_name(name))
    for arc in sorted(touched):
        entries = {k: v for k, v in bundle.items() if _bundle_name(k) == arc}
        write_bundle(P["bundles"][arc], entries, verbatim=bool(_VECTOR_BUNDLES[arc]))
    with open(P["manifest"], "w") as fh:
        json.dump(dict(sorted(manifest.items())), fh, indent=2)
        fh.write("\n")


def pinned_record(repo, changed, today=None):
    """The watcher's record of NIST with this re-pin's files in it, as
    tools/check_vectors.py writes it: each file's fingerprint in baseline.json
    and a sighting of its bytes, dated today (UTC), in history.json. Returns
    {path: text}; raises ValueError if a record file there does not parse,
    rather than overwrite what it holds.

    The watcher cannot record its own sightings: it would push to main, which
    takes changes only through pull requests. So the record moves with the
    bundle, in the re-pin's pull request, and never without it: the record
    left behind made the offline check report, after a re-pin, that NIST had
    changed every file the re-pin took."""
    P = paths(repo)
    day = (today or datetime.datetime.now(datetime.timezone.utc).date()).isoformat()
    docs = {}
    for key in ("baseline", "history"):
        try:
            with open(P[key]) as fh:
                docs[key] = json.load(fh)
        except FileNotFoundError:
            docs[key] = {}
        except ValueError as e:
            raise ValueError(f"{P[key].name} does not parse ({e})") from None
        if not isinstance(docs[key], dict):
            raise ValueError(f"{P[key].name} is not a JSON object")
    for name, raw in sorted(changed.items()):
        docs["baseline"][name] = W.fingerprint(raw)
        rec = docs["history"].setdefault(name, {}).setdefault(
            hashlib.sha256(raw).hexdigest(), {"first_seen": day, "count": 0})
        rec["last_seen"] = day
        rec["count"] += 1
    return {P[key]: json.dumps(docs[key], indent=2, sort_keys=True) for key in docs}


# ─────────────────────────────── driver ───────────────────────────────

def _refuses(c, changed):
    """Whether check `c` refuses --apply of `changed`. A BLOCK does, unless it
    names the files whose re-pin repairs it and the candidate replaces every
    one. A BLOCK that names none refuses: "replaces every file it names" is
    vacuously true of an empty list, and is not read so."""
    return c.status == BLOCK and not (c.repairs and c.repairs <= set(changed))


def token(manifest, changed, checks):
    """What was examined and what was found, as one hash: two runs with the
    same token saw the same vectors and reached the same findings."""
    h = hashlib.sha256()
    for k in sorted(manifest):
        h.update(f"{k}={manifest[k]['sha256']};".encode())
    for k in sorted(changed):
        h.update(f"cand:{k}={hashlib.sha256(changed[k]).hexdigest()};".encode())
    for c in checks:
        h.update(f"{c.status}:{c.key}:{c.headline};".encode())
    return h.hexdigest()[:16]


def run(repo, candidate=False, candidate_dir=None, apply=False, commit_overrides=None,
        skip_edge=False):
    P = paths(repo)
    bundle = load_bundle(P["bundles"])
    manifest = load_json(P["manifest"], {})
    baseline = load_json(P["baseline"], {})
    history = load_json(P["history"], {})

    checks = [check_manifest(bundle, manifest), check_parse(bundle), check_watched(bundle),
              check_keycheck(bundle, "pinned")]
    ref_check, refs = check_references(repo)
    checks.append(ref_check)
    checks.append(check_edge_manifest(repo))
    checks.append(check_hbs_manifest(repo))
    checks.append(check_fndsa_manifest(repo))
    checks.append(check_mceliece_manifest(repo))
    checks.append(check_hqc_manifest(repo))
    if not skip_edge:
        checks.append(check_reference_edges())
    up, moved = check_upstream_state(manifest, baseline, history)
    checks.append(up)
    changed, commits = {}, None

    if candidate or candidate_dir:
        cdir = candidate_dir
        scratch = None
        if not cdir:
            scratch = tempfile.mkdtemp(prefix="pqv-nist-")
            try:
                fetch_candidate(tracked(), scratch)
            except Exception as e:
                shutil.rmtree(scratch, ignore_errors=True)
                checks.append(Check("fetch", BLOCK, "could not fetch NIST's files",
                                    f"{type(e).__name__}: {e}",
                                    "check network access to raw.githubusercontent.com"))
                return checks, {}, token(manifest, {}, checks)
            cdir = scratch
        try:
            more, changed, commits = review_candidate(bundle, manifest, history,
                                                      cdir, refs)
        finally:
            if scratch:
                shutil.rmtree(scratch, ignore_errors=True)
        checks += more
        reviewed = commits is not None       # None: nothing changed, or a BLOCK ended it
        commits = dict(commits or {})
        for name, given in (commit_overrides or {}).items():
            if isinstance(given, str):           # FILE=SHA, without a date
                given = {"sha": given, "date": None}
            commits[name] = dict(given)
        if commits and all(n in commits for n in changed):
            checks = [c for c in checks if c.key != "provenance"] + [
                Check("provenance", OK, "NIST commit recorded for every changed file")]
        if reviewed and changed:
            checks.append(check_stable(changed, history, commits))

    if apply:
        # A BLOCK refuses the re-pin unless this re-pin repairs it: a fault of
        # the pinned bundle confined to files the candidate replaces
        # (Check.repairs), re-checked from disk below. Every other BLOCK
        # refuses it, the candidate's own and those no re-pin repairs: a
        # manifest entry missing or extra, a bundle that is not the files the
        # watcher tracks, another bundle's manifest. --apply used to let a
        # list of checks through whatever they found, and rewrote the bundle
        # past BLOCKs it did not repair. A candidate no suite has shown to
        # pass refuses it too: a suite that could not run (a reference
        # implementation missing) only warned, and --apply re-pinned a file
        # nothing had run.
        blocked = [c for c in checks if _refuses(c, changed)]
        unrun = [c for c in checks if c.key.startswith("suite:") and c.status != OK]
        ran = {c.key[len("suite:"):] for c in checks
               if c.key.startswith("suite:") and c.status == OK}
        uncovered = sorted(n for n in changed if not any(n.startswith(p + "-") for p in ran))
        unproven = [c for c in checks if c.key == "provenance" and c.status != OK]
        waiting = [c for c in checks if c.key == "stable" and c.status != OK]
        why = blocked or unrun or ([Check("suite", BLOCK, "no suite ran on "
                                          + ", ".join(uncovered),
                                          fix="add its suite to SUITES in tools/doctor.py")]
                                   if uncovered else []) or unproven or waiting
        record = None
        if changed and not why:
            try:
                record = pinned_record(repo, changed)
            except ValueError as e:
                why = [Check("record", BLOCK, "the watcher's record does not parse",
                             str(e), "restore tools/vector_state from git "
                                     "(git checkout -- tools/vector_state)")]
        if not changed:
            checks.append(Check("apply", WARN, "--apply: nothing to pin"))
        elif why:
            checks.append(Check("apply", BLOCK, "--apply refused: " + why[0].headline,
                                "the bundle was not changed", why[0].fix))
        else:
            apply_candidate(repo, bundle, manifest, changed, commits)
            for path, text in record.items():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            checks.append(Check(
                "apply", OK, f"re-pinned {len(changed)} file(s); bundle, "
                             f"MANIFEST.json and the watcher's record rewritten",
                "", "add the revisions to pq_verify/vectors/PROVENANCE.md and an "
                    "entry to CHANGELOG.md, run pytest, then open a PR"))
            # Re-check what was written, from disk, not from memory.
            nb, nm = load_bundle(P["bundles"]), load_json(P["manifest"], {})
            for c in (check_manifest(nb, nm), check_parse(nb), check_keycheck(nb, "re-pinned"),
                      check_upstream_state(nm, load_json(P["baseline"], {}),
                                           load_json(P["history"], {}))[0]):
                c.key = "after:" + c.key
                checks.append(c)
    return checks, changed, token(manifest, changed, checks)


def parse_commit_arg(arg):
    """FILE=SHA or FILE=SHA@YYYY-MM-DD: (file, sha, date or None). Raises
    ValueError for anything else; a date that is not one never dates a change."""
    name, eq, rest = arg.partition("=")
    sha, at, date = rest.partition("@")
    if not eq or not name or not sha:
        raise ValueError("expected FILE=SHA or FILE=SHA@YYYY-MM-DD")
    if not all(ch in "0123456789abcdef" for ch in sha) or not 7 <= len(sha) <= 40:
        raise ValueError(f"{sha!r} is not a commit hash (7 to 40 lowercase hex digits)")
    if at:
        digits = date[:4] + date[5:7] + date[8:]
        try:
            if not (len(date) == 10 and date[4] == date[7] == "-"
                    and all(ch in "0123456789" for ch in digits)):
                raise ValueError
            datetime.date.fromisoformat(date)
        except ValueError:
            raise ValueError(f"{date!r} is not a date (YYYY-MM-DD)") from None
    return name, sha, (date or None)


def render(checks, tok):
    print("pq-verify doctor — pinned NIST vectors")
    print()
    for c in checks:
        print("  %-7s %s" % (c.status, c.headline))
        if c.status != OK:
            if c.detail:
                print("          " + c.detail)
            if c.fix:
                print("          next: " + c.fix)
            print()
    blocks = [c for c in checks if c.status == BLOCK]
    decides = [c for c in checks if c.status == DECIDE]
    print()
    if blocks:
        print("  Start here: " + blocks[0].headline)
        if blocks[0].fix:
            print("    " + blocks[0].fix)
        print()
    if decides:
        print("  Decisions owed (not faults):")
        for c in decides:
            print("    - " + c.headline)
        print()
    print("  %d blocked, %d decision(s) owed, %d warning(s).   token %s"
          % (len(blocks), len(decides),
             len([c for c in checks if c.status == WARN]), tok))
    return 1 if blocks else 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--repo", default=str(REPO), help="repository root")
    ap.add_argument("--candidate", action="store_true",
                    help="fetch NIST's current files and test them against the bundle")
    ap.add_argument("--candidate-dir", metavar="DIR",
                    help="test NIST files already on disk (DIR/<suite>/<file>.json)")
    ap.add_argument("--apply", action="store_true",
                    help="re-pin the candidate; refused while anything BLOCKs that "
                         "this re-pin does not repair (a BLOCK of the pinned bundle "
                         "passes only when the candidate replaces every file it "
                         "names), while a suite has not passed the candidate in "
                         "full, while a change is younger than %d days or "
                         "undated, or while its NIST commit is unknown. It "
                         "rewrites the bundle, MANIFEST.json and the watcher's "
                         "record of the files it pins" % STABLE_DAYS)
    ap.add_argument("--commit", action="append", default=[], metavar="FILE=SHA[@DATE]",
                    help="NIST commit for a changed file, when the API is unreachable, "
                         "and its date (YYYY-MM-DD, as git log --format=%%cs prints "
                         "it), which dates the change for the stability check")
    ap.add_argument("--fast", action="store_true",
                    help="skip running the edge-case vectors against the references "
                         "(about 45 s); the edge bundle's digests are still checked")
    ap.add_argument("--json", action="store_true",
                    help="machine-readable; what an agent should read")
    a = ap.parse_args(argv)
    overrides = {}
    for x in a.commit:
        try:
            name, sha, date = parse_commit_arg(x)
        except ValueError as e:
            ap.error(f"--commit {x}: {e}")
        overrides[name] = {"sha": sha, "date": date}
    try:
        checks, changed, tok = run(a.repo, a.candidate, a.candidate_dir, a.apply,
                                   overrides, skip_edge=a.fast)
    except Exception as e:
        print(f"doctor could not run: {type(e).__name__}: {e}", file=sys.stderr)
        return 2
    if a.json:
        blocked = [c for c in checks if c.status == BLOCK]
        print(json.dumps({
            "token": tok,
            "blocked": len(blocked),
            "decisions_owed": len([c for c in checks if c.status == DECIDE]),
            "changed": sorted(changed),
            "next": blocked[0].as_dict() if blocked else None,
            "checks": [c.as_dict() for c in checks],
        }, indent=2))
        return 1 if blocked else 0
    return render(checks, tok)


if __name__ == "__main__":
    sys.exit(main())
