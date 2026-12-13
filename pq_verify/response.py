"""
pq_verify.response — offline prompt/response verification.

Every other audit path in this tool binds its result to a specific artifact:
`--audit-so` and `--audit-kem` dlopen a library, drive the vendor's own code
with NIST's vectors, and the result is about THAT file. Some implementations
cannot be driven that way at all -- an HSM behind PKCS#11, a sealed vendor
binary with no exported entry points, a build where the transform is inlined.
Today those are not "partially verified"; they are not verifiable by this tool
at all.

This module is the route to them:

    pq-verify --emit-prompt ML-DSA-65 --fresh-key audit.key
        writes fresh QUESTIONS for that parameter set (or, without
        --fresh-key, NIST's published ones from the pinned bundle). No
        answers are included.

    (the implementer runs the questions through their own implementation,
     wherever it lives, and sends back a response file)

    pq-verify --verify-response response.json
        checks every answer against the pinned expected values, byte-exact,
        per test case, and reports what was answered and what was not.

NIST's published questions have published answers -- NIST ships
expectedResults.json beside every prompt, and so does this package. A response
that matches them shows only that the answers were obtained. For an audit,
emit FRESH questions (--emit-prompt SET --fresh-key FILE, pq_verify.fresh):
inputs derived from a seed only the auditor holds, whose answers exist nowhere
until --verify-response computes them. A passing fresh response shows the
responder computed FIPS 203/204/205 correctly on inputs nobody had seen.

What neither proves: which binary did it. There is no signature over the
computation and no binding to code. So the report carries the binding as a
field, not as prose:

    artifact: none — vendor-supplied response

against, on the dlopen paths:

    artifact: sha256 <hex>

Both are data. A reader sees what was bound and what was not, the same way
DEGRADED names what did not run.

Two properties are enforced rather than assumed:

  * A question is only asked if its source -- the pinned bundle, or the
    --vector-dir or NIST's live files a run names instead -- has an answer
    for it, so a response can never be scored against a blank. A group the
    pinned bundle has for the set and another source lacks was never asked,
    and the result says so: INCOMPLETE, never VERIFIED (pq_verify.coverage).
  * Unanswered questions are counted and reported. A response covering three
    of 205 questions reports 3/205 answered and INCOMPLETE -- never "3/3 PASS".
    A skip that looks like a pass is the failure mode this tool exists to stop.
"""

import datetime
import gzip
import hashlib
import json
import os
import zlib

from .display import shown
from .report import add_finding
from .core import (
    DEGRADED,
    VERSION,
    _bundle_path,
    _load_vector_json,
    _pkg_dir,
    _vector_revision,
)

PROMPT_SCHEMA = "pq-verify/acvp-prompt"
RESPONSE_SCHEMA = "pq-verify/acvp-response"
SCHEMA_VERSION = "1.0"

_ACVP_HTTP_BASE = ("https://raw.githubusercontent.com/usnistgov/ACVP-Server/"
                   "master/gen-val/json-files/")

# (directory in the ACVP tree, algorithm, mode, revision). The directory name
# is exactly "{algorithm}-{mode}-{revision}", which is what lets a raw ACVP
# response file be matched back to a suite without any pq-verify metadata.
_SUITES = (
    ("ML-KEM-keyGen-FIPS203",     "ML-KEM",  "keyGen",     "FIPS203"),
    ("ML-KEM-encapDecap-FIPS203", "ML-KEM",  "encapDecap", "FIPS203"),
    ("ML-DSA-keyGen-FIPS204",     "ML-DSA",  "keyGen",     "FIPS204"),
    ("ML-DSA-sigGen-FIPS204",     "ML-DSA",  "sigGen",     "FIPS204"),
    ("ML-DSA-sigVer-FIPS204",     "ML-DSA",  "sigVer",     "FIPS204"),
    ("SLH-DSA-keyGen-FIPS205",    "SLH-DSA", "keyGen",     "FIPS205"),
    ("SLH-DSA-sigGen-FIPS205",    "SLH-DSA", "sigGen",     "FIPS205"),
    ("SLH-DSA-sigVer-FIPS205",    "SLH-DSA", "sigVer",     "FIPS205"),
    # LMS (SP 800-208). A "parameter set" here is lmsMode/lmOtsMode, e.g.
    # LMS_SHA256_M32_H5/LMOTS_SHA256_N32_W1: ACVP names the pair per group.
    ("LMS-keyGen-1.0",            "LMS",     "keyGen",     "1.0"),
    ("LMS-sigGen-1.0",            "LMS",     "sigGen",     "1.0"),
    ("LMS-sigGen-SP800-208",      "LMS",     "sigGen",     "SP800-208"),
    ("LMS-sigVer-1.0",            "LMS",     "sigVer",     "1.0"),
    ("LMS-sigVer-SP800-208",      "LMS",     "sigVer",     "SP800-208"),
)


def _set_of(g):
    """The parameter set a test group belongs to: ACVP's parameterSet, or for
    LMS the lmsMode/lmOtsMode pair."""
    if g.get("parameterSet"):
        return g["parameterSet"]
    if isinstance(g.get("lmsMode"), str) and isinstance(g.get("lmOtsMode"), str):
        return f"{g['lmsMode']}/{g['lmOtsMode']}"
    return None


def _is_lms_siggen(suite_q):
    return suite_q["algorithm"] == "LMS" and suite_q["mode"] == "sigGen"


def _score_lms_siggen(g, t, ans, rgroup, leaves, tc):
    """LMS sigGen: the responder signs with ITS OWN key, so the answer is not
    compared with a stored one. It must verify under the publicKey the
    responder's group reports, that key must be of the group's type, and no
    leaf may sign twice under one key anywhere in the response -- the one
    state property a black box can be held to."""
    from . import hbs as H
    pk_hex = _norm_hex((rgroup or {}).get("publicKey"))
    if pk_hex is None:
        return "malformed", "publicKey: the response's test group carries no hex publicKey"
    sig_hex = _norm_hex(ans.get("signature"))
    if sig_hex is None:
        return "malformed", "signature: not an even-length hex string"
    pk, sig = bytes.fromhex(pk_hex), bytes.fromhex(sig_hex)
    want = (H.LMS_BY_NAME.get(g.get("lmsMode")), H.LMOTS_BY_NAME.get(g.get("lmOtsMode")))
    got = (int.from_bytes(pk[:4], "big"), int.from_bytes(pk[4:8], "big")) if len(pk) >= 8 else None
    if got != want:
        return "mismatch", (f"publicKey is not a {g.get('lmsMode')}/{g.get('lmOtsMode')} "
                            f"key")
    if not H.lms_verify(pk, bytes.fromhex(t["message"]), sig):
        return "mismatch", "signature does not verify under the response's publicKey"
    q = int.from_bytes(sig[:4], "big")
    used = leaves.setdefault(pk_hex, {})
    if q in used:
        return "mismatch", (f"leaf {q} already signed tcId {used[q]} under the same key: "
                            f"a one-time key used twice")
    used[q] = tc
    return "ok", None

_MAX_LISTED = 25          # cap on individually listed failures / unknown ids
_PREFIX = 24              # hex digits shown when reporting a mismatch


# ----------------------------------------------------------------------
# vector source — same precedence as pqverify_acvp / pqverify_mldsa_acvp
# ----------------------------------------------------------------------

def _source(prompt_dir=None, vector_dir=None, live=False):
    local = prompt_dir or vector_dir
    if not local and not live:
        local = os.path.join(_pkg_dir(), "vectors")
    return local


def _source_label(local, param_set=None):
    if not local:
        return "LIVE from NIST (may change between runs)"
    if os.path.abspath(local) == os.path.abspath(os.path.join(_pkg_dir(), "vectors")):
        # Cite only the suites this parameter set is answered from; listing
        # every pinned commit would name vectors the result never used.
        suites = [s[0] for s in _SUITES
                  if param_set is None
                  or param_set.startswith((s[1] + "-", s[1] + "_"))]
        rev = _vector_revision(*suites)
        return ("pinned bundle (shipped in this package"
                + (f"; {rev})" if rev else ")"))
    return "local: " + local


def _load(local, suite, fname):
    if local:
        return _load_vector_json(os.path.join(local, suite, fname),
                                 f"{suite}/{fname}")
    import urllib.request
    return json.loads(urllib.request.urlopen(
        _ACVP_HTTP_BASE + suite + "/" + fname, timeout=60).read())


def _bundle_sha256():
    p = _bundle_path()
    if not os.path.exists(p):
        return None
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _file_sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


MAX_RESPONSE_BYTES = 64 << 20      # 64 MiB; the largest genuine response is ~3.3 MB


def _read_json(path):
    """Read a .json or .json.gz document, refusing anything larger than
    MAX_RESPONSE_BYTES -- after decompression, so a small gzip bomb cannot
    expand to gigabytes. At most one byte past the limit is ever read."""
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rb") as fh:
        raw = fh.read(MAX_RESPONSE_BYTES + 1)
    if len(raw) > MAX_RESPONSE_BYTES:
        raise ValueError(f"larger than {MAX_RESPONSE_BYTES} bytes"
                         f"{' once decompressed' if path.endswith('.gz') else ''}; "
                         f"the largest genuine response is about 3.3 MB")
    return json.loads(raw.decode("utf-8"))


# ----------------------------------------------------------------------
# question set
# ----------------------------------------------------------------------

def _group_label(suite, g):
    bits = [g.get("function"), g.get("signatureInterface")]
    if g.get("externalMu"):
        bits.append("externalMu")
    elif g.get("preHash"):
        bits.append(g["preHash"])
    if g.get("deterministic") is True:
        bits.append("deterministic")
    elif g.get("deterministic") is False:
        bits.append("hedged")
    lab = "/".join(b for b in bits if b)
    return f"{suite}/{lab}" if lab else suite


def _questions(param_set, local):
    """The canonical question set for one parameter set.

    Verbatim ACVP prompt groups, filtered to `param_set`, plus the names (never
    the values) of the fields the response must supply. A test case with no
    pinned expected answer is dropped: asking a question this tool cannot mark
    would put an unscoreable case into someone's report.
    """
    out = []
    for suite, alg, mode, rev in _SUITES:
        try:
            P = _load(local, suite, "prompt.json")
            E = _load(local, suite, "expectedResults.json")
        except (FileNotFoundError, OSError):
            continue
        exp = {t["tcId"]: t for g in E["testGroups"] for t in g["tests"]}
        groups = []
        for g in P["testGroups"]:
            if _set_of(g) != param_set:
                continue
            tests = [t for t in g["tests"] if t.get("tcId") in exp]
            if not tests:
                continue
            fields = sorted({k for t in tests for k in exp[t["tcId"]]
                             if k != "tcId"})
            if not fields:
                continue
            grp = {k: v for k, v in g.items() if k != "tests"}
            grp["answerFields"] = fields
            if alg == "LMS" and mode == "sigGen":
                # The responder's own key, reported once per group; each
                # signature is verified under it rather than compared.
                grp["groupAnswerFields"] = ["publicKey"]
            grp["tests"] = tests
            groups.append(grp)
        if groups:
            out.append({"suite": suite, "algorithm": alg, "mode": mode,
                        "revision": rev, "testGroups": groups})
    return out


def _pinned_dir():
    return os.path.join(_pkg_dir(), "vectors")


def _is_pinned(local):
    return bool(local) and os.path.abspath(local) == os.path.abspath(_pinned_dir())


def _where(local):
    """How a message names the source the questions came from."""
    return "the pinned bundle" if _is_pinned(local) else "the vectors read"


def _not_asked(param_set, local, questions):
    """The question groups, by label, that the pinned bundle has for
    param_set and `questions` -- read from another source, a --vector-dir or
    NIST's live files -- lack (pq_verify.coverage: the pinned bundle is the
    measure). A prompt without them never asked them, so a response to it
    covers less than the bundle does for the set. Sorted; empty for the
    pinned bundle itself."""
    if _is_pinned(local):
        return []
    want = {_group_label(s["suite"], g) for s in _questions(param_set, _pinned_dir())
            for g in s["testGroups"]}
    have = {_group_label(s["suite"], g) for s in questions for g in s["testGroups"]}
    return sorted(want - have)


def _prompt_id(questions):
    """sha256 over the canonical question set.

    Recomputable from the pinned bundle alone, so a response can be matched
    back to the exact questions it claims to answer.
    """
    blob = json.dumps(questions, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(blob).hexdigest()


def _count(questions):
    return sum(len(g["tests"]) for s in questions for g in s["testGroups"])


def available_parameter_sets(prompt_dir=None, vector_dir=None, live=False):
    """Every parameter set the resolved vector source can pose questions for."""
    local = _source(prompt_dir, vector_dir, live)
    seen = set()
    for suite, _a, _m, _r in _SUITES:
        try:
            P = _load(local, suite, "prompt.json")
        except (FileNotFoundError, OSError):
            continue
        for g in P["testGroups"]:
            if _set_of(g):
                seen.add(_set_of(g))
    return sorted(seen)


# ----------------------------------------------------------------------
# 1. --emit-prompt
# ----------------------------------------------------------------------

_HOW_TO_RESPOND = [
    "Run every test case below through your implementation.",
    "For each test case return an object with its tcId plus the fields named "
    "in that group's answerFields.",
    "Byte values are hex strings; case is not significant. testPassed is a "
    "JSON boolean (true/false), not a string.",
    "Group your answers by suite and keep tgId/tcId unchanged, so each answer "
    "can be matched to its question.",
    "Copy promptId and parameterSet into the response unchanged. Without them "
    "pq-verify cannot confirm you answered this question set.",
    "Return every test case. Unanswered cases are reported as unanswered; "
    "they are never scored as passes.",
    "artifact is optional and, if given, is recorded as a vendor assertion "
    "only: pq-verify did not load your binary and does not verify that hash.",
]


FRESH_SOURCE = ("fresh: derived from an auditor-held seed; these questions and "
                "their answers are published nowhere")


def build_prompt(param_set, prompt_dir=None, vector_dir=None, live=False,
                 fresh=None):
    """The question document for `param_set`. Contains no expected answers.

    fresh=(seed, count) poses questions derived from `seed` (pq_verify.fresh)
    instead of NIST's published ones.
    """
    local = _source(prompt_dir, vector_dir, live)
    if fresh is not None:
        from .fresh import build
        questions, _exp = build(param_set, fresh[0], fresh[1])
    else:
        questions = _questions(param_set, local)
    if not questions:
        known = available_parameter_sets(prompt_dir, vector_dir, live)
        raise ValueError(
            f"no questions for parameter set {param_set!r} in {_where(local)}. "
            f"Known: {', '.join(known) if known else '(no vectors available)'}")
    pid = _prompt_id(questions)
    doc = {
        "schema": PROMPT_SCHEMA,
        "schema_version": SCHEMA_VERSION,
        "toolVersion": VERSION,
        "generated": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "parameterSet": param_set,
        "promptId": pid,
        "questionCount": _count(questions),
        "fresh": fresh is not None,
        "vectorSource": FRESH_SOURCE if fresh is not None else _source_label(local, param_set),
        "vectorBundleSha256": (_bundle_sha256() if local and fresh is None else None),
        "scope": (("These questions were generated for this audit and their "
                   "answers exist nowhere yet, so a correct response shows the "
                   "responder computed the standard on unseen inputs. "
                   if fresh is not None else
                   "These are NIST's published ACVP questions; their answers "
                   "are public, so a matching response shows the answers were "
                   "obtained, not that they were computed. Use --fresh-key FILE "
                   "for an audit. ")
                  + "Either way the result is not bound to any binary: "
                    "pq-verify did not load the code that produced the answers."),
        "howToRespond": _HOW_TO_RESPOND,
        "responseSchema": {
            "schema": RESPONSE_SCHEMA,
            "schema_version": SCHEMA_VERSION,
            "promptId": pid,
            "parameterSet": param_set,
            "implementation": {"name": "<optional>", "version": "<optional>"},
            "artifact": {"sha256": "<optional, recorded as a vendor assertion>"},
            "suites": [{
                "suite": "<one of: " + ", ".join(s["suite"] for s in questions) + ">",
                "testGroups": [{"tgId": 0, "tests": [{"tcId": 0}]}],
            }],
        },
        "suites": questions,
    }
    return doc


def emit_prompt(param_set, out_path=None, prompt_dir=None, vector_dir=None,
                live=False, verbose=True, fresh_key=None, fresh_count=None):
    """Write the question set for `param_set` to `out_path` (.gz honoured).

    With fresh_key, the questions are fresh (pq_verify.fresh): a new seed is
    drawn, and written to `fresh_key` -- which must not already exist -- for
    --verify-response to recompute the answers from.
    """
    fresh = None
    if fresh_key is not None:
        from .fresh import new_seed
        if os.path.exists(fresh_key):
            raise ValueError(f"{fresh_key} already exists; a fresh key is never "
                             f"overwritten (it may be the only copy of a seed)")
        fresh = (new_seed(), fresh_count)
    doc = build_prompt(param_set, prompt_dir=prompt_dir, vector_dir=vector_dir,
                       live=live, fresh=fresh)
    if out_path is None:
        out_path = (f"pq-verify-fresh-prompt-{param_set}.json" if fresh else
                    f"pq-verify-prompt-{param_set}.json")
    d = os.path.dirname(os.path.abspath(out_path))
    if d:
        os.makedirs(d, exist_ok=True)
    if fresh is not None:
        from .fresh import write_key
        write_key(fresh_key, param_set, fresh[0], fresh[1], doc["promptId"],
                  doc["questionCount"])
    if out_path.endswith(".gz"):
        with gzip.open(out_path, "wt") as fh:
            json.dump(doc, fh, indent=2)
    else:
        with open(out_path, "w") as fh:
            json.dump(doc, fh, indent=2)

    if verbose:
        print("=" * 68)
        print(f"  ACVP PROMPT — {param_set}")
        print("=" * 68)
        print(f"  vectors    : {doc['vectorSource']}")
        print(f"  promptId   : {doc['promptId']}")
        print(f"  questions  : {doc['questionCount']}")
        for s in doc["suites"]:
            n = sum(len(g["tests"]) for g in s["testGroups"])
            print(f"    {s['suite']:30s} {n:5d}  "
                  f"({len(s['testGroups'])} group(s))")
        print(f"  wrote      : {out_path}  "
              f"({os.path.getsize(out_path) / 1048576.0:.1f} MiB)")
        if fresh is None:
            gone = _not_asked(param_set, _source(prompt_dir, vector_dir, live), doc["suites"])
            if gone:
                print(f"  NOT ASKED  : {len(gone)} group(s) the pinned bundle has for "
                      f"{param_set}; the vectors read lack them, or their answers:")
                for g in gone[:_MAX_LISTED]:
                    print(f"               - {g}")
                print("               a response to this prompt is INCOMPLETE, "
                      "not VERIFIED")
        if fresh is not None:
            print(f"  fresh key  : {fresh_key}  (KEEP PRIVATE; do not send it "
                  f"with the prompt)")
        print("=" * 68)
        print("  Answers are NOT in this file. Run the questions through the")
        print("  implementation, then check the response with:")
        if fresh is not None:
            print(f"      pq-verify --verify-response <response.json> "
                  f"--fresh-key {fresh_key}")
        else:
            src = (f" --vector-dir {prompt_dir or vector_dir}" if (prompt_dir or vector_dir)
                   else " --live" if live else "")
            print(f"      pq-verify --verify-response <response.json>{src}")
            print("  These are NIST's PUBLISHED questions: their answers are")
            print("  public, so a match proves nothing about an implementation.")
            print("  For an audit, add --fresh-key FILE.")
        print("=" * 68)
    return out_path


# ----------------------------------------------------------------------
# 2. --verify-response
# ----------------------------------------------------------------------

def _norm_hex(v):
    """Normalise a hex answer, or None if it is not one."""
    if not isinstance(v, str):
        return None
    s = "".join(v.split())
    if s[:2].lower() == "0x":
        s = s[2:]
    s = s.upper()
    if len(s) % 2 or not s:
        return None
    if any(c not in "0123456789ABCDEF" for c in s):
        return None
    return s


def _flatten_answers(doc):
    """(param_set, prompt_id, {suite: {tcId: answer}}, meta) from a response.

    Accepts pq-verify's own response schema, a raw ACVP response document, or
    a list of raw ACVP response documents -- so a vendor whose harness already
    emits ACVP responses does not have to reshape anything.
    """
    answers, meta, dups, groups_of = {}, {}, [], {}
    param_set = prompt_id = None

    def _take_raw(d):
        alg, mode, rev = d.get("algorithm"), d.get("mode"), d.get("revision")
        if not all(isinstance(x, str) and x for x in (alg, mode, rev)):
            return None
        return f"{alg}-{mode}-{rev}"

    def _absorb(suite, groups):
        # Everything here came out of a file someone else wrote. A malformed
        # response is CANNOT VERIFY, never a traceback: shapes are checked at
        # every level rather than assumed, and a tcId must be usable as a key
        # and match the integers ACVP uses.
        if not isinstance(suite, str) or not isinstance(groups, list):
            return
        bucket = answers.setdefault(suite, {})
        for g in groups:
            if not isinstance(g, dict):
                continue
            tests = g.get("tests")
            if not isinstance(tests, list):
                continue
            for t in tests:
                if not isinstance(t, dict):
                    continue
                tc = t.get("tcId")
                if isinstance(tc, int) and not isinstance(tc, bool):
                    # A second answer to the same question used to replace the
                    # first, so "wrong, then right" verified. Two answers make
                    # the response ambiguous whatever they say: keep the first
                    # and record the duplicate, which blocks VERIFIED.
                    if tc in bucket:
                        dups.append(f"{suite} tcId {tc}")
                    else:
                        bucket[tc] = t
                        groups_of[(suite, tc)] = g

    if isinstance(doc, list):
        for d in doc:
            if not isinstance(d, dict):
                continue
            s = _take_raw(d)
            if s:
                _absorb(s, d.get("testGroups"))
    elif isinstance(doc, dict):
        param_set = doc.get("parameterSet")
        prompt_id = doc.get("promptId")
        for k in ("implementation", "artifact", "toolVersion", "generated"):
            if k in doc:
                meta[k] = doc[k]
        if not isinstance(param_set, str):
            param_set = None
        if not isinstance(prompt_id, str):
            prompt_id = None
        if isinstance(doc.get("suites"), list):
            for s in doc["suites"]:
                if isinstance(s, dict) and isinstance(s.get("suite"), str):
                    _absorb(s["suite"], s.get("testGroups"))
        elif doc.get("testGroups") is not None:
            s = _take_raw(doc)
            if s:
                _absorb(s, doc["testGroups"])
    meta["duplicates"] = dups
    meta["groups_of"] = groups_of
    return param_set, prompt_id, answers, meta


def _infer_param_set(answers, local):
    """Which parameter set the answered tcIds belong to, per the pinned prompts."""
    found = set()
    for suite, _a, _m, _r in _SUITES:
        if suite not in answers:
            continue
        try:
            P = _load(local, suite, "prompt.json")
        except (FileNotFoundError, OSError):
            continue
        for g in P["testGroups"]:
            ps = _set_of(g)
            if not ps:
                continue
            for t in g["tests"]:
                if t.get("tcId") in answers[suite]:
                    found.add(ps)
    return sorted(found)


def _compare(field, want, got):
    """('ok'|'mismatch'|'malformed', note). Never mutates or prints secrets."""
    if isinstance(want, bool):
        if not isinstance(got, bool):
            return "malformed", (f"{field}: expected a JSON boolean, got "
                                 f"{type(got).__name__}")
        return ("ok" if got == want else "mismatch",
                None if got == want else f"{field}: answered {got}, expected {want}")
    if isinstance(want, str):
        w = _norm_hex(want)
        g = _norm_hex(got)
        if g is None:
            return "malformed", f"{field}: not an even-length hex string"
        if w == g:
            return "ok", None
        if len(g) != len(w):
            return "mismatch", (f"{field}: {len(g) // 2} bytes, expected "
                                f"{len(w) // 2}")
        # Show where they part: two signatures that share a long prefix
        # print identically if only the first bytes are shown.
        i = next(k for k in range(len(w)) if g[k] != w[k]) // 2 * 2
        lo = max(0, i - 8)
        return "mismatch", (f"{field}: first differs at byte {i // 2}: "
                            f"…{g[lo:lo + _PREFIX]}… expected …{w[lo:lo + _PREFIX]}…")
    # A pinned answer of a type this comparator does not model must not be
    # silently treated as a pass.
    return "malformed", f"{field}: unsupported expected type {type(want).__name__}"


def _artifact_field(meta):
    """The binding, as data. This path never loads a binary, so bound is False."""
    claimed = None
    a = meta.get("artifact")
    if isinstance(a, dict):
        claimed = a.get("sha256")
    elif isinstance(a, str):
        claimed = a
    summary = "none — vendor-supplied response"
    if isinstance(claimed, str) and claimed.strip():
        summary += (f" (vendor asserts sha256 {shown(claimed.strip(), 80)}, "
                    f"not verified by pq-verify)")
    else:
        claimed = None
    return {"bound": False, "sha256": None, "summary": summary,
            "vendor_asserted_sha256": claimed,
            "detail": ("No binary was loaded. A passing response shows the "
                       "responder computes the standard correctly for these "
                       "inputs; it does not identify the code that did so.")}


def verify_response(response_path, prompt_dir=None, vector_dir=None, live=False,
                    param_set=None, verbose=True, fresh_key=None):
    """Check a response file, byte-exact, against the expected answers of the
    vectors read: the pinned bundle, unless vector_dir, prompt_dir or live
    names another source.

    Returns a result dict; `verified` is True only when every question in the
    prompt was answered and every answer matched, and the prompt asked every
    group the pinned bundle has for the set: with vector_dir or live, a group
    that source lacks was never asked, and the result is INCOMPLETE
    ('not_asked' lists them).
    """
    local = _source(prompt_dir, vector_dir, live)
    res = {
        "schema": "pq-verify/response-result",
        "schema_version": SCHEMA_VERSION,
        "response_file": os.path.abspath(response_path),
        "response_sha256": None,
        "parameter_set": param_set,
        "prompt_id": None, "response_prompt_id": None,
        "prompt_binding": "absent",
        "vector_source": _source_label(local),
        "questions": 0, "answered": 0, "unanswered": 0, "not_asked": [],
        "passed": 0, "total": 0, "malformed": 0, "duplicates": [],
        "unknown": [], "detail": {}, "findings": [], "finding_rules": [],
        "finding_keys": [],
        "implementation": None,
        "artifact": {"bound": False, "sha256": None,
                     "summary": "none — vendor-supplied response"},
        "status": "CANNOT VERIFY", "verified": False,
        "fresh": fresh_key is not None,
        "answers_public": fresh_key is None,
    }

    def _stop(msg):
        add_finding(res["findings"], res["finding_rules"], res["finding_keys"],
                    "PQV000", "cannot-verify", "cannot verify: " + msg)
        DEGRADED["skipped_checks"].append("response verification")
        if verbose:
            _print(res)
        return res

    key = None
    if fresh_key is not None:
        from .fresh import read_key, FreshError
        try:
            key = read_key(fresh_key)
        except FreshError as exc:
            return _stop(str(exc))
        res["vector_source"] = FRESH_SOURCE
        if param_set and param_set != key["param_set"]:
            return _stop(f"the fresh key is for {key['param_set']}, not {param_set}")
        param_set = key["param_set"]
    if not os.path.exists(response_path):
        return _stop(f"no such response file: {response_path}")
    res["response_sha256"] = _file_sha256(response_path)
    try:
        doc = _read_json(response_path)
    except RecursionError:
        # Deeply nested JSON exhausts the decoder's stack, and how deep is too
        # deep varies by interpreter -- 2000 levels survives on 3.12 and does
        # not on 3.9. RecursionError is a RuntimeError, so it slipped past the
        # ValueError handler and tracebacked out of the CLI on the older one.
        return _stop("response file is nested too deeply to parse safely")
    except (ValueError, OSError, EOFError, zlib.error) as exc:
        # EOFError: a truncated .json.gz, which used to traceback out of the
        # CLI. BadGzipFile is an OSError; UnicodeDecodeError a ValueError.
        return _stop(f"response file is not readable JSON ({exc})")

    ps, claimed_id, answers, meta = _flatten_answers(doc)
    groups_of = meta.pop("groups_of", {})
    lms_leaves = {}
    res["response_prompt_id"] = claimed_id
    res["implementation"] = meta.get("implementation")
    res["duplicates"] = meta.get("duplicates", [])
    res["artifact"] = _artifact_field(meta)
    if not answers:
        return _stop("no answers found — expected a 'suites' list, or an ACVP "
                     "response document with algorithm/mode/revision and "
                     "testGroups")

    if key is not None and ps and ps != param_set:
        return _stop(f"the response answers {ps}; the fresh key is for {param_set}")
    param_set = param_set or ps
    if not param_set:
        guess = _infer_param_set(answers, local)
        if len(guess) == 1:
            param_set = guess[0]
        elif not guess:
            return _stop("cannot tell which parameter set this answers; none "
                         f"of its tcIds appear in the prompts of {_where(local)}")
        else:
            return _stop("answers span several parameter sets "
                         f"({', '.join(guess)}); emit and answer one prompt "
                         "per parameter set")
    res["parameter_set"] = param_set
    fresh_expected = None
    if key is not None:
        from .fresh import build, FreshError
        try:
            questions, fresh_expected = build(param_set, key["seed"], key["count"])
        except FreshError as exc:
            return _stop(str(exc))
        if key["prompt_id"] and _prompt_id(questions) != key["prompt_id"]:
            return _stop(
                "the questions re-derived from the fresh key differ from the ones "
                f"issued (key written by pq-verify {key['tool_version']}, this is "
                f"{VERSION}); verify with the version that emitted the prompt")
    else:
        res["vector_source"] = _source_label(local, param_set)
        try:
            questions = _questions(param_set, local)
        except (FileNotFoundError, OSError) as exc:
            return _stop(f"vectors unavailable ({exc})")
    if not questions:
        return _stop(f"no questions for parameter set {param_set!r} in {_where(local)}")
    res["prompt_id"] = _prompt_id(questions)
    res["questions"] = _count(questions)
    if key is None:
        res["not_asked"] = _not_asked(param_set, local, questions)

    if claimed_id:
        if claimed_id == res["prompt_id"]:
            res["prompt_binding"] = "confirmed"
        else:
            res["prompt_binding"] = "mismatch"
            return _stop(
                "promptId does not match this question set — the response "
                "answers a different prompt (or a different vector snapshot). "
                f"expected {res['prompt_id']}, response says {claimed_id}")

    # ---- score, per test case -------------------------------------------
    remaining = {s: dict(a) for s, a in answers.items()}
    for suite_q in questions:
        suite = suite_q["suite"]
        if fresh_expected is not None:
            exp = fresh_expected[suite]
        else:
            try:
                E = _load(local, suite, "expectedResults.json")
            except (FileNotFoundError, OSError) as exc:
                return _stop(f"expected results unavailable for {suite} ({exc})")
            exp = {t["tcId"]: t for g in E["testGroups"] for t in g["tests"]}
        got_suite = remaining.setdefault(suite, {})
        for g in suite_q["testGroups"]:
            label = _group_label(suite, g)
            tally = res["detail"].setdefault(label, [0, 0, 0])
            for t in g["tests"]:
                tc = t["tcId"]
                tally[2] += 1
                res["total"] += 1
                ans = got_suite.pop(tc, None)
                if ans is None:
                    res["unanswered"] += 1
                    continue
                tally[1] += 1
                res["answered"] += 1
                verdict = "ok"
                if _is_lms_siggen(suite_q):
                    st, note = _score_lms_siggen(g, t, ans, groups_of.get((suite, tc)),
                                                 lms_leaves, tc)
                    if st == "ok":
                        tally[0] += 1
                        res["passed"] += 1
                    else:
                        if st == "malformed":
                            res["malformed"] += 1
                        add_finding(res["findings"], res["finding_rules"], res["finding_keys"],
                                    "PQV000" if st == "malformed" else "PQV006",
                                    f"case:{label}:{tc}",
                                    f"response: {label} tcId {tc} {st} — {note}")
                    continue
                # Score only against fields the pinned answers actually carry
                # for this test case. A group's answerFields is the union over
                # its tests, so an irregular group must not crash the run --
                # and must not be scored against a value that does not exist.
                fields = [f for f in g["answerFields"] if f in exp[tc]]
                if not fields:
                    res["malformed"] += 1
                    add_finding(res["findings"], res["finding_rules"], res["finding_keys"],
                                "PQV000", f"case:{label}:{tc}:no-expected",
                                f"cannot verify: {label} tcId {tc} has no pinned "
                                f"expected value to check against")
                    continue
                for field in fields:
                    if field not in ans:
                        verdict = "malformed"
                        add_finding(res["findings"], res["finding_rules"], res["finding_keys"],
                                    "PQV000", f"case:{label}:{tc}:field:{field}:missing",
                                    f"response: {label} tcId {tc} malformed — missing "
                                    f"answer field {field!r}")
                        continue
                    st, note = _compare(field, exp[tc][field], ans[field])
                    if st != "ok":
                        verdict = "malformed" if st == "malformed" else (
                            verdict if verdict == "malformed" else "mismatch")
                        add_finding(res["findings"], res["finding_rules"], res["finding_keys"],
                                    "PQV000" if st == "malformed" else "PQV006",
                                    f"case:{label}:{tc}:field:{field}",
                                    f"response: {label} tcId {tc} "
                                    f"{'malformed' if st == 'malformed' else 'mismatch'}"
                                    f" — {note}")
                if verdict == "ok":
                    tally[0] += 1
                    res["passed"] += 1
                elif verdict == "malformed":
                    res["malformed"] += 1

    for suite, left in remaining.items():
        for tc in sorted(left):
            res["unknown"].append(f"{suite} tcId {tc}")

    res["detail"] = {k: tuple(v) for k, v in sorted(res["detail"].items())}

    # ---- verdict ---------------------------------------------------------
    if res["unanswered"]:
        add_finding(res["findings"], res["finding_rules"], res["finding_keys"],
                    "PQV000", "coverage:unanswered",
                    f"cannot verify: {res['unanswered']} of {res['questions']} "
                    f"questions unanswered — this response covers less than the prompt")
        DEGRADED["skipped_checks"].append(
            f"response coverage ({param_set}: {res['unanswered']} unanswered)")
    gone = res["not_asked"]
    if gone:
        listed = gone[:_MAX_LISTED]
        add_finding(res["findings"], res["finding_rules"], res["finding_keys"],
                    "PQV000", "coverage:not-asked",
                    f"cannot verify: {len(gone)} question group(s) the pinned bundle "
                    f"has for {param_set} were never asked: the vectors read lack them, "
                    f"or their answers ({', '.join(listed)}"
                    f"{', …' if len(gone) > len(listed) else ''})")
        DEGRADED["skipped_checks"].append(
            f"response coverage ({param_set}: {len(gone)} group(s) of the pinned "
            f"bundle never asked)")
    if res["unknown"]:
        listed = res["unknown"][:_MAX_LISTED]
        add_finding(res["findings"], res["finding_rules"], res["finding_keys"],
                    "PQV000", "coverage:unknown-tcids",
                    f"cannot verify: {len(res['unknown'])} answer(s) reference tcIds "
                    f"that are not in this prompt ({', '.join(listed)}"
                    f"{', …' if len(res['unknown']) > len(listed) else ''})")

    if res["duplicates"]:
        listed = res["duplicates"][:_MAX_LISTED]
        add_finding(res["findings"], res["finding_rules"], res["finding_keys"],
                    "PQV006", "coverage:duplicates",
                    f"response: {len(res['duplicates'])} question(s) answered more "
                    f"than once ({', '.join(listed)}"
                    f"{', …' if len(res['duplicates']) > len(listed) else ''}) — two "
                    f"answers to one question make the response ambiguous")

    failed = res["answered"] - res["passed"]
    if failed or res["duplicates"]:
        res["status"] = "FINDINGS PRESENT"
    elif res["unanswered"] or res["unknown"] or gone:
        res["status"] = "INCOMPLETE"
    elif res["total"]:
        res["status"] = "VERIFIED"
    res["verified"] = (res["status"] == "VERIFIED")

    if verbose:
        _print(res)
    return res


def _print(res):
    print("=" * 68)
    print(f"  ACVP RESPONSE VERIFICATION — {shown(res['parameter_set'] or '(unknown)')}")
    print("=" * 68)
    print(f"  response  : {shown(os.path.basename(res['response_file']))}")
    print(f"  sha256    : {res['response_sha256'] or '(unreadable)'}")
    print(f"  vectors   : {res['vector_source']}")
    print(f"  promptId  : {shown(res['prompt_id'] or '(not computed)')}")
    print(f"  binding   : {res['prompt_binding']}"
          + {"confirmed": "  (answers this exact question set)",
             "absent": "  (response carried no promptId — answers still "
                       "checked, question set not confirmed)",
             "mismatch": "  (answers a DIFFERENT question set)"}
            .get(res["prompt_binding"], ""))
    impl = res.get("implementation")
    if impl:
        print(f"  claimed   : {shown(impl)}")
    print(f"  artifact  : {shown(res['artifact']['summary'], 400)}")
    if res["detail"]:
        print("-" * 68)
        for label, (ok, ans, tot) in res["detail"].items():
            if ans == 0:
                mark, note = "NOT RUN", "  (unanswered)"
            elif ok < ans:
                mark, note = "**FAIL**", (f"  ({ans} answered)" if ans != tot else "")
            elif ans < tot:
                mark, note = "PARTIAL", f"  ({ans} answered)"
            else:
                mark, note = "PASS", ""
            print(f"  {mark:9s} {shown(label):44s} {ok:4d}/{tot}{note}")
    print("-" * 68)
    print(f"  answered  : {res['answered']} of {res['questions']} asked"
          + (f"   ({res['unanswered']} unanswered)" if res["unanswered"] else ""))
    if res.get("not_asked"):
        print(f"  not asked : {len(res['not_asked'])} group(s) the pinned bundle has, "
              f"which the vectors read do not pose")
    print(f"  matched   : {res['passed']} of {res['answered']} answered "
          f"byte-exact vs "
          + ("answers computed now from the fresh key" if res.get("fresh")
             else "pinned NIST values"
             if str(res.get("vector_source", "")).startswith("pinned bundle")
             else "the expected values in the vectors read")
          + (f"   ({res['passed']} of {res['questions']} asked)"
             if res["unanswered"] else ""))
    if res["malformed"]:
        print(f"  malformed : {res['malformed']}")
    if res["findings"]:
        print("-" * 68)
        for f in res["findings"][:_MAX_LISTED]:
            print(f"    - {shown(f, 400)}")
        if len(res["findings"]) > _MAX_LISTED:
            print(f"    … and {len(res['findings']) - _MAX_LISTED} more")
    print("=" * 68)
    print(f"  RESULT: {res['status']}")
    if res.get("fresh"):
        print("  SCOPE: fresh questions, answered nowhere before this audit: the")
        print("  responder computed the standard correctly on unseen inputs.")
    else:
        print("  SCOPE: NIST's PUBLISHED questions. Their answers are public, so")
        print("  a match shows the answers were obtained, not computed. Use")
        print("  --emit-prompt SET --fresh-key FILE for an audit.")
    print("  No binary was loaded, so the result is not bound to any artifact")
    print("  — see the artifact field above.")
    print("=" * 68)
