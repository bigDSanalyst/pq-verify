"""The library audits' verdict comes from the outcome of each stage
(pq_verify.verdict), whatever goes wrong on the way: --audit-kem, --audit-dsa,
--audit-slhdsa, --audit-fndsa, --audit-hqc, --audit-hbs, --audit-harness and
--audit-contained.

Through 2.24.0 these audits compared how many checks ran with how many
passed. NIST's own stages were guarded in the first three
(pq_verify.coverage). Any other stage that never ran, an edge-case stage, the
accumulated vectors, a constant-time operation, was in neither count, so the
audit was VERIFIED, exit 0, without it; and so was a harness's or an LMS
library's without one of NIST's. Nothing in the code loses a stage while the
others pass; the tests below take each one away in turn. The reports, for
their part, repeated the status their audit gave.

Each audit runs through the CLI on the repository's own test libraries. To
keep them quick, constant time is a stand-in for Valgrind's result, ML-DSA's
accumulated vectors and the checks of an FN-DSA signer are stand-ins, and most
of ML-DSA's edge cases and of LMS's and XMSS's vectors are left out: what is
under test is what becomes of a stage's result. The reference harness is
called in this process, and remembers its answers. test_pqverify.py runs the
real ones.

tests/test_pqverify.py lists these tests by name (_ROUTE_TESTS), and Classic
McEliece's, which are there.
"""
import copy
import functools
import importlib.util
import json
import re
import shlex
import sys

import pytest

from tests.audit_results import as_audited
from tests.test_pqverify import (_IN_PROCESS_SHIMS, _canned_ct, _cli, _contained_lib,
                                 _decaps_groups, _dsa_shim, _fndsa_shim, _hbs_shim, _hqc_shim,
                                 _isolated_degraded, _kem_vector_dir, _mlkem_ref_so,
                                 _ref_harness, _slhdsa_oracle, _vector_dir)

# Each route: the audit's flag, its parameter set, the stages that pass on a
# correct library, and those that library has nothing for. Names with spaces
# in them are separated by commas.
_ROUTES = {
    "ML-KEM": (
        "--audit-kem", "ML-KEM-768",
        "keyGen encaps decaps ekCheck dkCheck edgeValid edgeEk edgeDk accumulated "
        "ct:encaps ct:decaps",
        "edgeLength"),
    "ML-DSA": (
        "--audit-dsa", "ML-DSA-65",
        "keyGen sigGenInternal sigGenPure sigGenPreHash sigVerInternal sigVerPure "
        "sigVerPreHash edge:sigVerify edge:sigGen edge:edgeLength accumulated "
        "ct:keyGen ct:sign",
        "sigGenMu sigVerMu preHashVerify"),
    "ML-DSA, mldsa-native's API": (
        "--audit-dsa", "ML-DSA-65",
        "keyGen sigGenPure sigGenPreHash sigVerPure sigVerPreHash preHashVerify "
        "edge:sigVerify edge:sigGen accumulated ct:keyGen ct:sign",
        "sigGenInternal sigVerInternal sigGenMu sigVerMu edge:edgeLength"),
    "ML-DSA, its own randomness": (
        "--audit-dsa", "ML-DSA-65",
        "sigVerPure sigGenVerify roundTrip edge:sigVerify edge:edgeLength ct:keyGen ct:sign",
        "keyGen sigGenInternal sigGenPure sigGenPreHash sigGenMu sigVerInternal "
        "sigVerPreHash sigVerMu preHashVerify edge:sigGen accumulated"),
    "SLH-DSA": (
        "--audit-slhdsa", "SLH-DSA-SHA2-128f",
        "keyGen keyGenRBG sigGenInternal sigGenPure sigGenPreHash sigVerInternal "
        "sigVerPure sigVerPreHash preHashVerify contextLength unknownPreHash "
        "rbgFailure sizes",
        ""),
    "SLH-DSA, liboqs's API": (
        "--audit-slhdsa", "SLH-DSA-SHA2-128f",
        "keyGenRBG sigGenInternal sigGenPure sigGenPreHash sigVerInternal sigVerPure "
        "sigVerPreHash preHashVerify contextLength sizes",
        "keyGen unknownPreHash rbgFailure"),
    "SLH-DSA, liboqs's API, its own randomness": (
        "--audit-slhdsa", "SLH-DSA-SHA2-128f",
        "sigGenInternal sigVerInternal sigVerPure sigVerPreHash preHashVerify roundTrip "
        "contextLength sizes",
        "keyGen keyGenRBG sigGenPure sigGenPreHash unknownPreHash rbgFailure"),
    "FN-DSA": (
        "--audit-fndsa", "FN-DSA-512",
        "verify open reject keyGen sign sampler fpr_scaled fpr_add fpr_mul fpr_div "
        "fpr_sqrt fpr_expm_p63 ct:sign",
        ""),
    "HQC": (
        "--audit-hqc", "HQC-1",
        "encode rm-decode rm-symmetry rs-decode code-decode bounds",
        ""),
    "LMS/XMSS": (
        "--audit-hbs", None,
        "LMS verify [NIST], LMS verify [pqc-kat], LMS verify [liboqs], LMS verify [RFC 8554], "
        "LMS keyGen [NIST], LMS keyGen [pqc-kat], LMS sigGen [pqc-kat], LMS malformed, "
        "LMS state, XMSS verify [pqc-kat], XMSS verify [liboqs], XMSS keyGen [pqc-kat], "
        "XMSS sigGen [pqc-kat], XMSS malformed, XMSS^MT verify [liboqs], XMSS^MT malformed",
        "XMSS state, XMSS^MT state"),
    "harness, ML-KEM": (
        "--audit-harness", "ML-KEM-512",
        "keyGen encaps decaps ekCheck dkCheck edgeValid edgeEk edgeDk edgeLength accumulated",
        ""),
    "harness, ML-KEM, its own randomness": (
        "--audit-harness", "ML-KEM-512",
        "decaps ekCheck dkCheck roundTrip edgeValid edgeEk edgeDk edgeLength",
        "keyGen encaps accumulated"),
    "harness, ML-KEM, seeds for keys": (
        "--audit-harness", "ML-KEM-512",
        "keyGen encaps ekCheck decapsSeed edgeValid edgeEk edgeLength accumulated",
        "decaps dkCheck edgeDk"),
    "harness, ML-KEM, seeds for keys, its own randomness": (
        "--audit-harness", "ML-KEM-512",
        "ekCheck roundTrip decapsSeed edgeEk edgeLength",
        "keyGen encaps decaps dkCheck edgeValid edgeDk accumulated"),
    "harness, ML-DSA": (
        "--audit-harness", "ML-DSA-44",
        "keyGen sigGenInternal sigGenPure sigGenPreHash sigVerInternal sigVerPure "
        "sigVerPreHash preHashVerify edge:sigVerify edge:sigGen edge:edgeLength accumulated",
        "sigGenMu sigVerMu"),
    "harness, ML-DSA, its own randomness": (
        "--audit-harness", "ML-DSA-44",
        "sigVerInternal sigVerPure sigVerPreHash sigGenVerify preHashVerify roundTrip "
        "edge:sigVerify edge:edgeLength",
        "keyGen sigGenInternal sigGenPure sigGenPreHash sigGenMu sigVerMu edge:sigGen "
        "accumulated"),
    "harness, ML-DSA, without a context": (
        "--audit-harness", "ML-DSA-44",
        "keyGen sigGenPure sigVerPure sigGenVerify edge:sigVerify edge:sigGen "
        "edge:edgeLength accumulated",
        "sigGenInternal sigGenPreHash sigGenMu sigVerInternal sigVerPreHash sigVerMu "
        "preHashVerify"),
    "harness, ML-DSA, seeds for keys": (
        "--audit-harness", "ML-DSA-44",
        "keyGen sigVerInternal sigVerPure sigVerPreHash sigGenVerify preHashVerify roundTrip "
        "sigGenSeed edge:sigVerify edge:edgeLength accumulated",
        "sigGenInternal sigGenPure sigGenPreHash sigGenMu sigVerMu edge:sigGen"),
    "harness, ML-DSA, seeds for keys, its own randomness": (
        "--audit-harness", "ML-DSA-44",
        "sigVerInternal sigVerPure sigVerPreHash sigGenVerify preHashVerify roundTrip "
        "sigGenSeed edge:sigVerify edge:edgeLength",
        "keyGen sigGenInternal sigGenPure sigGenPreHash sigGenMu sigVerMu edge:sigGen "
        "accumulated"),
    "contained": (
        "--audit-contained", "ML-KEM-512",
        "keyGen encaps decaps ekCheck dkCheck edgeValid edgeEk edgeDk accumulated "
        "fresh:keyGen fresh:encaps fresh:decaps fresh:ekCheck fresh:dkCheck containment bounds",
        "edgeLength"),
}
_FLAGS = {"ML-KEM": "--audit-kem", "ML-DSA": "--audit-dsa", "SLH-DSA": "--audit-slhdsa",
          "FN-DSA": "--audit-fndsa", "HQC": "--audit-hqc", "LMS/XMSS": "--audit-hbs",
          "harness, ML-KEM": "--audit-harness", "contained": "--audit-contained"}
# what an audit is asked besides its library and parameter set
_ASKED = {"--audit-kem": ["--accumulated", "100", "--constant-time"],
          "--audit-dsa": ["--accumulated", "100", "--constant-time"],
          "--audit-fndsa": ["--constant-time"], "--audit-hqc": ["--hqc-seed", "test"],
          "--audit-harness": ["--accumulated", "100"],
          "--audit-contained": ["--accumulated", "100", "--fresh-count", "2"]}
# the reference harness's arguments: correct, and with a fault its audit finds
_HARNESS = {"harness, ML-KEM": ("", "no-ek-check"),
            "harness, ML-KEM, its own randomness": ("none own", "zero-K own"),
            "harness, ML-KEM, seeds for keys": ("seed-dk", None),
            "harness, ML-KEM, seeds for keys, its own randomness": ("seed-dk own", None),
            "harness, ML-DSA": ("", "repeated-hint"),
            "harness, ML-DSA, its own randomness": ("none own", "first-kib own"),
            "harness, ML-DSA, without a context": ("external", None),
            "harness, ML-DSA, seeds for keys": ("seed-sk", None),
            "harness, ML-DSA, seeds for keys, its own randomness": ("seed-sk own", None)}
_KEEP = []                                  # the shims' callbacks


def _names(stages):
    return stages.split(", ") if "," in stages else stages.split()


def _expected(route, without=(), **more):
    """The outcomes of a correct library's audit, less the stages `without`,
    with `more`."""
    _, _, passed, absent = _ROUTES[route]
    out = dict.fromkeys(_names(passed), "pass")
    out.update(dict.fromkeys(_names(absent), "not_applicable"))
    return dict({s: o for s, o in out.items() if s not in without}, **more)


@functools.lru_cache(maxsize=None)
def _dilithium(name):
    """dilithium-py's function, each answer computed once a session."""
    from dilithium_py.ml_dsa import ML_DSA_65
    return functools.lru_cache(maxsize=None)(getattr(ML_DSA_65, name))


def _library(tmp_path, route, faulty=False, **shim):
    """The route's test library, correct or with a fault its audit finds; for
    a harness, its command."""
    if route in _HARNESS:
        pytest.importorskip("kyber_py")
        pytest.importorskip("dilithium_py")
        return shlex.join(_ref_harness() + _HARNESS[route][faulty].split())
    if route == "contained":
        pytest.importorskip("kyber_py")             # the fresh questions' answers
        return _contained_lib(tmp_path, defines=("MUT_NO_EK_CHECK",) if faulty else ())
    everything = (lambda *a: True) if faulty else None
    if route in ("FN-DSA", "HQC", "LMS/XMSS"):
        if route == "FN-DSA":
            so = _fndsa_shim(tmp_path, accept=everything, fpr=())
        elif route == "HQC":
            so = _hqc_shim(tmp_path, fault="tie-high" if faulty else "")
        else:
            so, keep = _hbs_shim(tmp_path, verify=everything, state=True)
            _KEEP.append(keep)
        _IN_PROCESS_SHIMS.add(so)
        return so
    if route == "ML-KEM":
        so = _mlkem_ref_so(tmp_path, defines=("MUT_NO_EK_CHECK",) if faulty else ())
        _IN_PROCESS_SHIMS.add(so)
        return so
    if route.startswith("ML-DSA"):
        pytest.importorskip("dilithium_py")
        if "own randomness" in route:
            shim = dict(source="mldsa_pqclean_shim.c", harness=False,
                        flags=("-DPQVTEST_AS_SHIPPED",))
        elif "mldsa-native" in route:
            shim = dict(source="mldsa_native_shim.c")
        so, keep = _dsa_shim(
            tmp_path, keypair=_dilithium("key_derive"), sign=_dilithium("_sign_internal"),
            verify=(lambda *a: True) if faulty else _dilithium("_verify_internal"), **shim)
        _KEEP.append(keep)
        return so
    if "liboqs" in route:
        shim["shim"] = "slhdsa_oqs_shim.c"
    if "own randomness" in route:
        shim["flags"] = ("-DPQVTEST_NO_HOOK", *shim.get("flags", ()))
    so = _slhdsa_oracle(tmp_path, accept_all=faulty, **shim)
    _IN_PROCESS_SHIMS.add(so)
    return so


def _a_few(cases, n):
    """edge.kem_cases or dsa_cases, the first n of each stage and kind."""
    def few(param_set):
        seen = {}
        for case in cases(param_set):
            kind = (case[0], case[3])
            seen[kind] = seen.get(kind, 0) + 1
            if seen[kind] <= n:
                yield case
    return few


@functools.lru_cache(maxsize=None)
def _reference_harness(*argv):
    """tests/data/crucible_ref_harness.py, run with `argv`, without the pipes:
    answer(request, as JSON) is its reply's outputs or its error. An answer is
    computed once, but for what "own" makes from randomness of its own."""
    path = _ref_harness()[1]
    spec = importlib.util.spec_from_file_location("crucible_ref_harness", path)
    module, ours = importlib.util.module_from_spec(spec), sys.argv
    sys.argv = [path, *argv]
    try:
        spec.loader.exec_module(module)
    finally:
        sys.argv = ours

    def answer(request):
        try:
            return module.handle(json.loads(request)), None
        except Exception as exc:                    # the harness's own rule
            return None, f"{type(exc).__name__}: {exc}"
    known = functools.lru_cache(maxsize=None)(answer)
    return lambda request: (answer if "own" in argv and not re.search(
        "Decaps|Verify", request) else known)(request)


def _in_this_process(Harness, Refused):
    """Harness, over _reference_harness()."""
    class InThisProcess(Harness):
        def __init__(self, argv, timeout=None):
            self.calls, self.answer = 0, _reference_harness(*argv[2:])
            self.implementation = "pq-verify's reference harness"
            self.functions = [f"ML_{f}" for f in (
                "KEM_KeyGen", "KEM_Encaps", "KEM_Decaps", "DSA_KeyGen", "DSA_Sign",
                "DSA_Verify")]

        def call(self, function, inputs=None, params=None):
            self.calls += 1
            outputs, error = self.answer(json.dumps({
                "function": function, "params": params or {},
                "inputs": {k: bytes(v).hex() for k, v in (inputs or {}).items()}}))
            if error:
                raise Refused(error)
            return outputs

        def close(self):
            pass
    return InThisProcess


def _the_cheapest(cases):
    """hbs_audit.cases, a few of each stage's, each of another parameter set:
    those whose tree takes the least work, and of a verifier's, valid ones
    and invalid ones."""
    def few():
        seen = {}
        for c in sorted(cases(), key=lambda c: c.get("cost", 0)):
            sets = seen.setdefault((c["scheme"], c["kind"], c["source"],
                                    c["kind"] == "verify" and c["want"]), set())
            if len(sets) < 3 and c["set"] not in sets:
                sets.add(c["set"])
                yield c
    return few


class _XMSSTree:
    """hbs.XMSSTree for the vectors' own keys, from the vectors' answers:
    building one takes seconds here."""

    def __init__(self, params, *seeds):
        self.seed = b"".join(seeds)

    @staticmethod
    @functools.lru_cache(maxsize=None)
    def answers():
        from pq_verify import hbs_audit
        return {(c["seed"], c.get("index"), c.get("msg")): c["want"] for c in hbs_audit.cases()
                if c["scheme"] == hbs_audit.XMSS and c["kind"] != "verify"}

    def public_key(self, typ):
        return self.answers()[self.seed, None, None]

    def sign(self, msg, index):
        return self.answers()[self.seed, index, msg]


@pytest.fixture
def quick(monkeypatch):
    """The stand-ins the module names, for what is slow."""
    from pq_verify import (accumulated, contained, ct_audit, dsa_audit, edge, fndsa_audit,
                           fndsa_stats, harness_audit, hbs, hbs_audit)
    clean = {"stages": {"encaps": (1, 1), "decaps": (1, 1)},
             "leaks": {"encaps": [], "decaps": []}, "failed": {}, "divisions": {}}
    monkeypatch.setattr(ct_audit, "run_kem", lambda *a, **k: clean)
    ops = {"keyGen": (1, 1), "sign": (1, 1)}
    monkeypatch.setattr(dsa_audit, "_constant_time", lambda v, ps: (ops, {
        "stages": ops, "leaks": {"keyGen": [], "sign": []},
        "findings": {"keyGen": [], "sign": []}, "policy": "stand-in", "divisions": {},
        "coverage": dict.fromkeys(("native_calls", "memcheck_calls", "memcheck_attempts",
                                   "hint_rejections"), 1)}))
    # it takes its keys from seeds, as the real one does
    monkeypatch.setattr(accumulated, "run_dsa",
                        lambda v, ps, n: v.keygen(bytes(32)) and (True, "stand-in"))
    monkeypatch.setattr(edge, "dsa_cases", _a_few(edge.dsa_cases, 4))
    # nothing here can sign as Falcon does: what its signer's checks record
    run, ct = fndsa_audit.run, _canned_ct("sign")

    def with_a_signer(v):
        tally = run(v)
        for stage in ("keyGen", "sign"):
            assert tally.na.pop(stage)
            tally.rec(stage, True, "stand-in")
        return tally
    monkeypatch.setattr(fndsa_audit, "run", with_a_signer)
    monkeypatch.setattr(fndsa_stats, "run", lambda v, tally, *a, **k: tally.rec(
        "sampler", True, "stand-in") or {"signatures": 1, "checks": {}})
    monkeypatch.setattr(fndsa_audit, "_constant_time", lambda v: (dict(ct["stages"]), ct))
    _XMSSTree.answers()
    monkeypatch.setattr(hbs, "XMSSTree", _XMSSTree)
    monkeypatch.setattr(hbs_audit, "cases", _the_cheapest(hbs_audit.cases))
    assert contained.ContainedHarness       # a subclass of the real one
    monkeypatch.setattr(harness_audit, "Harness", _in_this_process(
        harness_audit.Harness, harness_audit.Refused))


def _audit(tmp_path, route, so, *more):
    """The route's audit of `so` through the CLI: (exit status, what it
    printed, its JSON report)."""
    flag, param_set = _ROUTES[route][:2]
    argv = [flag, so, *([param_set] if param_set else []), *more, *_ASKED.get(flag, [])]
    out = tmp_path / "report.json"
    with _isolated_degraded():
        code, text = _cli(*argv, "--json", str(out))
    doc = json.loads(out.read_text())
    # each finding has its rule and its key, and the summary counts them all
    assert (len(doc["findings"]) == len(doc["finding_rules"]) == len(doc["finding_keys"])
            == doc["summary"]["findings"])
    return code, text, doc


def _lose(monkeypatch, stage):
    """Take the stage's result out of the audit's tally once every stage has
    run, as if its code had not: as the audit looks for NIST's stages
    (pq_verify.coverage), or where it makes the outcomes."""
    from pq_verify import coverage, verdict

    def without_it(real):
        def f(tally, *args, **kw):
            if stage in tally:
                passed, total = tally.pop(stage)
                assert passed == total > 0      # it did run: only its result is lost
            return real(tally, *args, **kw)
        return f
    for module, name in ((coverage, "require"), (verdict, "stage_outcomes")):
        monkeypatch.setattr(module, name, without_it(getattr(module, name)))


# ----------------------------------------------------------------------
# Every stage accounted for, and none lost
# ----------------------------------------------------------------------

@pytest.mark.parametrize("route", _ROUTES)
def test_an_audit_that_verifies_reports_the_outcome_of_every_stage(tmp_path, quick, route):
    """The control for all the rest: a correct library verifies, and the
    report says what became of each stage, one it has nothing for included.
    The console has a line for each stage that ran."""
    code, text, doc = _audit(tmp_path, route, _library(tmp_path, route))
    assert (code, doc["status"], doc["verified"]) == (0, "VERIFIED", True), text
    assert doc["outcomes"] == _expected(route)
    assert doc["findings"] == []
    assert [s for s in _names(_ROUTES[route][2])
            if not re.search(rf"^ *PASS  {re.escape(s)} ", text, re.M)] == [], text
    said = re.findall(r"^  RESULT: (?:\d+/\d+ — )?(VERIFIED(?: \(draft\))?)", text, re.M)
    assert said == ["VERIFIED (draft)" if route == "FN-DSA" else "VERIFIED"], text


# Every stage of each route; of the second API of a scheme, only what the
# first has not got.
_REQUIRED = [(r, s) for r in (*_FLAGS, "harness, ML-DSA") for s in _names(_ROUTES[r][2])]
_REQUIRED += [("ML-DSA, mldsa-native's API", "preHashVerify"),
              ("ML-DSA, its own randomness", "roundTrip"),
              ("ML-DSA, its own randomness", "sigGenVerify"),
              ("SLH-DSA, liboqs's API", "sizes"),
              ("SLH-DSA, liboqs's API, its own randomness", "roundTrip"),
              ("harness, ML-KEM, its own randomness", "roundTrip"),
              ("harness, ML-KEM, seeds for keys", "decapsSeed"),
              ("harness, ML-KEM, seeds for keys, its own randomness", "decapsSeed"),
              ("harness, ML-DSA, its own randomness", "roundTrip"),
              ("harness, ML-DSA, its own randomness", "sigGenVerify"),
              ("harness, ML-DSA, without a context", "sigGenVerify"),
              ("harness, ML-DSA, seeds for keys", "sigGenSeed"),
              ("harness, ML-DSA, seeds for keys", "roundTrip"),
              ("harness, ML-DSA, seeds for keys", "sigGenVerify"),
              ("harness, ML-DSA, seeds for keys, its own randomness", "sigGenSeed")]


@pytest.mark.parametrize("route, stage", _REQUIRED, ids=[f"{r}: {s}" for r, s in _REQUIRED])
def test_a_required_stage_that_never_ran_is_not_verified(tmp_path, quick, monkeypatch,
                                                         route, stage):
    """One stage's result is lost. Everything left passes, and still: CANNOT
    VERIFY, exit 1, a finding that names the stage."""
    _lose(monkeypatch, stage)
    code, text, doc = _audit(tmp_path, route, _library(tmp_path, route))
    assert (code, doc["status"], doc["verified"]) == (1, "CANNOT VERIFY", False), text
    # NIST's stages are not run under coverage.py's name for them.
    outcomes = {s[len("not_run:"):] if s.startswith("not_run:") else s: o
                for s, o in doc["outcomes"].items()}
    assert outcomes == dict(_expected(route), **{stage: "not_run"})
    assert (doc["finding_rules"], doc["finding_keys"]) == (["PQV000"], [f"not_run:{stage}"])
    assert re.search(rf"FAIL  {re.escape(stage)} .*not (run|checked)", text), text
    if "scope" in doc:
        # LMS's and XMSS's counts, beside it, the cases it sampled
        assert doc["scope"]["complete"] is False
        assert re.search(r"\b1 (not run \()?stage\(s\) no vector reached",
                         doc["scope"]["statement"]), doc["scope"]


@pytest.mark.parametrize("route, cases, stage", [
    (r, "kem_cases", s) for r in ("ML-KEM", "harness, ML-KEM")
    for s in ("edgeValid", "edgeEk", "edgeDk", "edgeLength")] + [
    (r, "dsa_cases", s) for r in ("ML-DSA", "harness, ML-DSA")
    for s in ("sigVerify", "sigGen", "edgeLength")])
def test_an_edge_stage_left_without_a_case_is_not_run(tmp_path, quick, monkeypatch, route,
                                                      cases, stage):
    """The same loss at its source: no edge case of one stage. That is not a
    stage the library has nothing for, even where, as for ML-KEM's edgeLength
    here, the cases there should be would not have applied."""
    from pq_verify import edge
    real = getattr(edge, cases)
    monkeypatch.setattr(edge, cases, lambda ps: (c for c in real(ps) if c[0] != stage))
    code, text, doc = _audit(tmp_path, route, _library(tmp_path, route))
    assert (code, doc["status"], doc["verified"]) == (1, "CANNOT VERIFY", False), text
    name = stage if cases == "kem_cases" else f"edge:{stage}"
    assert doc["outcomes"] == dict(_expected(route), **{name: "not_run"})
    assert doc["finding_keys"] == [f"not_run:{name}"]


def _a_key_in_another_encoding(monkeypatch):
    """The library's key pair: a public key of the vectors', with a secret key
    that is not in Falcon's reference encoding. Its signer is left out."""
    from pq_verify import fndsa, fndsa_audit
    pk = next(v[3] for v in fndsa.load_vectors() if v[0] == "FN-DSA-512" and v[2] == "sig")
    lib = fndsa_audit.VendorFNDSA
    has = lib.has
    monkeypatch.setattr(lib, "has", lambda self, role: role == "keypair" or has(self, role))
    monkeypatch.setattr(lib, "keypair", lambda self: (pk, bytes(self.sk_len)))


def _a_second_arithmetic(monkeypatch):
    """A second implementation of Falcon's arithmetic in the library, which
    exports the operations every one has and no other."""
    from pq_verify import fndsa_fpr
    find = fndsa_fpr.find

    def two(*a, **k):
        [(name, symbols)], skipped = find(*a, **k)
        return [(name, symbols), ("second_", {op: symbols[op] for op in fndsa_fpr.CORE})], skipped
    monkeypatch.setattr(fndsa_fpr, "find", two)


def _one_lms_set_fewer(monkeypatch):
    """The adapter declares a parameter set of the vectors' unsupported."""
    from pq_verify import hbs_audit
    first = next(hbs_audit.cases())
    unsupported = first["scheme"], first["typ"], first["ots"]
    supports = hbs_audit.HBSAdapter.supports
    monkeypatch.setattr(hbs_audit.HBSAdapter, "supports", lambda self, *which: (
        0 if which == unsupported else supports(self, *which)))


@pytest.mark.parametrize("route, arrange, stage, why", [
    ("FN-DSA", None, "reject", "a wrong-length public key: the API takes no key length"),
    ("FN-DSA", _a_key_in_another_encoding, "keyGen", "secret key not in the reference encoding"),
    ("FN-DSA", _a_second_arithmetic, "fpr_sqrt", "second_fpr_sqrt is not exported"),
    ("LMS/XMSS", _one_lms_set_fewer, "LMS verify [NIST]", "has no verify for 1 parameter set(s)"),
], ids=["FN-DSA reject", "FN-DSA keyGen", "FN-DSA arithmetic", "LMS verify"])
def test_cases_that_do_not_apply_do_not_hide_a_stage_that_never_ran(
        tmp_path, monkeypatch, request, route, arrange, stage, why):
    """Some of the stage's cases do not apply to the library; the others do.
    It passes on those, and the report says so. Without them it was not run:
    the cases that do not apply do not stand in for it."""
    if arrange is not _a_key_in_another_encoding:
        request.getfixturevalue("quick")        # has a stand-in for an FN-DSA signer
    if arrange:
        arrange(monkeypatch)
    so = _library(tmp_path, route)
    code, text, doc = _audit(tmp_path, route, so)
    assert (code, doc["status"]) == (0, "VERIFIED"), text
    assert doc["outcomes"][stage] == "pass" and doc["stages"][stage]["total"]
    assert [v for k, v in doc["not_applicable"].items()
            if stage.startswith(k) and why in v["reason"]], doc["not_applicable"]
    _lose(monkeypatch, stage)
    code, text, doc = _audit(tmp_path, route, so)
    assert (code, doc["status"], doc["verified"]) == (1, "CANNOT VERIFY", False), text
    assert doc["outcomes"][stage] == "not_run" and doc["finding_keys"] == [f"not_run:{stage}"]


@pytest.mark.parametrize("route, hidden", [
    ("SLH-DSA", ("slh_pk_sz", "slh_sk_sz", "slh_sig_sz")),
    ("SLH-DSA, liboqs's API", ("OQS_SIG_new",)),
], ids=["slhdsa-c's API", "liboqs's API"])
def test_an_slh_dsa_library_that_reports_no_size_still_verifies(tmp_path, route, hidden):
    """`sizes` checks what the library says its sizes are. One that says
    nothing has no such stage: not required, and not missed."""
    so = _library(tmp_path, route, flags=[
        f"-D{s}=pqvtest_hidden{i}" for i, s in enumerate(hidden)])
    code, text, doc = _audit(tmp_path, route, so)
    assert (code, doc["status"]) == (0, "VERIFIED"), text
    assert doc["outcomes"] == _expected(route, without={"sizes"})
    assert doc["findings"] == []


@pytest.mark.parametrize("only", ("slh_pk_sz", "slh_sk_sz", "slh_sig_sz"))
def test_an_slh_dsa_library_that_reports_one_size_has_that_stage(tmp_path, monkeypatch, only):
    """One size function is enough for `sizes`: it runs, and it is missed."""
    so = _library(tmp_path, "SLH-DSA", flags=[
        f"-D{s}=pqvtest_hidden{i}" for i, s in enumerate(
            {"slh_pk_sz", "slh_sk_sz", "slh_sig_sz"} - {only})])
    code, text, doc = _audit(tmp_path, "SLH-DSA", so)
    assert (code, doc["status"]) == (0, "VERIFIED"), text
    assert doc["outcomes"] == _expected("SLH-DSA")
    assert doc["stages"]["sizes"]["total"] == 1
    _lose(monkeypatch, "sizes")
    code, text, doc = _audit(tmp_path, "SLH-DSA", so)
    assert (code, doc["status"]) == (1, "CANNOT VERIFY"), text
    assert doc["outcomes"] == _expected("SLH-DSA", sizes="not_run")


def test_an_slh_dsa_library_with_the_internal_interface_alone_still_verifies(tmp_path):
    """liboqs exports slhdsa-c's internal functions for every parameter set,
    and its own API for those it was built with. For any other set the audit
    drives the first through slhdsa-c's convention: that is all there is to
    check, and OQS_SIG_new, which the library does export, reports no size
    for a set it was not built with."""
    from pq_verify.slhdsa_audit import oqs_algorithms
    route = "SLH-DSA, liboqs's API"
    so = _library(tmp_path, route, flags=[
        f"-D{prefix}keypair=pqvtest_hidden{i}"
        for i, (prefix, _name, _hash) in enumerate(oqs_algorithms("SLH-DSA-SHA2-128f"))])
    code, text, doc = _audit(tmp_path, route, so)
    assert (code, doc["status"]) == (0, "VERIFIED"), text
    assert {s for s, o in doc["outcomes"].items() if o == "pass"} == {
        "sigGenInternal", "sigVerInternal"}
    assert "sizes" not in doc["outcomes"]


@pytest.mark.parametrize("exports, stages", [
    ("reed_muller_decode", "rm-decode rm-symmetry"),
    ("reed_solomon_decode", "rs-decode"),
    ("code_decode", "code-decode"),
    ("reed_solomon_encode reed_solomon_decode", "encode rs-decode"),
    ("reed_muller_encode reed_muller_decode", "encode rm-decode rm-symmetry"),
    ("code_encode code_decode", "encode code-decode"),
])
def test_an_hqc_library_is_held_to_what_it_exports(tmp_path, monkeypatch, exports, stages):
    """A stage none of whose functions an HQC library exports does not apply.
    One function is enough for a stage: it runs, and it is missed."""
    from pq_verify import hqc_audit
    names, run, ran = hqc_audit.exported_symbols, hqc_audit.run, []
    monkeypatch.setattr(hqc_audit, "exported_symbols", lambda path: [
        s for s in names(path) if any(s.endswith(f"CLEAN_{f}") for f in exports.split())])

    def once(*args):
        ran[:] = ran or [run(*args)]
        return copy.deepcopy(ran[0])
    monkeypatch.setattr(hqc_audit, "run", once)
    so = _library(tmp_path, "HQC")
    code, text, doc = _audit(tmp_path, "HQC", so)
    assert (code, doc["status"]) == (0, "VERIFIED"), text
    stages = stages.split() + ["bounds"]
    expected = {s: "pass" if s in stages else "not_applicable" for s in _expected("HQC")}
    assert doc["outcomes"] == expected
    for stage in stages:
        with monkeypatch.context() as m:
            _lose(m, stage)
            code, text, doc = _audit(tmp_path, "HQC", so)
        assert (code, doc["status"]) == (1, "CANNOT VERIFY"), (stage, text)
        assert doc["outcomes"] == dict(expected, **{stage: "not_run"})


def test_arithmetic_an_fn_dsa_library_does_not_export_does_not_apply(tmp_path, quick,
                                                                    monkeypatch):
    """Falcon's emulated arithmetic without its square root, say: what is
    there is checked, and what nobody has is not missed."""
    from pq_verify import fndsa_fpr
    find = fndsa_fpr.find

    def core_alone(*a, **k):
        [(name, symbols)], skipped = find(*a, **k)
        return [(name, {op: symbols[op] for op in fndsa_fpr.CORE})], skipped
    monkeypatch.setattr(fndsa_fpr, "find", core_alone)
    code, text, doc = _audit(tmp_path, "FN-DSA", _library(tmp_path, "FN-DSA"))
    assert (code, doc["status"]) == (0, "VERIFIED"), text
    absent = [f"fpr_{op}" for op in fndsa_fpr.OPS if op not in fndsa_fpr.CORE]
    assert absent and doc["outcomes"] == _expected(
        "FN-DSA", **dict.fromkeys(absent, "not_applicable"))


# ----------------------------------------------------------------------
# An LMS or XMSS audit chooses what to run, within a budget
# ----------------------------------------------------------------------

_GENERATED = [s for s in _expected("LMS/XMSS") if re.search("keyGen|sigGen|LMS state", s)]


def _hbs_audit(so, **kw):
    from pq_verify.hbs_audit import pqverify_audit_hbs
    from pq_verify.report import to_json_hbs_audit
    r = pqverify_audit_hbs(so, verbose=False, **kw)
    return r, to_json_hbs_audit(r)


@pytest.mark.parametrize("asked", ({"budget": 0}, {"per_group": 0}), ids=("budget", "sample"))
def test_what_an_lms_audit_leaves_out_has_no_outcome(tmp_path, quick, asked):
    """A stage all of whose cases are over the budget, or past the sample, was
    left out by this run's choice. It neither passed nor applies to no
    library: it has no outcome, and the report counts it as not run."""
    r, doc = _hbs_audit(_library(tmp_path, "LMS/XMSS"), **asked)
    assert (doc["status"], doc["verified"]) == ("VERIFIED", True), doc["findings"]
    assert doc["outcomes"] == _expected("LMS/XMSS", without=_GENERATED)
    assert set(doc["not_run"]) == {s.split(" [")[0] for s in _GENERATED}
    assert doc["scope"]["complete"] is False and doc["scope"]["not_run"] == r["not_run_total"]


@pytest.mark.parametrize("stage", _GENERATED)
def test_an_lms_stage_that_was_sampled_must_still_have_run(tmp_path, quick, monkeypatch, stage):
    """Cases left out do not stand in for those that were asked."""
    from pq_verify import hbs_audit
    cases, states = hbs_audit.cases, hbs_audit._state_sets
    monkeypatch.setattr(hbs_audit, "cases", lambda: (c for c in cases() for _ in range(2)))
    monkeypatch.setattr(hbs_audit, "_state_sets", lambda v: [
        (*row[:3], f"{row[3]}, key {i}", *row[4:]) for row in states(v)[:1] for i in (1, 2)])
    so = _library(tmp_path, "LMS/XMSS")
    r, doc = _hbs_audit(so, per_group=1)
    assert doc["status"] == "VERIFIED" and doc["outcomes"] == _expected("LMS/XMSS")
    assert set(doc["not_run"]) == {s.split(" [")[0] for s in _GENERATED}
    _lose(monkeypatch, stage)
    r, doc = _hbs_audit(so, per_group=1)
    assert (doc["status"], doc["verified"]) == ("CANNOT VERIFY", False)
    assert doc["outcomes"] == _expected("LMS/XMSS", **{stage: "not_run"})
    assert doc["finding_keys"] == [f"not_run:{stage}"]


@pytest.mark.parametrize("stage", ("LMS verify [RFC 8554]", "LMS keyGen [NIST]",
                                   "XMSS sigGen [pqc-kat]"))
def test_an_lms_or_xmss_stage_left_without_a_case_is_not_run(tmp_path, quick, monkeypatch,
                                                             stage):
    """No vector of one stage at all, though the library would take them: it
    was not checked, and that was not this run's choice."""
    from pq_verify import hbs_audit
    cases = hbs_audit.cases
    scheme, kind, source = re.fullmatch(r"(\S+) (\S+) \[(.*)\]", stage).groups()
    kind = {"keyGen": "keygen", "sigGen": "sign"}.get(kind, kind)
    monkeypatch.setattr(hbs_audit, "cases", lambda: (c for c in cases() if (
        hbs_audit.SCHEME_NAME[c["scheme"]], c["kind"], c["source"]) != (scheme, kind, source)))
    code, text, doc = _audit(tmp_path, "LMS/XMSS", _library(tmp_path, "LMS/XMSS"))
    assert (code, doc["status"], doc["verified"]) == (1, "CANNOT VERIFY", False), text
    assert doc["outcomes"] == _expected("LMS/XMSS", **{stage: "not_run"})
    assert doc["finding_keys"] == [f"not_run:{stage}"]


def test_an_lms_library_that_accepts_no_valid_signature_names_what_it_was_not_asked(
        tmp_path, quick):
    """Malformed signatures are made from a valid one that the library
    accepted. A library that accepts none is never asked about them. Its audit
    fails in any case, but its report did not say that a stage was missing."""
    so, keep = _hbs_shim(tmp_path, verify=lambda *a: False, state=True)
    _KEEP.append(keep)
    _IN_PROCESS_SHIMS.add(so)
    code, text, doc = _audit(tmp_path, "LMS/XMSS", so)
    assert (code, doc["status"], doc["verified"]) == (1, "FINDINGS PRESENT", False), text
    lost = [s for s in _names(_ROUTES["LMS/XMSS"][2]) if s.endswith("malformed")]
    assert len(lost) == 3 and not set(lost) & set(doc["stages"])
    assert [doc["outcomes"][s] for s in lost] == ["not_run"] * 3
    unchecked = [k for k, rule in zip(doc["finding_keys"], doc["finding_rules"])
                 if rule == "PQV000"]
    assert sorted(unchecked) == sorted(f"not_run:{s}" for s in lost)
    assert "3 not run (stage(s) no vector reached)" in doc["scope"]["statement"]


def test_an_lms_adapter_that_supports_nothing_cannot_verify(tmp_path, quick, monkeypatch):
    """Nothing applies to the library, so nothing was checked. CANNOT VERIFY,
    as it was, and now a finding says why."""
    from pq_verify import hbs_audit
    monkeypatch.setattr(hbs_audit.HBSAdapter, "supports", lambda self, *which: 0)
    code, text, doc = _audit(tmp_path, "LMS/XMSS", _library(tmp_path, "LMS/XMSS"))
    assert (code, doc["status"], doc["verified"]) == (1, "CANNOT VERIFY", False), text
    assert set(doc["outcomes"].values()) == {"not_applicable"} and doc["stages"] == {}
    assert (doc["finding_rules"], doc["finding_keys"]) == (["PQV000"], ["cannot-verify"])
    assert "nothing was checked" in doc["findings"][0]


# ----------------------------------------------------------------------
# A check that could not run: not a pass, and not a finding
# ----------------------------------------------------------------------

def _no_valgrind(tmp_path, monkeypatch):
    from pq_verify import ct_audit

    def unavailable(*a, **k):
        raise ct_audit.Unavailable("valgrind is not installed")
    monkeypatch.setattr(ct_audit, "run_kem", unavailable)
    return ()


def _decaps_crashed(tmp_path, monkeypatch):
    from pq_verify import ct_audit
    r = dict(ct_audit.run_kem(), stages={"encaps": (1, 1), "decaps": (0, 1)},
             failed={"decaps": "the run under memcheck failed: injected"})
    monkeypatch.setattr(ct_audit, "run_kem", lambda *a, **k: r)
    return ()


def _a_vector_without_dk(tmp_path, monkeypatch):
    def strip_one(doc):
        _decaps_groups(doc)[0]["tests"][0].pop("dk")
    return "--vector-dir", str(_kem_vector_dir(tmp_path, strip_one))


def _ct(outcome):
    def arrange(tmp_path, monkeypatch):
        from pq_verify import dsa_audit
        stage, result = outcome
        monkeypatch.setattr(dsa_audit, "_constant_time",
                            lambda v, ps: ({stage: (0, 1)}, {result: "injected"}))
        return ()
    return arrange


def _fndsa_ct(stage, **result):
    def arrange(tmp_path, monkeypatch):
        from pq_verify import fndsa_audit
        r = dict(_canned_ct(stage), **result)
        monkeypatch.setattr(fndsa_audit, "_constant_time", lambda v: (dict(r["stages"]), r))
        return ()
    return arrange


def _fpu_disagrees(tmp_path, monkeypatch):
    """pq-verify's arithmetic reference against this machine's."""
    from pq_verify import fndsa_fpr
    real = fndsa_fpr.hardware
    monkeypatch.setattr(fndsa_fpr, "hardware",
                        lambda op, a, b=None: real(op, a, b) ^ (op == "div"))
    return ()


def _a_harness_vector_without_dk(tmp_path, monkeypatch):
    from pq_verify import core
    load = core._load_vector_json

    def strip_one(path, label):
        doc = load(path, label)
        if "encapDecap" in label:
            doc = copy.deepcopy(doc)        # the suite shares what was loaded
            next(g for g in doc["testGroups"] if g["parameterSet"] == "ML-KEM-512"
                 and g["function"] == "decapsulation")["tests"][0].pop("dk")
        return doc
    monkeypatch.setattr(core, "_load_vector_json", strip_one)
    return ()


def _a_harness_not_stopped(tmp_path, monkeypatch):
    from pq_verify import harness_audit

    def close(self):
        raise OSError(5, "Input/output error")
    monkeypatch.setattr(harness_audit.Harness, "close", close)
    return ()


def _no_pure_sigver(tmp_path, monkeypatch):
    files = {f"SLH-DSA-{m}-FIPS205": ("prompt.json", "expectedResults.json")
             for m in ("keyGen", "sigGen", "sigVer")}
    return "--vector-dir", _vector_dir(tmp_path, files, drop=lambda suite, g: (
        g.get("parameterSet") != "SLH-DSA-SHA2-128f"
        or "sigVer" in suite and g.get("preHash") == "pure"))


_CT_KEM, _CT_DSA = ("ct:encaps", "ct:decaps"), ("ct:keyGen", "ct:sign")
_FPR = tuple(s for s in _names(_ROUTES["FN-DSA"][2]) if s.startswith("fpr_"))
# what could not run: (route, how to arrange it, the stages it replaces, the
# stage it leaves with its outcome, the finding's rule and key, what the audit
# prints)
_COULD_NOT = {
    "ML-KEM: no Valgrind": (
        "ML-KEM", _no_valgrind, _CT_KEM, ("ct:unavailable", "cannot_check"),
        ("PQV015", "ct:unavailable:unavailable"),
        r"constant time: could not run \(valgrind is not installed\)"),
    "ML-KEM: decaps failed under memcheck": (
        "ML-KEM", _decaps_crashed, (), ("ct:decaps", "cannot_check"),
        ("PQV000", "ct:decaps:failed"),
        r"ct:decaps .* cannot verify: .*injected"),
    "ML-KEM: a vector without its dk": (
        "ML-KEM", _a_vector_without_dk, (), ("decapsSkipped", "cannot_check"),
        ("PQV000", "stage:decapsSkipped"),
        r"1 decapsulation vector\(s\) lack dk, c or k and were not run"),
    "ML-DSA: a library not hooked": (
        "ML-DSA", _ct(("cannot-verify", "cannot_verify")), _CT_DSA,
        ("ct:cannot-verify", "cannot_check"), ("PQV015", "ct:cannot-verify:cannot_verify"),
        r"CANNOT VERIFY  constant time: injected"),
    "ML-DSA: no Valgrind": (
        "ML-DSA", _ct(("unavailable", "unavailable")), _CT_DSA,
        ("ct:unavailable", "cannot_check"), ("PQV015", "ct:unavailable:unavailable"),
        r"constant time: could not run \(injected\)"),
    "SLH-DSA: no vector for a stage": (
        "SLH-DSA", _no_pure_sigver, ("sigVerPure",), ("not_run:sigVerPure", "not_run"),
        ("PQV000", "not_run:sigVerPure"),
        r"FAIL  sigVerPure +no NIST vector ran: not checked"),
    "FN-DSA: no Valgrind": (
        "FN-DSA", _fndsa_ct("unavailable", unavailable="injected"), ("ct:sign",),
        ("ct:unavailable", "cannot_check"), ("PQV015", "ct:unavailable:unavailable"),
        r"FAIL  ct:sign .* could not run \(injected\)"),
    "FN-DSA: a branch it cannot judge": (
        "FN-DSA", _fndsa_ct("cannot-verify", unjudged=[{
            "kind": "branch on a secret", "function": "sampler", "where": None, "count": 9,
            "why": "injected"}]),
        ("ct:sign",), ("ct:cannot-verify", "cannot_check"), ("PQV000", "ct:cannot-verify"),
        r"CANNOT VERIFY  ct:sign: .* cannot be matched"),
    "FN-DSA: no reference for its arithmetic": (
        "FN-DSA", _fpu_disagrees, _FPR, ("fpr:cannot-verify", "cannot_check"),
        ("PQV000", "fpr:cannot-verify"),
        r"CANNOT VERIFY  fpr_\*: not checked: .* disagree on fpr_div"),
    "harness: a vector without its dk": (
        "harness, ML-KEM", _a_harness_vector_without_dk, (), ("decapsSkipped", "cannot_check"),
        ("PQV000", "stage:decapsSkipped"),
        r"decapsSkipped .* a vector without its dk, c or k"),
    "harness: it could not be stopped": (
        "harness, ML-KEM", _a_harness_not_stopped, (), ("run", "cannot_check"),
        ("PQV000", "cannot-verify"),
        r"CANNOT VERIFY: the harness could not be stopped cleanly"),
}


@pytest.mark.parametrize("case", _COULD_NOT)
def test_a_check_that_could_not_run_cannot_verify(tmp_path, quick, monkeypatch, case):
    """Everything else passing: CANNOT VERIFY, exit 1, saying which check, and
    no finding against the library. The scope is not complete without it: it
    said that every case had run."""
    route, arrange, replaces, (stage, outcome), finding, said = _COULD_NOT[case]
    more = arrange(tmp_path, monkeypatch)
    code, text, doc = _audit(tmp_path, route, _library(tmp_path, route), *more)
    assert (code, doc["status"], doc["verified"]) == (1, "CANNOT VERIFY", False), text
    assert doc["outcomes"] == _expected(route, without=replaces, **{stage: outcome})
    assert list(zip(doc["finding_rules"], doc["finding_keys"])) == [finding]
    assert re.search(said, text), text
    if "scope" in doc:
        # every check was made where it is the run as a whole that is in doubt
        assert doc["scope"]["not_run"] == (0 if stage == "run" else 1), doc["scope"]
        assert stage == "run" or doc["scope"]["complete"] is False


def test_a_scope_tells_a_stage_that_never_ran_from_a_check_not_made():
    from pq_verify.report import to_json_dsa
    scope = to_json_dsa(as_audited(
        {"keyGen": (25, 25), "ct:unavailable": (0, 1)}, cannot={"ct:unavailable"},
        required=("sigVerPure", "sigGenPure")), param_set="ML-DSA-65")["scope"]
    assert (scope["complete"], scope["not_run"]) == (False, 3)
    assert scope["statement"] == (
        "partial: 26 checked; 3 not run (2 stage(s) no vector reached, "
        "1 check(s) that could not be made)")


@pytest.mark.parametrize("case", _COULD_NOT)
def test_a_finding_stands_beside_a_check_that_could_not_run(tmp_path, quick, monkeypatch, case):
    """The library is faulty and a check beside the fault could not run:
    FINDINGS PRESENT, with both listed."""
    route, arrange, _replaces, (stage, outcome), finding, _said = _COULD_NOT[case]
    more = arrange(tmp_path, monkeypatch)
    code, text, doc = _audit(tmp_path, route, _library(tmp_path, route, faulty=True), *more)
    assert (code, doc["status"], doc["verified"]) == (1, "FINDINGS PRESENT", False), text
    assert doc["outcomes"][stage] == outcome
    failed = {s for s, o in doc["outcomes"].items() if o == "fail"}
    listed = list(zip(doc["finding_rules"], doc["finding_keys"]))
    assert failed and finding in listed, listed
    assert len([r for r, _ in listed if r in ("PQV008", "PQV016")]) >= len(failed), listed


def test_an_ml_dsa_randomness_finding_is_a_finding_whatever_the_stages_say(tmp_path, quick,
                                                                          monkeypatch):
    """What a call draws from the generator is checked outside the stages. A
    finding there makes the audit FINDINGS PRESENT with every stage a pass.
    Today such a call fails its stage too, so the finding is planted."""
    from pq_verify import dsa_audit
    drained = dsa_audit.VendorDSA._drained

    def noted(self, what, want):
        if not self.rng_findings:
            self.rng_keys.append(what)
            self.rng_findings.append(f"{what}: injected")
        return drained(self, what, want)
    monkeypatch.setattr(dsa_audit.VendorDSA, "_drained", noted)
    code, text, doc = _audit(tmp_path, "ML-DSA", _library(tmp_path, "ML-DSA"))
    assert (code, doc["status"], doc["verified"]) == (1, "FINDINGS PRESENT", False), text
    assert doc["outcomes"] == _expected("ML-DSA")
    assert len(doc["findings"]) == 1 and "injected" in doc["findings"][0]


@pytest.mark.parametrize("scheme", [r for r in _FLAGS if not r.startswith(
    ("harness", "contained"))])
def test_an_audit_that_stopped_cannot_verify(tmp_path, monkeypatch, scheme):
    """An audit that raised, crashed or ran out of time in its child process
    counts for nothing: CANNOT VERIFY, exit 1, the reason kept."""
    from pq_verify import cli
    monkeypatch.setattr(cli, "_isolated", lambda *a, **k: (
        None, None, "the audit raised ValueError: injected"))
    lib = tmp_path / "lib.so"
    lib.write_bytes(b"\x7fELF")
    code, text, doc = _audit(tmp_path, scheme, str(lib))
    assert (code, doc["status"], doc["verified"]) == (1, "CANNOT VERIFY", False), text
    assert doc["findings"] == ["cannot verify: the audit raised ValueError: injected"]
    assert (doc["outcomes"], doc["stages"]) == ({}, {})


@pytest.mark.parametrize("route", ("harness, ML-KEM", "harness, ML-DSA"))
@pytest.mark.parametrize("calls", (0, 1, 60))
def test_a_harness_that_stopped_cannot_verify(tmp_path, quick, monkeypatch, route, calls):
    """A harness that exits leaves the rest unasked: what passed before
    counts for nothing, and the reason is kept and printed."""
    from pq_verify import harness_audit
    call = harness_audit.Harness.call

    def until_it_stops(self, *a, **k):
        if self.calls >= calls:
            raise harness_audit.HarnessDied("the harness exited (status 3)")
        return call(self, *a, **k)
    monkeypatch.setattr(harness_audit.Harness, "call", until_it_stops)
    code, text, doc = _audit(tmp_path, route, _library(tmp_path, route))
    assert (code, doc["status"], doc["verified"]) == (1, "CANNOT VERIFY", False), text
    assert doc["findings"] == ["cannot verify: the harness exited (status 3)"]
    assert (doc["finding_rules"], doc["finding_keys"]) == (["PQV000"], ["cannot-verify"])
    assert (doc["outcomes"], doc["stages"]) == ({"run": "cannot_check"}, {})
    assert "CANNOT VERIFY: the harness exited (status 3)" in text
    assert doc["scope"]["complete"] is False


@pytest.mark.parametrize("act, status, outcomes", [
    ("CRASH", "CANNOT VERIFY", {"run": "cannot_check"}),
    ("SIGNAL", "FINDINGS PRESENT", {"run": "cannot_check", "containment": "fail"}),
], ids=["the library crashed", "the filter stopped it"])
def test_a_contained_worker_that_stopped_is_not_verified(tmp_path, quick, act, status, outcomes):
    """So for the contained worker. What its filter stopped it for is a
    finding. It is also all that was checked, and the scope says the rest was
    not: it said every case ran."""
    code, text, doc = _audit(tmp_path, "contained", _contained_lib(tmp_path, act))
    assert (code, doc["status"], doc["verified"]) == (1, status, False), text
    assert doc["outcomes"] == outcomes
    failed = [s for s, o in outcomes.items() if o == "fail"]
    assert doc["finding_keys"] == [f"stage:{s}" for s in failed] + ["cannot-verify"]
    assert doc["finding_rules"] == ["PQV011"] * len(failed) + ["PQV000"]
    assert re.search("CANNOT VERIFY: the worker was ", text), text
    assert doc["scope"]["complete"] is False
    assert doc["scope"]["statement"] == (
        "partial: 1 checked; the run stopped before the rest" if failed else "nothing checked")


@pytest.mark.parametrize("what", ["correct", "faulty", "stopped by the filter"])
def test_a_contained_library_that_is_not_what_was_hashed_is_not_judged(tmp_path, quick,
                                                                       monkeypatch, what):
    """What ran is no longer what was hashed. Its answers, right or wrong, are
    not about the library the report names, so no stage counts, as in an
    in-process audit whose file changes. What it did to its worker stands."""
    from pq_verify import contained
    monkeypatch.setattr(contained.Pinned, "rehash", lambda self: "0" * 64)
    stopped = what == "stopped by the filter"
    so = (_contained_lib(tmp_path, "SIGNAL") if stopped else
          _library(tmp_path, "contained", faulty=what == "faulty"))
    code, text, doc = _audit(tmp_path, "contained", so)
    assert (code, doc["status"], doc["verified"]) == (
        1, "FINDINGS PRESENT" if stopped else "CANNOT VERIFY", False), text
    assert doc["outcomes"] == dict({"run": "cannot_check"},
                                   **({"containment": "fail"} if stopped else {}))
    assert doc["finding_keys"] == (["stage:containment"] if stopped else []) + ["cannot-verify"]
    assert doc["finding_rules"] == (["PQV011"] if stopped else []) + ["PQV000"]
    assert doc["findings"][-1].endswith("the sealed copy of the library is no longer what was hashed")
    assert ("the harness exited" in doc["findings"][-1]) is stopped    # both reasons are said
    assert list(doc["stages"]) == (["containment"] if stopped else [])
    assert doc["scope"]["complete"] is False
    assert re.search("CANNOT VERIFY: .*the sealed copy of the library is no longer", text), text


# ----------------------------------------------------------------------
# The report's own check
# ----------------------------------------------------------------------

def _builder(route):
    """The route's report, from its audit's result: a function of it alone."""
    from pq_verify import report
    flag, param_set = _ROUTES[route][:2]
    build = {"--audit-kem": report.to_json_kem, "--audit-dsa": report.to_json_dsa,
             "--audit-slhdsa": report.to_json_slhdsa_audit,
             "--audit-fndsa": report.to_json_fndsa_audit,
             "--audit-hqc": report.to_json_hqc_audit, "--audit-hbs": report.to_json_hbs_audit,
             "--audit-harness": report.to_json_harness_audit,
             "--audit-contained": report.to_json_contained_audit}[flag]
    # LMS and XMSS have no one set, and a harness's result names its own
    takes_it = flag not in ("--audit-hbs", "--audit-harness", "--audit-contained")
    return functools.partial(build, param_set=param_set) if takes_it else build


# what is wrong with the audit's result: (how, what the report says of it)
_DISAGREES = {
    "no outcomes": (lambda r: r.pop("outcomes"), "the audit's result carries no stage outcomes"),
    "not an outcome": (lambda r: r["outcomes"].update(keyGen="passed"),
                       "not an outcome, for stage(s) keyGen"),
    "counts disagree": (lambda r: r["detail"].update(keyGen=(24, 25)),
                        "stage keyGen is a pass at 24/25"),
    "a failing stage said not to apply": (
        lambda r: (r["detail"].update(keyGen=(24, 25)), r.update(passed=34),
                   r["outcomes"].update(keyGen="not_applicable")),
        "stage keyGen is not_applicable at 24/25"),
    "a stage without an outcome": (lambda r: r["outcomes"].pop("keyGen"),
                                   "stage keyGen has no outcome"),
    "an outcome without its stage": (lambda r: r["outcomes"].update(other="pass"),
                                     "stage other is pass and not among the stages reported"),
    "the totals disagree": (lambda r: r.update(passed=36, total=36),
                            "the summary counts 36/36, the stages 35/35"),
    "its own status disagrees": (lambda r: r.update(status="FINDINGS PRESENT"),
                                 "the audit's own status is FINDINGS PRESENT, its stages' "
                                 "outcomes give VERIFIED"),
    "its own verified disagrees": (lambda r: r.update(verified=False),
                                   "the audit's own verified is False, its stages' outcomes "
                                   "give True"),
}


@pytest.mark.parametrize("scheme", _FLAGS)
@pytest.mark.parametrize("case", _DISAGREES)
def test_a_report_that_disagrees_with_its_audit_cannot_verify(scheme, case):
    """The report does not repeat the status its audit gave: it takes the
    outcomes, and holds them to the counts, the findings and that status. Any
    disagreement is a pq-verify defect: never VERIFIED, and the report says
    where it is."""
    break_it, why = _DISAGREES[case]
    result = as_audited({"keyGen": (25, 25), "sigGen": (10, 10)})
    build = _builder(scheme)
    control = build(result)
    assert (control["status"], control["findings"]) == ("VERIFIED", [])
    result = as_audited({"keyGen": (25, 25), "sigGen": (10, 10)})
    break_it(result)
    doc = build(result)
    assert (doc["status"], doc["verified"]) == ("CANNOT VERIFY", False)
    assert [f for f in doc["findings"] if why in f], doc["findings"]
    assert "PQV000" in doc["finding_rules"]
    assert (doc["summary"]["findings"] == len(doc["findings"]) == len(doc["finding_rules"])
            == len(doc["finding_keys"]))


def test_an_ml_dsa_report_with_a_randomness_finding_is_not_verified():
    """Such a finding is outside the stages, so the outcomes all pass; an
    audit's result that said VERIFIED beside one was reported as it said."""
    result = as_audited({"keyGen": (25, 25)}, rng=["keypair: drew 40 random byte(s)"])
    doc = _builder("ML-DSA")(result)
    assert (doc["status"], doc["verified"]) == ("CANNOT VERIFY", False)
    assert [f for f in doc["findings"] if "the audit's own status is VERIFIED" in f]
    honest = as_audited({"keyGen": (25, 25)}, findings=True, rng=result["rng"])
    doc = _builder("ML-DSA")(honest)
    assert (doc["status"], len(doc["findings"])) == ("FINDINGS PRESENT", 1)


# ----------------------------------------------------------------------
# What must not change
# ----------------------------------------------------------------------

def test_the_edge_check_reports_what_it_did(monkeypatch):
    """--edge runs the same cases on the reference implementations. Which
    stages do not apply is for the audits' verdict: its report, which holds
    each set's result whole, has the fields it had."""
    from pq_verify import edge
    pytest.importorskip("kyber_py")
    pytest.importorskip("dilithium_py")
    for name in ("kem_cases", "dsa_cases"):
        monkeypatch.setattr(edge, name, _a_few(getattr(edge, name), 1))
    r = edge.pqverify_edge(["ML-KEM-512", "ML-DSA-44"], verbose=False)
    assert r["verified"] is True and set(r["sets"]) == {"ML-KEM-512", "ML-DSA-44"}
    for ps, got in r["sets"].items():
        assert sorted(got) == ["failures", "not_applicable", "reference", "stages"], ps
