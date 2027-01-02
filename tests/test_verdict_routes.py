"""--audit-kem, --audit-dsa and --audit-slhdsa: the verdict comes from the
outcome of each stage (pq_verify.verdict), whatever goes wrong on the way.

Through 2.24.0 these audits compared how many checks ran with how many
passed. NIST's own stages were guarded (pq_verify.coverage). An edge-case
stage, the accumulated vectors or a constant-time operation that never ran
was in neither count, so the audit was VERIFIED, exit 0, without it. Nothing
in the code loses a stage; the tests below take each one away in turn. The
reports, for their part, repeated the status their audit gave.

Each audit runs through the CLI on the repository's own test libraries. To
keep them quick, constant time is a stand-in for Valgrind's result, ML-DSA's
accumulated vectors are a stand-in, and so are most of its edge cases: what
is under test is what becomes of a stage's result. test_pqverify.py runs the
real ones.

tests/test_pqverify.py lists these tests by name (_ROUTE_TESTS), and Classic
McEliece's, which are there.
"""
import functools
import json
import re

import pytest

from tests.audit_results import as_audited
from tests.test_pqverify import (_IN_PROCESS_SHIMS, _cli, _decaps_groups, _dsa_shim,
                                 _isolated_degraded, _kem_vector_dir, _mlkem_ref_so,
                                 _slhdsa_oracle, _vector_dir)

# Each route: the audit's flag, its parameter set, the stages that pass on a
# correct library, and those that library has nothing for.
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
        "sigVerPure roundTrip edge:sigVerify edge:edgeLength ct:keyGen ct:sign",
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
}
_FLAGS = {"ML-KEM": "--audit-kem", "ML-DSA": "--audit-dsa", "SLH-DSA": "--audit-slhdsa"}
_KEEP = []                                  # the ML-DSA shims' callbacks


def _expected(route, without=(), **more):
    """The outcomes of a correct library's audit, less the stages `without`,
    with `more`."""
    _, _, passed, absent = _ROUTES[route]
    out = dict.fromkeys(passed.split(), "pass")
    out.update(dict.fromkeys(absent.split(), "not_applicable"))
    return dict({s: o for s, o in out.items() if s not in without}, **more)


@functools.lru_cache(maxsize=None)
def _dilithium(name):
    """dilithium-py's function, each answer computed once a session."""
    from dilithium_py.ml_dsa import ML_DSA_65
    return functools.lru_cache(maxsize=None)(getattr(ML_DSA_65, name))


def _library(tmp_path, route, faulty=False, **shim):
    """The route's test library, correct or with a fault its audit finds."""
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


@pytest.fixture
def quick(monkeypatch):
    """The stand-ins the module names, for what is slow."""
    from pq_verify import accumulated, ct_audit, dsa_audit, edge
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


def _audit(tmp_path, route, so, *more):
    """The route's audit of `so` through the CLI: (exit status, what it
    printed, its JSON report)."""
    flag, param_set = _ROUTES[route][:2]
    argv = [flag, so, param_set, *more]
    if flag != "--audit-slhdsa":            # it has neither
        argv += ["--accumulated", "100", "--constant-time"]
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
    run, as if its code had not."""
    from pq_verify import coverage
    require = coverage.require

    def without_it(tally, expected, not_applicable=()):
        passed, total = tally.pop(stage)
        assert passed == total > 0          # it did run: only its result is lost
        return require(tally, expected, not_applicable)
    monkeypatch.setattr(coverage, "require", without_it)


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
    assert [s for s in _ROUTES[route][2].split()
            if not re.search(rf"^ *PASS  {re.escape(s)} ", text, re.M)] == [], text


# Every stage of each route; of the second API of a scheme, only what the
# first has not got.
_REQUIRED = [(r, s) for r in ("ML-KEM", "ML-DSA", "SLH-DSA") for s in _ROUTES[r][2].split()]
_REQUIRED += [("ML-DSA, mldsa-native's API", "preHashVerify"),
              ("ML-DSA, its own randomness", "roundTrip"), ("SLH-DSA, liboqs's API", "sizes"),
              ("SLH-DSA, liboqs's API, its own randomness", "roundTrip")]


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
    assert re.search(rf"FAIL  {stage}\b.*not (run|checked)", text), text
    if "scope" in doc:
        assert doc["scope"]["complete"] is False and "1 not run" in doc["scope"]["statement"]


@pytest.mark.parametrize("route, cases, stage", [
    ("ML-KEM", "kem_cases", s) for s in ("edgeValid", "edgeEk", "edgeDk", "edgeLength")] + [
    ("ML-DSA", "dsa_cases", s) for s in ("sigVerify", "sigGen", "edgeLength")])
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
    name = stage if route == "ML-KEM" else f"edge:{stage}"
    assert doc["outcomes"] == dict(_expected(route), **{name: "not_run"})
    assert doc["finding_keys"] == [f"not_run:{name}"]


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


def _no_pure_sigver(tmp_path, monkeypatch):
    files = {f"SLH-DSA-{m}-FIPS205": ("prompt.json", "expectedResults.json")
             for m in ("keyGen", "sigGen", "sigVer")}
    return "--vector-dir", _vector_dir(tmp_path, files, drop=lambda suite, g: (
        g.get("parameterSet") != "SLH-DSA-SHA2-128f"
        or "sigVer" in suite and g.get("preHash") == "pure"))


_CT_KEM, _CT_DSA = ("ct:encaps", "ct:decaps"), ("ct:keyGen", "ct:sign")
# what could not run: (route, how to arrange it, the stages it replaces, the
# stage it leaves with its outcome, the finding's rule and key)
_COULD_NOT = {
    "ML-KEM: no Valgrind": (
        "ML-KEM", _no_valgrind, _CT_KEM, ("ct:unavailable", "cannot_check"),
        ("PQV015", "ct:unavailable:unavailable")),
    "ML-KEM: decaps failed under memcheck": (
        "ML-KEM", _decaps_crashed, (), ("ct:decaps", "cannot_check"),
        ("PQV000", "ct:decaps:failed")),
    "ML-KEM: a vector without its dk": (
        "ML-KEM", _a_vector_without_dk, (), ("decapsSkipped", "cannot_check"),
        ("PQV000", "stage:decapsSkipped")),
    "ML-DSA: a library not hooked": (
        "ML-DSA", _ct(("cannot-verify", "cannot_verify")), _CT_DSA,
        ("ct:cannot-verify", "cannot_check"), ("PQV015", "ct:cannot-verify:cannot_verify")),
    "ML-DSA: no Valgrind": (
        "ML-DSA", _ct(("unavailable", "unavailable")), _CT_DSA,
        ("ct:unavailable", "cannot_check"), ("PQV015", "ct:unavailable:unavailable")),
    "SLH-DSA: no vector for a stage": (
        "SLH-DSA", _no_pure_sigver, ("sigVerPure",), ("not_run:sigVerPure", "not_run"),
        ("PQV000", "not_run:sigVerPure")),
}


@pytest.mark.parametrize("case", _COULD_NOT)
def test_a_check_that_could_not_run_cannot_verify(tmp_path, quick, monkeypatch, case):
    """Everything else passing: CANNOT VERIFY, exit 1, saying which check, and
    no finding against the library."""
    route, arrange, replaces, (stage, outcome), finding = _COULD_NOT[case]
    more = arrange(tmp_path, monkeypatch)
    code, text, doc = _audit(tmp_path, route, _library(tmp_path, route), *more)
    assert (code, doc["status"], doc["verified"]) == (1, "CANNOT VERIFY", False), text
    assert doc["outcomes"] == _expected(route, without=replaces, **{stage: outcome})
    assert list(zip(doc["finding_rules"], doc["finding_keys"])) == [finding]


@pytest.mark.parametrize("case", _COULD_NOT)
def test_a_finding_stands_beside_a_check_that_could_not_run(tmp_path, quick, monkeypatch, case):
    """The library is faulty and a check beside the fault could not run:
    FINDINGS PRESENT, with both listed."""
    route, arrange, _replaces, (stage, outcome), finding = _COULD_NOT[case]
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


@pytest.mark.parametrize("scheme", _FLAGS)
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


# ----------------------------------------------------------------------
# The report's own check
# ----------------------------------------------------------------------

def _builder(scheme):
    from pq_verify import report
    return {"ML-KEM": report.to_json_kem, "ML-DSA": report.to_json_dsa,
            "SLH-DSA": report.to_json_slhdsa_audit}[scheme]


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
    control = build(result, param_set=_ROUTES[scheme][1])
    assert (control["status"], control["findings"]) == ("VERIFIED", [])
    result = as_audited({"keyGen": (25, 25), "sigGen": (10, 10)})
    break_it(result)
    doc = build(result, param_set=_ROUTES[scheme][1])
    assert (doc["status"], doc["verified"]) == ("CANNOT VERIFY", False)
    assert [f for f in doc["findings"] if why in f], doc["findings"]
    assert "PQV000" in doc["finding_rules"]
    assert (doc["summary"]["findings"] == len(doc["findings"]) == len(doc["finding_rules"])
            == len(doc["finding_keys"]))


def test_an_ml_dsa_report_with_a_randomness_finding_is_not_verified():
    """Such a finding is outside the stages, so the outcomes all pass; an
    audit's result that said VERIFIED beside one was reported as it said."""
    result = as_audited({"keyGen": (25, 25)}, rng=["keypair: drew 40 random byte(s)"])
    doc = _builder("ML-DSA")(result, param_set="ML-DSA-65")
    assert (doc["status"], doc["verified"]) == ("CANNOT VERIFY", False)
    assert [f for f in doc["findings"] if "the audit's own status is VERIFIED" in f]
    honest = as_audited({"keyGen": (25, 25)}, findings=True, rng=result["rng"])
    doc = _builder("ML-DSA")(honest, param_set="ML-DSA-65")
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
