"""The gates between a verdict and what a CI job sees, each held by a test.

A mutation measurement of the scoring layer (1192 single-point changes to
pq_verify/verdict.py, coverage.py, the verdict code of the ML-KEM, ML-DSA,
SLH-DSA and Classic McEliece audits, their report builders and the CLI's exit
gate, each run against every test that executes the changed line) found the
checks below held by no test: any one of them could be lost and the suite
stay green.

- The CLI's exit status for the tasks no test ran through the CLI on a
  failure (--audit-slhdsa, --audit-hqc, --audit-hbs, --lms-xmss, --fndsa,
  --mceliece, --hqc, --proofs): a run that does not verify exits 1, one that
  does exits 0.
- --require-full-coverage: a run that verified with a partial scope exits 1,
  for each of the eight audits whose exit gate has that branch (ML-DSA,
  SLH-DSA, FN-DSA, Classic McEliece, HQC, LMS/XMSS, harness, contained);
  without the flag it exits 0.
- ML-DSA: a pre-hash round trip with no NIST key pair to sign with was not
  run; it is not "not applicable".
- The second line: finalize() refusing a report that disagrees with its
  outcomes in three more ways, and the McEliece audit requiring its padding
  stage and the constant-time stages it asked for.

Kept apart from test_pqverify.py for that file's size alone; the shims and
runners are imported from there.
"""
import contextlib
import functools
import importlib
import io
import json
import sys

import pytest

from tests.test_pqverify import (_DSA_FILES, _IN_PROCESS_SHIMS, _StandInHarness, _audit_shim,
                                 _cli, _contained_lib, _dsa_shim, _fndsa_shim, _hbs_shim,
                                 _hqc_shim, _isolated_degraded, _mceliece_shim, _not_run,
                                 _slhdsa_oracle, _vector_dir)

_PARTIAL = "scope is partial and --require-full-coverage was set"


def _run(tmp_path, *argv):
    """argv through the CLI in this process: (exit status, output, JSON report).
    The shims' entry points are Python callbacks, which a child process would
    not have."""
    for a in argv:
        if a.endswith(".so"):
            _IN_PROCESS_SHIMS.add(a)
    out = tmp_path / f"report{len(list(tmp_path.glob('report*.json')))}.json"
    with _isolated_degraded():
        code, text = _cli(*argv, "--json", str(out))
    return code, text, json.loads(out.read_text())


def _verified_partial(tmp_path, *argv):
    """A run that verifies with a partial scope fails under
    --require-full-coverage, saying why, and passes without it."""
    code, text, doc = _run(tmp_path, *argv)
    assert (code, doc["status"], doc["scope"]["complete"]) == (0, "VERIFIED", False), text
    assert "not applicable" in doc["scope"]["statement"], doc["scope"]
    code, text, doc = _run(tmp_path, *argv, "--require-full-coverage")
    assert (code, doc["status"]) == (1, "VERIFIED"), text
    assert _PARTIAL in text, text


def _verified_full(tmp_path, *argv):
    """The control: a run that verifies with a full scope passes under
    --require-full-coverage."""
    code, text, doc = _run(tmp_path, *argv, "--require-full-coverage")
    assert (code, doc["status"], doc["scope"]["complete"]) == (0, "VERIFIED", True), text
    assert _PARTIAL not in text, text


def _as_full_scope(monkeypatch, module, func):
    """The audit's own result with nothing left not applicable or not run: a
    full scope, where no shim of that audit has one."""
    mod = importlib.import_module(module)
    real = getattr(mod, func)

    def full(*a, **kw):
        r = real(*a, **kw)
        r.update(not_applicable={}, not_applicable_total=0, not_run={}, not_run_total=0)
        return r
    monkeypatch.setattr(mod, func, full)


@pytest.fixture
def quick_hbs(monkeypatch):
    """--audit-hbs within the budget the HBS tests use (LMS h = 5, in Python)."""
    from pq_verify import hbs_audit
    monkeypatch.setattr(hbs_audit, "pqverify_audit_hbs",
                        functools.partial(hbs_audit.pqverify_audit_hbs,
                                          budget=100_000, per_group=1))


@pytest.fixture
def quick_dsa(monkeypatch):
    """--audit-dsa without Wycheproof's edge cases, as the shim tests run it."""
    from pq_verify import dsa_audit
    monkeypatch.setattr(dsa_audit, "pqverify_audit_dsa",
                        functools.partial(dsa_audit.pqverify_audit_dsa, edge=False))


def _hide(monkeypatch, vendor, role):
    """A build that does not export `role`."""
    has = vendor.has
    monkeypatch.setattr(vendor, "has", lambda self, r: r != role and has(self, r))


# ----------------------------------------------------------------------
# The exit status, through the CLI, for the tasks no test failed there
# ----------------------------------------------------------------------

def test_slhdsa_audit_exit_status_follows_the_verdict(tmp_path):
    good = _slhdsa_oracle(tmp_path)
    bad = _slhdsa_oracle(tmp_path, flags=("-DPQVTEST_OVERFLOW_SK",))
    code, text, doc = _run(tmp_path, "--audit-slhdsa", good, "SLH-DSA-SHA2-128f")
    assert (code, doc["status"]) == (0, "VERIFIED"), text
    code, text, doc = _run(tmp_path, "--audit-slhdsa", bad, "SLH-DSA-SHA2-128f")
    assert (code, doc["status"]) == (1, "FINDINGS PRESENT"), text
    assert "FAILING: SLH-DSA audit FINDINGS PRESENT" in text


def test_hqc_audit_exit_status_follows_the_verdict(tmp_path):
    code, text, doc = _run(tmp_path, "--audit-hqc", _hqc_shim(tmp_path), "HQC-1")
    assert (code, doc["status"]) == (0, "VERIFIED"), text
    bad = _hqc_shim(tmp_path, fault="sign-flip")
    code, text, doc = _run(tmp_path, "--audit-hqc", bad, "HQC-1")
    assert (code, doc["status"]) == (1, "FINDINGS PRESENT"), text
    assert "FAILING: HQC decoder audit FINDINGS PRESENT" in text


def test_hbs_audit_exit_status_follows_the_verdict(tmp_path, quick_hbs):
    good, keep = _hbs_shim(tmp_path, lms_only=True)
    bad, keep2 = _hbs_shim(tmp_path, lms_only=True, verify=lambda s, pk, m, sig: True)
    code, text, doc = _run(tmp_path, "--audit-hbs", good)
    assert (code, doc["status"]) == (0, "VERIFIED"), text
    code, text, doc = _run(tmp_path, "--audit-hbs", bad)
    assert (code, doc["status"]) == (1, "FINDINGS PRESENT"), text
    assert "FAILING: LMS/XMSS audit FINDINGS PRESENT" in text


_SELF = [("--lms-xmss", "pq_verify.hbs_suite", "pqverify_hbs", "LMS/XMSS"),
         ("--fndsa", "pq_verify.fndsa", "pqverify_fndsa", "FN-DSA (draft)"),
         ("--mceliece", "pq_verify.mceliece", "pqverify_mceliece", "Classic McEliece"),
         ("--hqc", "pq_verify.hqc", "pqverify_hqc", "HQC code layer"),
         ("--proofs", "pq_verify.proofs", "pqverify_proofs", "proofs")]


@pytest.mark.parametrize("flag, module, func, label", _SELF, ids=[s[0] for s in _SELF])
def test_self_reference_exit_status_follows_the_verdict(monkeypatch, flag, module, func, label):
    """pq-verify's own references (CI runs them, expecting a pass): the result
    stands in for the suite, so only the gate is under test."""
    mod = importlib.import_module(module)
    for verified, want in ((False, 1), (True, 0)):
        p = 2 if verified else 1
        result = {"passed": p, "total": 2, "verified": verified,
                  "status": "VERIFIED" if verified else "FINDINGS PRESENT",
                  "detail": {"group": (p, 2)}, "failures": [], "files": {}}
        monkeypatch.setattr(mod, func, lambda *a, _r=result, **kw: dict(_r))
        with _isolated_degraded():
            code, text = _cli(flag)
        assert code == want, (verified, text)
        assert (f"FAILING: {label} FINDINGS PRESENT" in text) is (not verified), text


# ----------------------------------------------------------------------
# --require-full-coverage: a verified run with a partial scope exits 1,
# one with a full scope 0
# ----------------------------------------------------------------------

def test_full_coverage_fails_a_partial_slhdsa_audit(tmp_path):
    so = _slhdsa_oracle(tmp_path, flags=("-DPQVTEST_NO_PREHASH",))
    _verified_partial(tmp_path, "--audit-slhdsa", so, "SLH-DSA-SHA2-128f")
    _verified_full(tmp_path, "--audit-slhdsa", _slhdsa_oracle(tmp_path), "SLH-DSA-SHA2-128f")


def test_full_coverage_fails_a_partial_dsa_audit(tmp_path, monkeypatch, quick_dsa):
    path, keep = _dsa_shim(tmp_path)
    argv = ("--audit-dsa", path, "ML-DSA-65", "--accumulated", "0")
    _verified_partial(tmp_path, *argv)
    _as_full_scope(monkeypatch, "pq_verify.dsa_audit", "pqverify_audit_dsa")
    _verified_full(tmp_path, *argv)


def test_full_coverage_fails_a_partial_fndsa_audit(tmp_path, monkeypatch):
    argv = ("--audit-fndsa", _fndsa_shim(tmp_path), "FN-DSA-512")
    _verified_partial(tmp_path, *argv)
    _as_full_scope(monkeypatch, "pq_verify.fndsa_audit", "pqverify_audit_fndsa")
    _verified_full(tmp_path, *argv)


def test_full_coverage_fails_a_partial_mceliece_audit(tmp_path, monkeypatch):
    from pq_verify import mceliece_audit
    argv = ("--audit-mceliece", _mceliece_shim(tmp_path, "mceliece348864"), "mceliece348864")
    _verified_full(tmp_path, *argv)
    _hide(monkeypatch, mceliece_audit.VendorMcEliece, "enc")
    _verified_partial(tmp_path, *argv)


def test_full_coverage_fails_a_partial_hqc_audit(tmp_path, monkeypatch):
    from pq_verify import hqc_audit
    argv = ("--audit-hqc", _hqc_shim(tmp_path), "HQC-1")
    _verified_full(tmp_path, *argv)
    _hide(monkeypatch, hqc_audit.VendorHQC, "code_decode")
    _verified_partial(tmp_path, *argv)


def test_full_coverage_fails_a_partial_hbs_audit(tmp_path, monkeypatch, quick_hbs):
    path, keep = _hbs_shim(tmp_path, lms_only=True)
    _verified_partial(tmp_path, "--audit-hbs", path)
    _as_full_scope(monkeypatch, "pq_verify.hbs_audit", "pqverify_audit_hbs")
    _verified_full(tmp_path, "--audit-hbs", path)


def test_full_coverage_fails_a_partial_harness_audit(tmp_path, monkeypatch):
    from pq_verify import harness_audit
    monkeypatch.setattr(harness_audit, "Harness", _StandInHarness)
    argv = ("--audit-harness", sys.executable, "ML-KEM-512", "--accumulated", "0")
    for na in ({}, {"decaps": (3, "the harness cannot express them")}):
        monkeypatch.setattr(harness_audit, "run_kem", lambda h, ps, load, _na=na, **kw: (
            {"keyGen": (2, 2), "encaps": (2, 2)}, dict(_na), [], {},
            dict({"keyGen": "pass", "encaps": "pass"},
                 **dict.fromkeys(_na, "not_applicable"))))
        (_verified_partial if na else _verified_full)(tmp_path, *argv)


def test_full_coverage_fails_a_partial_contained_audit(tmp_path, monkeypatch):
    # No fresh questions here. Without kyber-py they cannot be built, the run
    # is degraded, and --require-full-coverage fails it for that alone, as it
    # should; the scope's own branch would go untested behind it.
    from pq_verify import contained
    real = contained.pqverify_audit_contained
    monkeypatch.setattr(contained, "pqverify_audit_contained",
                        lambda *a, **kw: real(*a, **dict(kw, fresh=0)))
    argv = ("--audit-contained", _contained_lib(tmp_path), "ML-KEM-512", "--accumulated", "0")
    _verified_partial(tmp_path, *argv)
    _as_full_scope(monkeypatch, "pq_verify.contained", "pqverify_audit_contained")
    _verified_full(tmp_path, *argv)


# ----------------------------------------------------------------------
# ML-DSA: no NIST key pair for the pre-hash round trip is "not run"
# ----------------------------------------------------------------------

def test_dsa_pre_hash_round_trip_without_a_nist_key_pair_was_not_run(tmp_path):
    """The round trips sign with NIST's first keyGen key pair. A vector source
    without keyGen vectors for the set has none, and a library with its own
    HashML-DSA signer and verifier then did not have them run: not run, which
    is not verified, not "not applicable", which would be."""
    path, keep = _dsa_shim(tmp_path, source="mldsa_native_shim.c")
    vd = _vector_dir(tmp_path, _DSA_FILES, drop=lambda s, g: "keyGen" in s
                     and g.get("parameterSet") == "ML-DSA-65")
    r = _audit_shim(path, edge=False, vector_dir=vd)
    assert "preHashVerify" in _not_run(r["detail"]), r["detail"]
    assert "preHashVerify" not in r["not_applicable"], r["not_applicable"]
    assert (r["verified"], r["status"]) == (False, "CANNOT VERIFY")
    full = _audit_shim(path, edge=False,                  # the control: the key pair
                       vector_dir=_vector_dir(tmp_path, _DSA_FILES, name="all"))
    p, t = full["detail"]["preHashVerify"]
    assert p == t > 0 and full["verified"], full["detail"]


# ----------------------------------------------------------------------
# The second line
# ----------------------------------------------------------------------

@pytest.mark.parametrize("stages, outcomes, why", [
    ({"a": (0, 0)}, {"a": "pass"}, "stage a is a pass at 0/0"),
    ({"a": (2, 2)}, {"a": "cannot_check"}, "stage a is cannot_check at 2/2"),
    ({"a": (2, 2)}, {"a": "pass", "b": "pass"},
     "stage b is pass and not among the stages reported"),
    ({"a": (0, 1), "b": (1, 1)}, {"a": "not_applicable", "b": "pass"},
     "stage a is not_applicable at 0/1"),
    ({"a": (0, 1), "b": (1, 1)}, {"a": "not_run", "b": "pass"}, "stage a is not_run at 0/1"),
], ids=["pass on no case", "cannot_check at full counts", "pass for a stage not reported",
        "a failing stage said not to apply", "a failing stage said not to have run"])
def test_finalize_refuses_a_report_that_disagrees_with_its_outcomes(stages, outcomes, why):
    from pq_verify import verdict as V
    p = sum(c[0] for c in stages.values())
    t = sum(c[1] for c in stages.values())
    doc = {"stages": {s: {"passed": c[0], "total": c[1]} for s, c in stages.items()},
           "findings": [], "summary": {"checks_passed": p, "checks_total": t, "findings": 0}}
    out = V.finalize(doc, outcomes)
    assert (out["status"], out["verified"]) == ("CANNOT VERIFY", False), out["findings"]
    assert why in out["findings"][-1], out["findings"]
    assert out["finding_rules"][-1] == "PQV000"


@pytest.mark.parametrize("stages, outcomes", [
    ({"a": (2, 2), "b": (0, 0)}, {"a": "pass", "b": "not_run"}),
    ({"a": (2, 2), "not_run:b": (0, 1)}, {"a": "pass", "not_run:b": "not_run"}),
    ({"a": (2, 2), "b": (0, 1)}, {"a": "pass", "b": "cannot_check"}),
    ({"a": (2, 2)}, {"a": "pass", "b": "not_run", "c": "not_applicable"}),
], ids=["no case", "no NIST vector", "could not be checked", "not among the stages"])
def test_finalize_takes_each_way_an_audit_says_a_stage_did_not_run(stages, outcomes):
    """The control: none of these is a disagreement. CANNOT VERIFY, and the
    findings are the ones the report came with."""
    from pq_verify import verdict as V
    doc = {"stages": {s: {"passed": c[0], "total": c[1]} for s, c in stages.items()},
           "findings": ["cannot verify: b"], "finding_rules": ["PQV000"],
           "finding_keys": ["b"], "summary": {
               "checks_passed": sum(c[0] for c in stages.values()),
               "checks_total": sum(c[1] for c in stages.values()), "findings": 1}}
    out = V.finalize(doc, outcomes)
    assert (out["status"], out["verified"]) == ("CANNOT VERIFY", False)
    assert out["findings"] == ["cannot verify: b"], out["findings"]


def _mce(so, ps, **kw):
    from pq_verify.mceliece_audit import pqverify_audit_mceliece
    with _isolated_degraded(), contextlib.redirect_stdout(io.StringIO()):
        return pqverify_audit_mceliece(so, ps, verbose=False, **kw)


def test_mceliece_audit_requires_the_padding_stage_of_a_padded_set(tmp_path, monkeypatch):
    """mceliece6960119 has padding bits; a run whose padding checks never ran
    is not run, not verified on the other stages."""
    from pq_verify import mceliece_audit
    real = mceliece_audit.run

    def without_padding(v):
        T = real(v)
        T.detail.pop("padding")
        return T
    monkeypatch.setattr(mceliece_audit, "run", without_padding)
    r = _mce(_mceliece_shim(tmp_path, "mceliece6960119"), "mceliece6960119")
    assert (r["verified"], r["status"]) == (False, "CANNOT VERIFY"), r["detail"]
    assert r["outcomes"]["padding"] == "not_run"


def test_mceliece_audit_requires_the_constant_time_stages_it_asked_for(tmp_path, monkeypatch):
    """Constant time asked for and run: its operations' stages count, and a run
    that reported none of them was not run."""
    from pq_verify import mceliece_audit
    so = _mceliece_shim(tmp_path, "mceliece348864")
    for stages, verified in (({"encaps": (1, 1), "decaps": (1, 1)}, True), ({}, False)):
        monkeypatch.setattr(mceliece_audit, "constant_time",
                            lambda v, _s=stages: {"stages": dict(_s)})
        r = _mce(so, "mceliece348864", constant_time_check=True)
        assert r["verified"] is verified, (stages, r["detail"])
        if verified:
            assert r["detail"]["ct:encaps"] == r["detail"]["ct:decaps"] == (1, 1)
        else:
            assert r["status"] == "CANNOT VERIFY"
            assert r["outcomes"]["ct:encaps"] == r["outcomes"]["ct:decaps"] == "not_run"
