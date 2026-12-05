"""The SLH-DSA audit's verdicts, at the C boundary.

slhdsa-c's verifiers answer 1 (valid) or 0 (invalid), as slh_dsa.h says.
pq_verify.slhdsa_audit read 1 as valid and every other answer as a
rejection, so a verifier answering -1 for a forged signature -- valid to a
caller that tests the result, `if (slh_verify(...))` -- passed every case
NIST says to reject. And the coverage rule (pq_verify.coverage) asked
nothing of a liboqs build that does not export slhdsa-c's parameter
objects: a stage no vector reached went unseen, and the run was VERIFIED.

Kept apart from test_pqverify.py for that file's size alone; the shims'
builder and the audit runner are imported from there.
"""
from tests.test_pqverify import (_SLHDSA_FILES, _not_run, _slhdsa_audit, _slhdsa_oracle,
                                 _vector_dir)

_SIGVER = {"sigVerInternal", "sigVerPure", "sigVerPreHash"}


def _failing(r):
    return {s for s, (p, t) in r["detail"].items() if p < t}


def test_slhdsa_audit_fails_a_verifier_answering_outside_its_contract(tmp_path):
    """-1 for each signature it rejects: a caller testing the result takes
    every forged signature for valid. The audit read -1 as a rejection, and
    the library was VERIFIED, 145/145, as the one answering 0."""
    r = _slhdsa_audit(_slhdsa_oracle(tmp_path, flags=("-DPQVTEST_REJECT_MINUS1",)))
    # NIST's must-reject cases, and the refusals of the edge cases
    assert _failing(r) == _SIGVER | {"contextLength", "unknownPreHash"}
    assert r["verified"] is False and r["status"] == "FINDINGS PRESENT"
    for f in r["failures"]:
        assert "returned -1" in f["detail"] and "1 (valid) or 0 (invalid)" in f["detail"], f
    # a valid signature still answers 1, and passes
    assert all(p > 0 for s, (p, t) in r["detail"].items() if s in _SIGVER)
    assert r["detail"]["preHashVerify"] == (12, 12)


def test_slhdsa_audit_through_liboqs_holds_slhdsa_c_verifier_to_its_contract(tmp_path):
    """liboqs's API answers OQS_SUCCESS or not, which the audit reads as
    liboqs's callers do; the internal interface is slhdsa-c's own
    slh_verify_internal, whose answer is 1 or 0."""
    r = _slhdsa_audit(_slhdsa_oracle(tmp_path, flags=("-DPQVTEST_INTERNAL_REJECT_MINUS1",),
                                     shim="slhdsa_oqs_shim.c"))
    assert r["abi"] == "oqs"
    assert _failing(r) == {"sigVerInternal"} and r["verified"] is False
    assert "slh_verify_internal returned -1" in r["failures"][0]["detail"]


def test_slhdsa_audit_through_liboqs_without_internals_fails_a_stage_no_vector_reached(
        tmp_path):
    """A liboqs build that does not export slhdsa-c's parameter objects (nor
    slh_sign_internal and slh_verify_internal) still has the pure and
    pre-hash API. Given vectors without the sigVer groups of the set, its
    run was VERIFIED with none of NIST's signature-verification vectors run:
    only round trips of its own pre-hash signatures, which a verifier that
    accepts everything passes too."""
    from pq_verify.report import to_json_slhdsa_audit
    so = _slhdsa_oracle(tmp_path, flags=("-DPQVTEST_NO_INTERNAL",), shim="slhdsa_oqs_shim.c")
    vd = _vector_dir(tmp_path, _SLHDSA_FILES,
                     drop=lambda s, g: "sigVer" in s
                     and g.get("parameterSet") == "SLH-DSA-SHA2-128f")
    r = _slhdsa_audit(so, vector_dir=vd)
    assert r["abi"] == "oqs"
    assert _not_run(r["detail"]) == {"sigVerPure", "sigVerPreHash"}  # no internal interface
    assert r["verified"] is False and r["status"] == "CANNOT VERIFY"
    doc = to_json_slhdsa_audit(r, param_set="SLH-DSA-SHA2-128f")
    assert "SLH-DSA: stage sigVerPure: no NIST vector ran, so it was not checked" \
        in doc["findings"]
    # the control: every vector there, the same library verifies, the internal
    # interface counted as not applicable
    full = _slhdsa_audit(so, vector_dir=_vector_dir(tmp_path, _SLHDSA_FILES, name="all"))
    assert full["verified"] is True and not _not_run(full["detail"])
    assert full["not_applicable"]["sigVerInternal"][0] == 14
    assert "sigVerInternal" not in full["detail"]
