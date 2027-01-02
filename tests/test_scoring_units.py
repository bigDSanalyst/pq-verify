"""The last steps from checks to a verdict, one function at a time:
pq_verify/verdict.py, and in pq_verify/response.py the comparison of an answer
(_compare) and the scoring of an LMS signature (_score_lms_siggen).

tests/test_inward_mutation.py tells whether these tests are enough. It plants
one mistake at a time in those functions, and a test here, or an earlier unit
test of verdict.py, has to fail on it.
"""
import contextlib
import functools
import io

import pytest

from pq_verify import hbs as H, response as R, verdict as V

_DEFECT = "cannot verify: the report disagrees with its own checks ("


def _report(stages, **more):
    """A report with these stages and no findings, and a summary that fits."""
    return dict({"stages": {s: {"passed": p, "total": t} for s, (p, t) in stages.items()},
                 "findings": [], "summary": {
                     "checks_passed": sum(p for p, _ in stages.values()),
                     "checks_total": sum(t for _, t in stages.values()), "findings": 0}}, **more)


def _refused(doc, outcomes, *whys, **kw):
    """finalize() does not verify the report, and its last finding says why."""
    out = V.finalize(doc, outcomes, **kw)
    assert (out["status"], out["verified"]) == ("CANNOT VERIFY", False)
    assert out["findings"][-1] == _DEFECT + "; ".join(whys) + "), a pq-verify defect"
    return out


# ----------------------------------------------------------------------
# verdict.py
# ----------------------------------------------------------------------

@pytest.mark.parametrize("counts", [
    (1, True), (1, 1.0), (0, None), (True, 1), (1.0, 1), None, (1,), (1, 1, 1)])
def test_counts_that_are_not_two_integers_are_refused(counts):
    """Both numbers are held to it, and True and 1.0 are not integers."""
    with pytest.raises(ValueError, match="^stage 'a': .* is not \\(passed, total\\)$"):
        V.stage_outcomes({"a": counts})


def test_each_stage_that_did_not_run_or_does_not_apply_has_its_outcome():
    """Each, not only the first. One that has cases keeps what they showed."""
    assert V.stage_outcomes({"a": (1, 1), "b": (0, 1)}, ["a", "b", "c", "d"], (),
                            ["a", "b", "e", "f"]) == {
        "a": "pass", "b": "fail", "c": "not_run", "d": "not_run", "e": "not_applicable",
        "f": "not_applicable"}


def test_a_word_that_is_no_outcome_is_refused_with_its_stage():
    with pytest.raises(ValueError, match="^not an outcome, for stage\\(s\\) 2, b$"):
        V.verdict({"b": "passed", "a": "pass", 2: None})


def test_a_stage_that_never_ran_is_named_unless_the_coverage_rule_names_it():
    """pq_verify.coverage reports a stage of NIST's vectors that did not run
    itself, as not_run:<stage>. Every other one is named here, and no stage
    that has another outcome."""
    outcomes = {"b": "not_run", "not_run:c": "not_run", "a": "not_run", "d": "pass", "e": "fail",
                "f": "cannot_check", "g": "not_applicable"}
    assert V.never_ran(outcomes) == ["a", "b"]
    said = io.StringIO()
    with contextlib.redirect_stdout(said):
        V.print_never_ran(outcomes)
    assert [line.split()[:4] for line in said.getvalue().splitlines()] == [
        ["FAIL", "a", "not", "run:"], ["FAIL", "b", "not", "run:"]]


@pytest.mark.parametrize("said", [
    None, {}, {"passed": 2}, {"status": "VERIFIED"}, {"status": "VERIFIED", "verified": True}])
def test_an_audit_whose_own_answer_fits_its_outcomes_keeps_it(said):
    """The control: what the audit said agrees, or it said nothing."""
    out = V.finalize(_report({"a": (2, 2)}), {"a": "pass"}, said=said)
    assert (out["status"], out["verified"], out["findings"]) == ("VERIFIED", True, [])


def test_a_finding_beside_passing_stages_is_a_finding():
    """The audit says that it found something: no disagreement."""
    out = V.finalize(_report({"a": (2, 2)}, findings=["a leak"], finding_rules=["PQV003"]),
                     {"a": "pass"}, findings=True)
    assert (out["status"], out["verified"]) == ("FINDINGS PRESENT", False)
    assert out["findings"] == ["a leak"]


def test_an_audit_whose_own_answer_differs_from_its_outcomes_is_not_verified():
    """Its status and its `verified` are each held to them, whichever way the
    audit and its outcomes differ."""
    status = "the audit's own status is {}, its stages' outcomes give {}".format
    verified = "the audit's own verified is {}, its stages' outcomes give {}".format
    passed = lambda: _report({"a": (2, 2)})
    _refused(passed(), {"a": "pass"}, status("FINDINGS PRESENT", "VERIFIED"),
             said={"status": "FINDINGS PRESENT", "verified": True})
    _refused(passed(), {"a": "pass"}, verified(False, True),
             said={"status": "VERIFIED", "verified": False})
    failed = lambda: _report({"a": (1, 2)}, findings=["a: 1/2"], finding_rules=["PQV008"])
    _refused(failed(), {"a": "fail"}, status("VERIFIED", "FINDINGS PRESENT"),
             verified(True, False), said={"status": "VERIFIED", "verified": True})
    out = V.finalize(failed(), {"a": "fail"}, said={"status": "FINDINGS PRESENT",
                                                   "verified": False})
    assert (out["status"], out["findings"]) == ("FINDINGS PRESENT", ["a: 1/2"])


@pytest.mark.parametrize("counts", [(2, 2), (0, 1)], ids=["passed", "failed"])
@pytest.mark.parametrize("outcome", ["not_applicable", "not_run"])
def test_a_stage_with_cases_did_apply_and_did_run(outcome, counts):
    """Whether they passed or not. The stage beside it, which has none, may
    be either."""
    out = V.disagreements(_report({"a": counts, "b": (0, 0), "c": (1, 1)}, findings=["a"],
                                  finding_rules=["PQV000"]),
                          {"a": outcome, "b": outcome, "c": "pass"}, "CANNOT VERIFY")
    assert out == [f"stage a is {outcome} at {counts[0]}/{counts[1]}"]


@pytest.mark.parametrize("counts", [
    {}, {"passed": 1}, {"total": 2}, {"passed": 3, "total": 2}], ids=[
    "none", "passed only", "total only", "more passed than there are"])
@pytest.mark.parametrize("outcome, says", [("pass", "a pass"), ("fail", "fail"),
                                           ("cannot_check", "cannot_check")])
def test_a_stage_whose_counts_make_no_sense_shows_nothing(outcome, says, counts):
    """A pass or a failure is read off two numbers. Without them there is a
    disagreement, not an error and not a pass."""
    doc = {"stages": {"a": counts, "b": {"passed": 1, "total": 1}}, "findings": ["a"],
           "finding_rules": ["PQV000"]}
    assert V.disagreements(doc, {"a": outcome, "b": "pass"}, "CANNOT VERIFY") == [
        f"stage a is {says} at {counts.get('passed')}/{counts.get('total')}"]


def test_the_summary_is_held_to_the_stages_if_both_count():
    """A report whose summary has no counts, one without a summary, one
    without stages: nothing to compare, so no disagreement. A stage without
    counts adds none."""
    passes = {"a": "pass"}
    whole = _report({"a": (2, 2)})
    silent = _report({"a": (2, 2)}, summary={"findings": 0})
    unsummarised = {"stages": whole["stages"], "findings": []}
    unstaged = {"summary": {"checks_passed": 5, "checks_total": 5}}
    countless = _report({"a": (2, 2)})
    countless["stages"]["b"] = {}
    for doc, outcomes in ((whole, passes), (silent, passes), (unsummarised, passes),
                          (unstaged, passes), ({}, passes),
                          (countless, {"a": "pass", "b": "not_applicable"})):
        assert V.disagreements(doc, outcomes, "VERIFIED") == []
    for passed, total in ((2, 2), (0, 2), (1, 1), (1, 3)):
        off = _report({"a": (1, 2)}, findings=["a"], finding_rules=["PQV008"],
                      summary={"checks_passed": passed, "checks_total": total})
        assert V.disagreements(off, {"a": "fail"}, "FINDINGS PRESENT") == [
            f"the summary counts {passed}/{total}, the stages 1/2"]


def test_each_finding_has_its_rule_and_its_key():
    """A report without the field for keys has none to compare."""
    found = functools.partial(_report, {"a": (1, 2)}, findings=["a: 1/2"])
    outcomes, status = {"a": "fail"}, "FINDINGS PRESENT"
    for doc in (found(finding_rules=["PQV008"]),
                found(finding_rules=["PQV008"], finding_keys=["stage:a"])):
        assert V.disagreements(doc, outcomes, status) == []
    for n in (0, 2):
        assert V.disagreements(found(finding_rules=["PQV008"] * n), outcomes, status) == [
            f"1 finding(s) listed, {n} rule(s) for them"]
        assert V.disagreements(found(finding_rules=["PQV008"], finding_keys=["stage:a"] * n),
                               outcomes, status) == [f"1 finding(s) listed, {n} key(s) for them"]


def test_a_disagreement_is_added_to_the_findings_there_are():
    """What the audit found stays, in its order, with its rules and keys."""
    doc = _report({"a": (1, 2), "b": (2, 2)}, findings=["a: 1/2", "a leak"],
                  finding_rules=["PQV008", "PQV003"], finding_keys=["stage:a", "leak"])
    out = _refused(doc, {"b": "fail", "a": "fail"}, "stage b is fail at 2/2")
    assert out["findings"][:-1] == ["a: 1/2", "a leak"]
    assert out["finding_rules"] == ["PQV008", "PQV003", "PQV000"]
    assert out["finding_keys"] == ["stage:a", "leak", "verdict:disagreement"]
    assert list(out["outcomes"].items()) == [("a", "fail"), ("b", "fail")]


def test_the_summary_counts_the_findings_only_where_it_did_before():
    """A disagreement is one more finding. A summary that has no number of
    findings is not given one, and a report without a summary stays so."""
    outcomes, why = {"a": "fail"}, ("stage a is fail at 2/2",
                                    "FINDINGS PRESENT with no finding listed to say why")
    counted = _refused(_report({"a": (2, 2)}), outcomes, *why)
    assert counted["summary"] == {"checks_passed": 2, "checks_total": 2, "findings": 1}
    uncounted = _refused(_report({"a": (2, 2)}, summary={"checks_passed": 2, "checks_total": 2}),
                         outcomes, *why)
    assert uncounted["summary"] == {"checks_passed": 2, "checks_total": 2}
    bare = _refused({"stages": {"a": {"passed": 2, "total": 2}}}, outcomes, *why)
    assert set(bare) == {"stages", "findings", "finding_rules", "finding_keys", "status",
                         "verified", "outcomes"}


# ----------------------------------------------------------------------
# response.py: an answer against the expected one
# ----------------------------------------------------------------------

@pytest.mark.parametrize("want, got, scored", [
    (True, True, ("ok", None)),
    (False, False, ("ok", None)),
    (True, False, ("mismatch", "f: answered False, expected True")),
    (False, True, ("mismatch", "f: answered True, expected False")),
    (True, 1, ("malformed", "f: expected a JSON boolean, got int")),
    (False, "false", ("malformed", "f: expected a JSON boolean, got str")),
    ("00FF", "00ff", ("ok", None)),
    ("00ff", "00FF", ("ok", None)),
    ("00FF", "00F", ("malformed", "f: not an even-length hex string")),
    ("00FF", True, ("malformed", "f: not an even-length hex string")),
    ("00FF", "00FF01", ("mismatch", "f: 3 bytes, expected 2")),
    ("00FF0102", "00FF", ("mismatch", "f: 2 bytes, expected 4")),
    (1, "01", ("malformed", "f: unsupported expected type int")),
    (None, None, ("malformed", "f: unsupported expected type NoneType")),
])
def test_an_answer_is_scored_and_the_note_says_why(want, got, scored):
    """1 is not true and an empty answer is not an empty expectation: what is
    no answer at all is malformed, never right."""
    assert R._compare("f", want, got) == scored


@pytest.mark.parametrize("digit, wrong, note", [
    (0, "F", "byte 0: …F0112233445566778899AABB… expected …00112233445566778899AABB…"),
    (1, "F", "byte 0: …0F112233445566778899AABB… expected …00112233445566778899AABB…"),
    (7, "F", "byte 3: …0011223F445566778899AABB… expected …00112233445566778899AABB…"),
    (18, "F", "byte 9: …55667788F9AABBCCDDEEFF00… expected …5566778899AABBCCDDEEFF00…"),
    (19, "0", "byte 9: …5566778890AABBCCDDEEFF00… expected …5566778899AABBCCDDEEFF00…"),
])
def test_a_wrong_answer_names_the_first_byte_that_differs(digit, wrong, note):
    """With the digits around it, whichever digit of the byte is wrong, and
    whatever differs after it."""
    want = "00112233445566778899AABBCCDDEEFF" * 2
    got = want[:digit] + wrong + want[digit + 1:-1] + "0"
    assert R._compare("f", want, got) == ("mismatch", "f: first differs at " + note)


# ----------------------------------------------------------------------
# response.py: an LMS signature under the responder's own key
# ----------------------------------------------------------------------

_GROUP = {"lmsMode": "LMS_SHA256_M32_H5", "lmOtsMode": "LMOTS_SHA256_N32_W1"}
_MESSAGE = {"message": "00112233"}
_NOT_A_KEY = ("mismatch", "publicKey is not a LMS_SHA256_M32_H5/LMOTS_SHA256_N32_W1 key")
_NOT_VALID = ("mismatch", "signature does not verify under the response's publicKey")


@functools.lru_cache(maxsize=None)
def _tree(seed):
    return H.LMSTree(H.LMS_BY_NAME[_GROUP["lmsMode"]], H.LMOTS_BY_NAME[_GROUP["lmOtsMode"]],
                     bytes([seed]) * 32, bytes(16))


@functools.lru_cache(maxsize=None)
def _signed(leaf, seed=1):
    return _tree(seed).sign(bytes.fromhex(_MESSAGE["message"]), leaf, bytes(32)).hex()


def _score(signature, public_key=None, leaves=None, tc=1, rgroup=True):
    """What the signature of one test scores. `rgroup`: the response's group,
    with this public key unless it is given."""
    if rgroup is True:
        rgroup = {"publicKey": _tree(1).public_key.hex() if public_key is None else public_key}
    return R._score_lms_siggen(_GROUP, _MESSAGE, {"signature": signature}, rgroup,
                               {} if leaves is None else leaves, tc)


def test_a_signature_under_the_responses_key_is_right():
    """The control of the tests below."""
    assert _score(_signed(0)) == ("ok", None)
    assert _score(_signed(0), _tree(1).public_key.hex().upper()) == ("ok", None)


@pytest.mark.parametrize("rgroup", [None, {}, {"publicKey": None}, {"publicKey": "0g"}],
                         ids=["no group", "no key", "null", "not hex"])
def test_a_response_group_without_a_public_key_is_malformed(rgroup):
    assert _score(_signed(0), rgroup=rgroup) == (
        "malformed", "publicKey: the response's test group carries no hex publicKey")


@pytest.mark.parametrize("signature", [None, "", "abc"])
def test_an_lms_signature_that_is_not_hex_is_malformed(signature):
    assert _score(signature) == ("malformed", "signature: not an even-length hex string")


def test_a_public_key_is_of_the_groups_type_by_its_first_eight_bytes():
    """Four for the LMS type (5 here) and four for the LM-OTS type (1). A key
    that stops there has the type, and nothing to verify with. One byte fewer
    is no type, whatever the seven read as."""
    lms, ots, key = bytes([0, 0, 0, 5]), bytes([0, 0, 0, 1]), _tree(1).public_key
    assert key[:8] == lms + ots
    assert _score(_signed(0), (lms + ots).hex()) == _NOT_VALID
    assert _score(_signed(0), (lms + ots[1:]).hex()) == _NOT_A_KEY
    for other in (bytes([0, 0, 0, 6]) + ots, lms + bytes([0, 0, 0, 2]), ots + lms,
                  bytes([1, 0, 0, 5]) + ots, lms + bytes([1, 0, 0, 1])):
        assert _score(_signed(0), (other + key[8:]).hex()) == _NOT_A_KEY


def test_a_signature_of_another_message_or_key_is_wrong():
    changed = bytearray.fromhex(_signed(0))
    changed[-1] ^= 1
    assert _score(changed.hex()) == _NOT_VALID
    assert _score(_signed(0, seed=2)) == _NOT_VALID


def test_a_leaf_signs_once_under_one_key():
    """Anywhere in the response, however its key is written. Another leaf, or
    another key's, is another one-time key. The message names the leaf and
    the test that used it."""
    leaves, key = {}, _tree(1).public_key.hex()
    assert _score(_signed(3), key, leaves, tc=11) == ("ok", None)
    assert _score(_signed(4), key, leaves, tc=12) == ("ok", None)
    assert _score(_signed(3, seed=2), _tree(2).public_key.hex(), leaves, tc=13) == ("ok", None)
    assert _score(_signed(3), key.upper(), leaves, tc=14) == (
        "mismatch", "leaf 3 already signed tcId 11 under the same key: a one-time key used twice")
