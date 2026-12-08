"""Structural routing: findings carry the rule they belong to.

Findings used to be routed by their text: a table of needles, first match
wins, PQV001 when none matched. Its order could file a row under the wrong
rule, words a finding quoted from elsewhere could change its rule, and every
new finding text had to keep it in sync. These tests pin the replacement:
producers declare each finding's rule where they word it, the pairs are
checked wherever a report is assembled, and the constant-time check that was
asked for and could not run is PQV015, in each audit that has one.
"""

import ast
import json
import os
import pathlib
import re

import pytest

from pq_verify import report
from pq_verify import verdict as V

_ROOT = pathlib.Path(__file__).resolve().parent.parent


# -- the needle map is gone ----------------------------------------------------

def test_the_needle_map_is_gone():
    assert not hasattr(report, "_FINDING_MAP")
    assert not hasattr(report, "_rule_for")


def test_pqv015_is_declared_at_error_level():
    assert report.RULES["PQV015"]["name"] == "VerificationUnavailable"
    assert report.RULES["PQV015"]["level"] == "error"


def test_every_rule_the_source_names_is_declared():
    """add_finding refuses an undeclared rule only when its line runs; a rule
    named on a path no test takes would raise in a user's audit instead. So
    every rule id written anywhere in pq_verify's source must be in RULES."""
    named = set()
    for path in (_ROOT / "pq_verify").rglob("*.py"):
        for node in ast.walk(ast.parse(path.read_text(), filename=str(path))):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                named |= set(re.findall(r"\bPQV\d{3}\b", node.value))
    assert named, "no rule ids found: the scan is broken"
    assert named <= set(report.RULES), sorted(named - set(report.RULES))


def test_the_readme_lists_exactly_the_rules_there_are():
    rows = set(re.findall(r"^\| `(PQV\d{3})` \|", (_ROOT / "README.md").read_text(),
                          re.M))
    assert rows == set(report.RULES), (sorted(set(report.RULES) - rows),
                                       sorted(rows - set(report.RULES)))


# -- the pairs are enforced ----------------------------------------------------

def test_add_finding_refuses_a_rule_the_registry_does_not_define():
    findings, rules, keys = [], [], []
    with pytest.raises(ValueError):
        report.add_finding(findings, rules, keys, "PQV999", "k", "x")
    assert findings == [] and rules == [] and keys == []


def test_add_finding_refuses_a_finding_without_a_key():
    """A finding's key is its identity in SARIF (to_sarif): one that is not
    a non-empty string is refused, and nothing is appended."""
    for key in ("", None, 7, ["k"]):
        findings, rules, keys = [], [], []
        with pytest.raises(ValueError):
            report.add_finding(findings, rules, keys, "PQV000", key, "cannot verify: x")
        assert findings == [] and rules == [] and keys == [], key


def test_add_finding_appends_in_lockstep():
    findings, rules, keys = [], [], []
    report.add_finding(findings, rules, keys, "PQV000", "cannot-verify", "cannot verify: x")
    report.add_finding(findings, rules, keys, "PQV006", "case:g1:1",
                       "response: mismatch -- no")
    assert findings == ["cannot verify: x", "response: mismatch -- no"]
    assert rules == ["PQV000", "PQV006"]
    assert keys == ["cannot-verify", "case:g1:1"]


def test_finding_pairs_rejects_one_rule_without_the_other():
    with pytest.raises(ValueError):
        report.finding_pairs(["a finding"], [])
    with pytest.raises(ValueError):
        report.finding_pairs([], ["PQV000"])


def test_finding_triples_rejects_a_finding_without_its_key():
    with pytest.raises(ValueError):
        report.finding_triples(["a finding"], ["PQV000"], [])
    with pytest.raises(ValueError):
        report.finding_triples([], [], ["k"])
    with pytest.raises(ValueError):
        report.finding_triples(["a finding"], ["PQV000"], [""])
    with pytest.raises(ValueError):             # the rules are still checked
        report.finding_triples(["a finding"], [], ["k"])
    assert report.finding_triples(["a finding"], ["PQV000"], ["k"]) \
        == (["a finding"], ["PQV000"], ["k"])


def test_to_sarif_raises_on_an_unpaired_report():
    with pytest.raises(ValueError):
        report.to_sarif([{"name": "x.so", "findings": ["a finding"]}])
    with pytest.raises(ValueError):             # its rule, but no key
        report.to_sarif([{"name": "x.so", "findings": ["a finding"],
                          "finding_rules": ["PQV000"]}])
    s = report.to_sarif([{"name": "x.so", "findings": ["a finding"],
                          "finding_rules": ["PQV000"], "finding_keys": ["k"]}],
                        tool_version="t")
    assert s["runs"][0]["results"][0]["ruleId"] == "PQV000"


def test_verdict_files_an_unpaired_report_as_a_pq_verify_defect():
    """A producer's imbalance is named, not papered over: the verdict is
    CANNOT VERIFY with the defect as a finding, the defect pair it appends
    is itself well-formed, and to_sarif still refuses the report."""
    doc = {"stages": {"a": {"passed": 1, "total": 1}},
           "findings": ["a finding without its rule"],
           "summary": {"checks_passed": 1, "checks_total": 1, "findings": 1}}
    out = V.finalize(doc, {"a": "pass"})
    assert out["status"] == "CANNOT VERIFY" and out["verified"] is False
    assert out["findings"][-1].startswith("cannot verify: ")
    assert "0 rule(s) for them" in out["findings"][-1]
    assert out["finding_rules"][-1] == "PQV000"
    assert out["finding_keys"] == ["verdict:disagreement"]
    with pytest.raises(ValueError):
        report.to_sarif([{"name": "x.so", "findings": out["findings"],
                          "finding_rules": out["finding_rules"],
                          "finding_keys": out["finding_keys"]}])


def test_verdict_files_a_report_whose_keys_do_not_match_its_findings():
    """The same for a finding's key: a report that carries keys and lists a
    different number of findings disagrees with itself."""
    doc = {"stages": {"a": {"passed": 1, "total": 1}},
           "findings": [], "finding_rules": [], "finding_keys": ["a key, no finding"],
           "summary": {"checks_passed": 1, "checks_total": 1, "findings": 0}}
    out = V.finalize(doc, {"a": "pass"})
    assert out["status"] == "CANNOT VERIFY" and out["verified"] is False
    assert "0 finding(s) listed, 1 key(s) for them" in out["findings"][-1]
    assert out["finding_rules"] == ["PQV000"]
    assert out["finding_keys"] == ["a key, no finding", "verdict:disagreement"]
    # a report that carries no keys at all is judged on its rules alone
    plain = V.finalize({"stages": {"a": {"passed": 0, "total": 1}},
                        "findings": ["stage a: 0/1"], "finding_rules": ["PQV001"],
                        "summary": {"checks_passed": 0, "checks_total": 1, "findings": 1}},
                       {"a": "fail"})
    assert plain["status"] == "FINDINGS PRESENT", plain["findings"]
    assert plain["findings"] == ["stage a: 0/1"] and "finding_keys" not in plain


# -- the source audit ----------------------------------------------------------

def test_source_audit_report_refuses_a_finding_without_its_rule():
    """A result's findings were copied by zipping them with its rules, so a
    finding without its rule left the report: FINDINGS PRESENT, no finding
    listed, and nothing in the SARIF."""
    from pq_verify.report import to_json_source_audit
    result = {"source": "/s", "status": "FINDINGS PRESENT", "verified": False,
              "checks": [], "exhaustive": None, "notes": [], "reason": None,
              "artifact": None, "findings": ["source: ntt.c:89: a value does not fit"]}
    with pytest.raises(ValueError):
        to_json_source_audit(result)
    with pytest.raises(ValueError):             # its rule, but no key
        to_json_source_audit(dict(result, finding_rules=["PQV010"]))
    doc = to_json_source_audit(dict(result, finding_rules=["PQV010"],
                                    finding_keys=["exhaustive:ntt"]))
    assert doc["findings"] == result["findings"] and doc["finding_rules"] == ["PQV010"]
    assert doc["finding_keys"] == ["exhaustive:ntt"] and doc["finding_locations"] == [None]


def test_source_audit_files_every_finding_it_words_as_pqv010(tmp_path, monkeypatch):
    """The audit itself, its CBMC runs and exhaustive harness stubbed: the
    finding judge() words reaches the result, the report and the SARIF
    paired with PQV010."""
    from pq_verify import source_audit as sa
    from pq_verify.report import to_json_source_audit, to_sarif
    from tests.test_pqverify import _SA_EX_OK, _sa_fake_library
    src = _sa_fake_library(tmp_path)
    monkeypatch.setattr(sa, "tools", lambda: {"cbmc": "5.95.1", "cc": "cc",
                                              "cc_path": "cc", "kissat": None, "z3": None})
    monkeypatch.setattr(sa, "screen", lambda *a, **k: None)
    monkeypatch.setattr(sa, "selftest", lambda *a, **k: [{"ok": True, "control": "c"}])
    wrong = dict(_SA_EX_OK, checks=dict(_SA_EX_OK["checks"],
                                        barrett_reduce={"cases": 9, "wrong": 2,
                                                        "first": "a = 7"}))
    monkeypatch.setattr(sa, "exhaustive", lambda *a, **k: wrong)
    monkeypatch.setattr(sa, "_schedule", lambda *a, **k: [])
    r = sa.pqverify_audit_source(src, verbose=False)
    assert r["status"] == "FINDINGS PRESENT", r["reason"]
    assert len(r["findings"]) == 1 and "barrett_reduce: 2 of 9 wrong" in r["findings"][0]
    assert r["finding_rules"] == ["PQV010"]
    assert r["finding_keys"] == ["exhaustive:barrett_reduce"]
    assert r["finding_locations"] == [{"path": str(pathlib.Path(src) / "reduce.c"),
                                       "line": None}]
    doc = to_json_source_audit(r)
    assert doc["findings"] == r["findings"] and doc["finding_rules"] == ["PQV010"]
    sarif = to_sarif([{"target": src, "findings": doc["findings"],
                       "finding_rules": doc["finding_rules"],
                       "finding_keys": doc["finding_keys"],
                       "finding_locations": doc["finding_locations"]}], tool_version="t")
    [res] = sarif["runs"][0]["results"]
    assert res["ruleId"] == "PQV010"
    assert res["locations"][0]["physicalLocation"]["artifactLocation"]["uri"] \
        == pathlib.Path(os.path.abspath(os.path.join(src, "reduce.c"))).as_uri()


# -- a rule text routing read from a stage's name ------------------------------

def test_contained_audit_files_what_its_filter_stopped_as_pqv011():
    """The contained worker's containment stage (a system call its filter
    stopped, or a process left behind) was PQV011 through its words "stage
    containment". Every other stage of the harness report is PQV001, so the
    builder names this one; its bounds stage stays PQV001."""
    r = {"status": "FINDINGS PRESENT", "verified": False, "parameter_set": "ML-KEM-512",
         "passed": 1, "total": 3,
         "detail": {"keyGen": (1, 1), "containment": (0, 1), "bounds": (0, 1)},
         "failures": [{"stage": "containment", "case": "ISO-SECCOMP-VIOLATION",
                       "detail": "the kernel stopped the worker"},
                      {"stage": "bounds", "case": "encaps argument 2",
                       "detail": "the library wrote outside a buffer it was given"}]}
    doc = report.to_json_contained_audit(r)
    assert [(f.split(": ")[1], rule) for f, rule in zip(doc["findings"],
                                                        doc["finding_rules"])] \
        == [("stage containment", "PQV011"), ("stage bounds", "PQV001")]


# -- the rows whose rule changes -----------------------------------------------
# The constant-time check that was asked for and could not run. Under text
# routing it was PQV001 (the fallback) or, for ML-DSA, PQV008 (its "ML-DSA:"
# prefix); it is PQV015. Each result below has the stage key and the reason
# its audit really gives.

def _rule_of(doc, prefix):
    hits = [n for n, f in enumerate(doc["findings"]) if f.startswith(prefix)]
    assert len(hits) == 1, doc["findings"]
    assert len(doc["findings"]) == len(doc["finding_rules"])
    return doc["finding_rules"][hits[0]]


def test_kem_constant_time_that_could_not_run_is_pqv015():
    d = report.to_json_kem(
        {"verified": False, "status": "CANNOT VERIFY", "passed": 60, "total": 61,
         "detail": {"keyGen": (25, 25), "encaps": (25, 25), "decaps": (10, 10),
                    "ct:unavailable": (0, 1)},
         "constant_time": {"unavailable": "valgrind is not installed"}},
        param_set="ML-KEM-768")
    assert _rule_of(d, "constant time: requested but could not run") == "PQV015"


def test_mldsa_constant_time_cannot_verify_is_pqv015():
    why = ("the library does not carry pq-verify's constant-time shim: ML-DSA's "
           "rejection loop branches on secret-derived values by design")
    d = report.to_json_dsa(
        {"verified": False, "status": "CANNOT VERIFY", "passed": 1, "total": 2,
         "detail": {"keyGen": (1, 1), "ct:cannot-verify": (0, 1)},
         "constant_time": {"cannot_verify": why}},
        param_set="ML-DSA-65")
    assert _rule_of(d, "ML-DSA: constant time: cannot verify") == "PQV015"


def test_mldsa_constant_time_requested_but_not_run_is_pqv015():
    d = report.to_json_dsa(
        {"verified": False, "status": "CANNOT VERIFY", "passed": 1, "total": 2,
         "detail": {"keyGen": (1, 1), "ct:unavailable": (0, 1)},
         "constant_time": {"unavailable": "valgrind is not installed"}},
        param_set="ML-DSA-65")
    assert _rule_of(d, "ML-DSA: constant time: requested but could not run") == "PQV015"


def test_fndsa_constant_time_that_could_not_run_is_pqv015():
    d = report.to_json_fndsa_audit(
        {"verified": False, "status": "CANNOT VERIFY", "passed": 1, "total": 2,
         "detail": {"sign": (1, 1), "ct:unavailable": (0, 1)},
         "constant_time": {"unavailable": "valgrind is not installed"}},
        param_set="FN-DSA-512")
    assert _rule_of(d, "FN-DSA (draft): constant time: requested but could not run") \
        == "PQV015"


def test_mceliece_constant_time_that_could_not_run_is_pqv015():
    d = report.to_json_mceliece_audit(
        {"verified": False, "passed": 40, "total": 41,
         "detail": {"keyGen": (10, 10), "encaps": (6, 6), "decaps": (24, 24),
                    "ct:unavailable": (0, 1)},
         "outcomes": {"keyGen": "pass", "encaps": "pass", "decaps": "pass",
                      "ct:unavailable": "cannot_check"},
         "constant_time": {"unavailable": "no encapsulation or decapsulation entry point"}},
        param_set="mceliece348864")
    assert _rule_of(d, "constant time: requested but could not run") == "PQV015"


# -- through the audits and the CLI --------------------------------------------

def test_mceliece_cli_sarif_files_constant_time_that_could_not_run_as_pqv015(
        tmp_path, monkeypatch):
    """--audit-mceliece --constant-time without Valgrind, through the CLI: the
    SARIF it writes carries the finding under PQV015, at error level."""
    from pq_verify import mceliece_audit
    from tests.test_pqverify import _mce_cli, _mceliece_shim, _no_valgrind
    monkeypatch.setattr(mceliece_audit, "constant_time", _no_valgrind)
    sarif_path = tmp_path / "mce.sarif"
    code, text, doc = _mce_cli(tmp_path, _mceliece_shim(tmp_path, "mceliece348864"),
                               "--constant-time", "--sarif", str(sarif_path))
    assert code == 1 and doc["status"] == "CANNOT VERIFY", text
    assert doc["finding_rules"] == ["PQV015"], doc["findings"]
    run = json.loads(sarif_path.read_text())["runs"][0]
    assert [(r["ruleId"], r["level"]) for r in run["results"]] == [("PQV015", "error")]
    assert "PQV015" in {rule["id"] for rule in run["tool"]["driver"]["rules"]}


def test_mldsa_audit_without_its_constant_time_shim_files_pqv015(tmp_path):
    """An ML-DSA library built without pq-verify's constant-time shim, audited
    with --constant-time: the check cannot run for it, and says why."""
    from pq_verify.report import to_json_dsa
    from tests.test_pqverify import _audit_shim, _dsa_shim
    path, keep = _dsa_shim(tmp_path)
    r = _audit_shim(path, edge=False, constant_time=True)
    assert r["detail"]["ct:cannot-verify"] == (0, 1)
    doc = to_json_dsa(r, param_set="ML-DSA-65")
    assert _rule_of(doc, "ML-DSA: constant time: cannot verify: the library does not "
                         "carry pq-verify's constant-time shim") == "PQV015"
