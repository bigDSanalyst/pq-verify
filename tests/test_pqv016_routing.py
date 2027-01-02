"""PQV016 SchemeConformanceFailure: where a scheme's conformance findings go.

A library whose output or verdict differs from the pinned vectors, Wycheproof,
CCTV or the standard was filed under PQV001, NttMismatch, by six report
builders (ML-KEM, FN-DSA, SLH-DSA, Classic McEliece, HQC and the harness
audit): a KEM that accepts an invalid key read as an NTT defect. PQV001 is
the NTT's own rule: its twiddles, its output and the CP round trips.

(a) PQV016 is declared, at error level.
(b) Each case below files one finding, of the rule and key it names, and
    nothing else; the builders' source names no rule the cases do not cover.
    Each finding comes from a stage that did not pass, but for two PQV000s
    that no stage files: HQC's, when no decoder entry point could be bound,
    and the harness audit's, when its run could not verify. The harness
    audit's branches: cannot verify (PQV000), containment (PQV011), any other
    stage (PQV016). It does not tell ML-DSA from other schemes, so an ML-DSA
    harness's stages are PQV016 too; filing them under PQV008, as
    --audit-dsa does, is deferred.
(c) A clean audit's SARIF has no results and declares no rules: no result
    without a ruleId, and no rule that nothing filed.
"""
import ast
import re
from pathlib import Path

import pytest

from pq_verify.harness_audit import not_made
from pq_verify.report import (RULES, finding_triples, to_json_fndsa_audit,
                              to_json_harness_audit, to_json_hqc_audit, to_json_kem,
                              to_json_mceliece_audit, to_json_slhdsa_audit, to_sarif)
from pq_verify.verdict import CANNOT_CHECK, FAIL, NOT_RUN, PASS
from tests.audit_results import as_audited

ROOT = Path(__file__).resolve().parent.parent
BUILDERS = ("to_json_kem", "to_json_fndsa_audit", "to_json_slhdsa_audit",
            "to_json_mceliece_audit", "to_json_hqc_audit", "to_json_harness_audit")
# the harness audit's findings are filed by a part it shares with the
# contained audit's builder
SHARED = {"_harness_document": "to_json_harness_audit"}


def _pairs(doc):
    """The report's (rule, key) pairs, one per finding: finding_triples raises
    on a finding that lacks its rule or its key."""
    _, rules, keys = finding_triples(doc["findings"], doc["finding_rules"],
                                     doc["finding_keys"])
    return list(zip(rules, keys))


def _totals(detail):
    return {"passed": sum(p for p, _ in detail.values()),
            "total": sum(t for _, t in detail.values())}


# A buffer the library wrote outside of: the bounds stage's own result.
_BOUNDS = {"calls": 10, "outside_total": 1,
           "outside": [{"function": "crypto_kem_enc", "argument": 2, "bytes": 32,
                        "where": "after"}]}


def kem(detail, cannot=(), **extra):
    result = as_audited(detail, cannot, symbols={}, keycheck={})
    result.update(extra)
    return to_json_kem(result, param_set="ML-KEM-768", library="build/libkem.so")


def fndsa(detail, cannot=(), **extra):
    return to_json_fndsa_audit(as_audited(detail, cannot, **extra),
                               param_set="FN-DSA-512", library="build/libfn.so")


def slhdsa(detail, **extra):
    return to_json_slhdsa_audit(as_audited(detail, **extra),
                                param_set="SLH-DSA-SHA2-128f", library="build/libslh.so")


def mceliece(detail, outcomes, **extra):
    return to_json_mceliece_audit(dict(_totals(detail), detail=detail, outcomes=outcomes,
                                       **extra),
                                  param_set="mceliece348864", library="build/libmc.so")


def hqc(detail, **extra):
    return to_json_hqc_audit(as_audited(detail, **extra),
                             param_set="HQC-1", library="build/libhqc.so")


def harness(detail, param_set="ML-KEM-768", cannot=(), **extra):
    return to_json_harness_audit(as_audited(detail, cannot, parameter_set=param_set, **extra))


# (builder, case, the report, the one (rule, key) it must file)
CASES = [
    # ML-KEM: every stage that compares the library with NIST, Wycheproof or
    # CCTV, and the bounds stage, is PQV016.
    ("to_json_kem", "kat stage", lambda: kem({"keyGen": (24, 25)}),
     ("PQV016", "stage:keyGen")),
    ("to_json_kem", "edge stage", lambda: kem({"edgeEk": (880, 883)}),
     ("PQV016", "stage:edgeEk")),
    ("to_json_kem", "accumulated", lambda: kem({"accumulated": (0, 1)},
                                               accumulated={"detail": "digest differs"}),
     ("PQV016", "stage:accumulated")),
    ("to_json_kem", "bounds", lambda: kem({"bounds": (0, 1)}, bounds=_BOUNDS),
     ("PQV016", "stage:bounds")),
    ("to_json_kem", "accepts an invalid key",
     lambda: kem({"ekCheck": (5, 10)}, keycheck={"ekCheck": {"accepted_invalid": 5}}),
     ("PQV016", "stage:ekCheck:accepted_invalid")),
    ("to_json_kem", "rejects a valid key",
     lambda: kem({"dkCheck": (9, 10)}, keycheck={"dkCheck": {"rejected_valid": 1}}),
     ("PQV016", "stage:dkCheck:rejected_valid")),
    ("to_json_kem", "stage not run", lambda: kem({"not_run:encaps": (0, 1)}),
     ("PQV000", "not_run:encaps")),
    ("to_json_kem", "constant time unavailable",
     lambda: kem({"ct:encaps": (0, 1)}, cannot={"ct:encaps"},
                 constant_time={"unavailable": "no valgrind"}),
     ("PQV015", "ct:encaps:unavailable")),
    ("to_json_kem", "memcheck leak",
     lambda: kem({"ct:encaps": (0, 1)}, constant_time={
         "stages": {"encaps": (0, 1)},
         "leaks": {"encaps": [{"kind": "branch", "function": "poly_tomsg"}]}}),
     ("PQV014", "ct:encaps:leak")),
    ("to_json_kem", "secret division",
     lambda: kem({"ct:decaps": (0, 1)}, constant_time={
         "stages": {"decaps": (0, 1)}, "division_check": {"checked": True},
         "leaks": {"decaps": [{"kind": "division", "function": "poly_compress",
                               "site": "poly_compress+0x40", "operand": "dividend",
                               "count": 3, "checked": 10}]}}),
     ("PQV013", "ct:decaps:division:poly_compress")),
    # FN-DSA (draft track)
    ("to_json_fndsa_audit", "stage", lambda: fndsa({"verify": (9, 10)}),
     ("PQV016", "stage:verify")),
    ("to_json_fndsa_audit", "the arithmetic's reference unconfirmed",
     lambda: fndsa({"verify": (9, 9), "fpr:cannot-verify": (0, 1)},
                   cannot={"fpr:cannot-verify"}, fpr={"reference": "they disagree"}),
     ("PQV000", "fpr:cannot-verify")),
    ("to_json_fndsa_audit", "stage not run",
     lambda: fndsa({"verify": (9, 9)}, required={"sampler"}),
     ("PQV000", "not_run:sampler")),
    ("to_json_fndsa_audit", "constant time unavailable",
     lambda: fndsa({"ct:sign": (0, 1)}, cannot={"ct:sign"},
                   constant_time={"unavailable": "no valgrind"}),
     ("PQV015", "ct:sign:unavailable")),
    ("to_json_fndsa_audit", "constant time cannot verify",
     lambda: fndsa({"ct:cannot-verify": (0, 1)}, cannot={"ct:cannot-verify"}, constant_time={
         "stages": {"cannot-verify": (0, 1)},
         "unjudged": [{"kind": "branch", "function": "ffSampling", "where": "",
                       "count": 1, "why": "no symbols"}]}),
     ("PQV000", "ct:cannot-verify")),
    ("to_json_fndsa_audit", "memcheck leak",
     lambda: fndsa({"ct:sign": (0, 1)}, constant_time={
         "stages": {"sign": (0, 1)},
         "leaks": [{"kind": "branch", "function": "ffSampling", "where": "sign.c:12",
                    "count": 2}]}),
     ("PQV014", "ct:sign:leak")),
    # SLH-DSA
    ("to_json_slhdsa_audit", "stage", lambda: slhdsa({"sigGen": (9, 10)}),
     ("PQV016", "stage:sigGen")),
    ("to_json_slhdsa_audit", "bounds", lambda: slhdsa({"bounds": (0, 1)}, bounds=_BOUNDS),
     ("PQV016", "stage:bounds")),
    ("to_json_slhdsa_audit", "stage not run", lambda: slhdsa({"not_run:sigVer": (0, 1)}),
     ("PQV000", "not_run:sigVer")),
    # Classic McEliece
    ("to_json_mceliece_audit", "stage",
     lambda: mceliece({"keygen": (0, 1)}, {"keygen": FAIL}),
     ("PQV016", "stage:keygen")),
    ("to_json_mceliece_audit", "constant time unavailable",
     lambda: mceliece({"keygen": (1, 1), "ct:encaps": (0, 1)},
                      {"keygen": PASS, "ct:encaps": CANNOT_CHECK},
                      constant_time={"unavailable": "no valgrind"}),
     ("PQV015", "ct:encaps:unavailable")),
    ("to_json_mceliece_audit", "memcheck leak",
     lambda: mceliece({"keygen": (1, 1), "ct:encaps": (0, 1)},
                      {"keygen": PASS, "ct:encaps": FAIL},
                      constant_time={"stages": {"encaps": (0, 1)},
                                     "leaks": {"encaps": [{"kind": "branch",
                                                           "function": "decrypt"}]}}),
     ("PQV014", "ct:encaps:leak")),
    ("to_json_mceliece_audit", "stage not run",
     lambda: mceliece({"keygen": (1, 1)}, {"keygen": PASS, "decaps": NOT_RUN}),
     ("PQV000", "not_run:decaps")),
    # HQC
    ("to_json_hqc_audit", "stage", lambda: hqc({"decode": (9, 10)}),
     ("PQV016", "stage:decode")),
    ("to_json_hqc_audit", "stage not run",
     lambda: hqc({"decode": (9, 9)}, required={"bounds"}),
     ("PQV000", "not_run:bounds")),
    ("to_json_hqc_audit", "no entry point",
     lambda: to_json_hqc_audit(None, param_set="HQC-1", library="build/libhqc.so"),
     ("PQV000", "cannot-verify")),
    # The harness audit: each branch of its routing.
    ("to_json_harness_audit", "stage", lambda: harness({"encaps": (24, 25)}),
     ("PQV016", "stage:encaps")),
    ("to_json_harness_audit", "ML-DSA stage (PQV008 deferred)",
     lambda: harness({"sigGenPure": (29, 30)}, param_set="ML-DSA-65"),
     ("PQV016", "stage:sigGenPure")),
    ("to_json_harness_audit", "containment", lambda: harness({"containment": (0, 1)}),
     ("PQV011", "stage:containment")),
    ("to_json_harness_audit", "stage not run", lambda: harness({"not_run:encaps": (0, 1)}),
     ("PQV000", "not_run:encaps")),
    ("to_json_harness_audit", "a vector without its dk",
     lambda: harness({"decaps": (9, 9), "decapsSkipped": (0, 1)}, cannot={"decapsSkipped"}),
     ("PQV000", "stage:decapsSkipped")),
    ("to_json_harness_audit", "cannot verify",
     lambda: to_json_harness_audit(not_made({"parameter_set": "ML-KEM-768"},
                                            "the harness never answered")),
     ("PQV000", "cannot-verify")),
]


# (a)

def test_a_pqv016_is_declared_at_error_level():
    assert RULES["PQV016"]["level"] == "error"
    assert RULES["PQV016"]["name"] == "SchemeConformanceFailure"


# (b)

@pytest.mark.parametrize("builder, case, make, expected", CASES,
                         ids=[f"{b}: {c}" for b, c, _, _ in CASES])
def test_b_each_case_files_exactly_its_rule(builder, case, make, expected):
    assert _pairs(make()) == [expected]


def test_b_the_cases_cover_every_rule_each_builder_names():
    """Every rule a builder's source names has a case above, and no case
    names a rule its builder cannot emit."""
    tree = ast.parse((ROOT / "pq_verify" / "report.py").read_text())
    named, shared = {}, set()
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in {*BUILDERS, *SHARED}:
            named.setdefault(SHARED.get(node.name, node.name), set()).update(
                n.value for n in ast.walk(node)
                if isinstance(n, ast.Constant) and isinstance(n.value, str)
                and re.fullmatch(r"PQV\d{3}", n.value))
            shared |= {node.name} & set(SHARED)
    assert shared == set(SHARED)
    assert set(named) == set(BUILDERS), sorted(set(BUILDERS) - set(named))
    covered = {}
    for builder, _, _, (rule, _) in CASES:
        covered.setdefault(builder, set()).add(rule)
    assert named == covered, {b: (sorted(named[b]), sorted(covered.get(b, ())))
                              for b in BUILDERS if named[b] != covered.get(b)}


# (c)

def _clean_kem():
    doc = kem({"keyGen": (25, 25), "encaps": (25, 25)})
    assert doc["findings"] == [], doc["findings"]
    return doc


def test_c_a_clean_audit_has_no_results_and_declares_no_rules():
    run = to_sarif([dict(_clean_kem(), target="build/libkem.so")])["runs"][0]
    assert run["results"] == []
    assert run["tool"]["driver"]["rules"] == []


def test_c_every_result_names_a_rule_the_run_declares():
    run = to_sarif([dict(kem({"keyGen": (24, 25)}), target="build/libkem.so"),
                    dict(_clean_kem(), target="build/other.so")])["runs"][0]
    declared = [r["id"] for r in run["tool"]["driver"]["rules"]]
    assert run["results"], "the failing audit filed nothing"
    assert all(r.get("ruleId") in declared for r in run["results"]), run["results"]
    assert sorted(declared) == sorted({r["ruleId"] for r in run["results"]})
