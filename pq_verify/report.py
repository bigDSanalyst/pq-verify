"""
pq_verify.report — machine-readable output.

Two formats:

  to_json(results)   native schema, stable, for programmatic use
  to_sarif(results)  SARIF 2.1.0, which GitHub Code Scanning and DefectDojo
                     import directly (AWS Security Hub needs it converted to
                     ASFF)

Why SARIF: a verifier that reports only to a terminal cannot become part of a
security workflow. SARIF is the format security platforms already read, so
findings surface as annotations in a pull request rather than as text someone
has to go and look at.
"""

import datetime
import hashlib
import json
import os
import pathlib
import re

from . import coverage as _coverage
from .verdict import (CANNOT_CHECK as _CANNOT_CHECK, NOT_RUN as _NOT_RUN, finalize,
                      never_ran as _never_ran)

SARIF_VERSION = "2.1.0"
SARIF_SCHEMA = ("https://raw.githubusercontent.com/oasis-tcs/sarif-spec/"
                "master/Schemata/sarif-schema-2.1.0.json")

# Rules the verifier can report. Kept explicit rather than generated so the
# descriptions stay accurate and reviewable.
RULES = {
    "PQV000": {
        "name": "CannotVerify",
        "short": "The run could not verify this — not a pass and not a failure",
        "full": ("Verification did not take place: the input was unreadable, "
                 "the response answered a different question set, or part of "
                 "the question set went unanswered. This is reported "
                 "separately from a verified failure so that an absent check "
                 "is never read as a passing one."),
        "level": "warning",
    },
    "PQV001": {
        "name": "NttMismatch",
        "short": "NTT output does not match the FIPS reference",
        "full": ("The number-theoretic transform produced output differing from an "
                 "independently computed FIPS 203/204 reference. An implementation "
                 "with this fault will not interoperate with conforming "
                 "implementations and will fail NIST ACVP validation."),
        "level": "error",
    },
    "PQV002": {
        "name": "FreivaldsFailure",
        "short": "Freivalds probabilistic check failed",
        "full": ("Verification of the linear map via r*y == (NTT^T r)*x failed. "
                 "The probability of a correct transform failing this check is "
                 "at most q^-k per polynomial, so failures indicate a real "
                 "arithmetic fault rather than sampling noise."),
        "level": "error",
    },
    "PQV003": {
        "name": "PrimitivityFailure",
        "short": "Root of unity has the wrong multiplicative order",
        "full": ("The twiddle factor does not satisfy the order required by the "
                 "scheme (ML-KEM: order n, incomplete transform; ML-DSA: order 2n, "
                 "complete transform). The transform cannot be correct."),
        "level": "error",
    },
    "PQV004": {
        "name": "KatFailure",
        "short": "Known-answer test failed against the independent reference",
        "full": ("The non-circular known-answer test failed. This test compares "
                 "against a reference derived from the FIPS specification, not "
                 "against the implementation itself, so it detects errors that "
                 "self-consistent testing cannot."),
        "level": "error",
    },
    "PQV006": {
        "name": "ResponseMismatch",
        "short": "Vendor-supplied answer differs from the pinned NIST value",
        "full": ("A test case in a prompt/response run produced a value that "
                 "does not match NIST's published answer byte for byte. The "
                 "implementation that produced this response does not compute "
                 "the standard correctly for that input."),
        "level": "error",
    },
    "PQV007": {
        "name": "HybridCompositionMismatch",
        "short": "Hybrid key agreement does not compose the way RFC 10024 pins it",
        "full": ("A hybrid transcript's components are not laid out as "
                 "RFC 10024 requires for the negotiated group: a wrong "
                 "length, a component at the wrong offset, an encapsulation "
                 "key that fails the FIPS 203 Section 7.2 check the RFC makes "
                 "a MUST, an invalid ECDHE point, or a shared secret whose "
                 "halves are in the wrong order. Both components can pass "
                 "every ACVP vector while this is wrong, because ACVP never "
                 "sees the concatenation."),
        "level": "error",
    },
    "PQV008": {
        "name": "SignatureConformanceFailure",
        "short": "ML-DSA library output or verdict differs from NIST, Wycheproof or FIPS 204",
        "full": ("Driven with NIST's ACVP ML-DSA vectors, Wycheproof's edge "
                 "cases and HashML-DSA signatures of its own, the library "
                 "produced a key or signature that differs "
                 "from the published one byte for byte, accepted a signature "
                 "that must be rejected (a forgery or a malleated encoding), "
                 "rejected a valid one, or drew randomness FIPS 204 does not "
                 "call for. A verifier that accepts a malleated signature "
                 "breaks strong unforgeability; one that rejects a valid one "
                 "breaks interoperability."),
        "level": "error",
    },
    "PQV009": {
        "name": "StatefulSignatureConformanceFailure",
        "short": "LMS/XMSS library output or verdict differs from the pinned vectors",
        "full": ("Driven through its pqv_hbs adapter with NIST's LMS vectors, the "
                 "pinned LMS/XMSS KATs, RFC 8554's test cases and signatures "
                 "malformed in one field, the library produced a key or signature "
                 "that differs from the vector, rejected a valid signature, or "
                 "accepted one that must be rejected. Accepting a malformed "
                 "signature is a forgery path."),
        "level": "error",
    },
    "PQV010": {
        "name": "SourceDefect",
        "short": "Undefined behaviour, an overflow or a wrong reduction in the C source",
        "full": ("Checked from the library's C source: CBMC found an input FIPS 203 "
                 "or 204 allows on which a checked function (an NTT, the NTT-domain "
                 "multiplication, a reduction) has undefined behaviour (an "
                 "out-of-bounds access, a signed overflow, an undefined shift), "
                 "stores a coefficient in a type it does not fit, or breaks its "
                 "output bound; or the exhaustive test found a wrong result of a "
                 "reduction or of ML-DSA's rounding, or a zeta that is not the "
                 "standard's. Each is a defect for some input, found by checking "
                 "every input, not by sampling."),
        "level": "error",
    },
    "PQV011": {
        "name": "ContainmentViolation",
        "short": "The library did what the contained worker's filter forbids, or left a process behind",
        "full": ("Run in pq-verify's contained worker (--audit-contained), the library "
                 "made a system call on the worker's seccomp deny-list (starting a "
                 "process, exec, a socket, opening a file for writing or changing "
                 "one, signalling or tracing another process) and the kernel stopped "
                 "it; or a process it had started was still there when the audit "
                 "ended. Computing a KEM calls for neither."),
        "level": "error",
    },
    "PQV005": {
        "name": "BoundaryVectorFailure",
        "short": "Boundary/edge-case vector failed",
        "full": ("An edge-case input (zero polynomial, maximum coefficients, "
                 "single-coefficient impulse) produced incorrect output."),
        "level": "warning",
    },
    "PQV012": {
        "name": "SecretPathDivision",
        "short": "An integer division is reachable from a secret-input entry point",
        "full": ("Static call-graph reachability (objdump) from the audited "
                 "secret-input entry points -- Encaps and Decaps for a KEM, Sign "
                 "for a signature -- reaches a function that contains an integer "
                 "division. Division latency is operand-dependent on many cores, "
                 "which is how KyberSlash leaked the key, and Valgrind memcheck "
                 "cannot see instruction timing, so this is a review pointer, not "
                 "a verdict: the division may be on public data and harmless. "
                 "Calls made through a function pointer are not resolved, so a "
                 "division reported reachable is reachable, but one not reported "
                 "may still be reached at run time."),
        "level": "note",
    },
    "PQV013": {
        "name": "SecretDivisionOperand",
        "short": "A hardware division took a secret operand at run time",
        "full": ("While the library ran on marked secrets under Valgrind memcheck, "
                 "the dividend or divisor of an integer division instruction carried "
                 "secret bits: memcheck's shadow registers (or, for a divisor in "
                 "memory, the shadow bits of those bytes), read through vgdb at the "
                 "instruction. Division latency depends on its operands on many "
                 "processors, which is how KyberSlash leaked the key. x86-64 only, "
                 "and the latency itself is not measured: whether the division "
                 "leaks on a given processor depends on that processor."),
        "level": "error",
    },
    "PQV014": {
        "name": "MemcheckTaintLeak",
        "short": "Secret-dependent branch or memory address under Valgrind memcheck",
        "full": ("While the library ran under Valgrind memcheck with its secret "
                 "inputs marked undefined, memcheck reported a conditional branch, "
                 "or a memory address, that depends on secret bits. Either can leak "
                 "the secret through timing or the cache; the Clangover class, a "
                 "branch on a secret bit that a compiler introduced, is one. A "
                 "report at a site the scheme takes by design, where the audit "
                 "names such sites, is listed and not reported here. memcheck sees "
                 "only the code that ran, on the inputs it was given, in this "
                 "binary. It does not measure time, and an instruction whose "
                 "latency depends on a secret operand, such as a division "
                 "(PQV013), is neither a branch nor an address."),
        "level": "error",
    },
    "PQV015": {
        "name": "VerificationUnavailable",
        "short": "A check the run was asked for did not run",
        "full": ("The run was asked for this check and could not make it: "
                 "its tools missing, its driver or its own self-test "
                 "failing, a run that did not finish in time, or a library "
                 "that does not offer what the check needs. The finding's "
                 "text says why. It is not a pass, and not a finding about "
                 "the library's behaviour; it is error level so that a check "
                 "that did not run is never read as one that passed. "
                 "pq-verify files here the constant-time check "
                 "(--constant-time) of --audit-kem, --audit-dsa, --audit-fndsa "
                 "and --audit-mceliece when it could not run for the library. "
                 "A part of that check that could not be judged, like any "
                 "other check that could not verify, is PQV000."),
        "level": "error",
    },
    "PQV016": {
        "name": "SchemeConformanceFailure",
        "short": ("A library's output or verdict differs from its scheme's standard "
                  "or the pinned vectors"),
        "full": ("The library did not do what its scheme requires: an output "
                 "differs from the pinned vectors (NIST's, Wycheproof's, CCTV's "
                 "or a reference's known answers), it accepted a key or a "
                 "signature the standard refuses or refused one it accepts, or "
                 "it wrote outside a buffer of the size the standard gives. "
                 "pq-verify files here the failing stages of --audit-kem, "
                 "--audit-slhdsa, --audit-fndsa (draft), --audit-mceliece and "
                 "--audit-hqc, and every failing stage of a harness or contained "
                 "audit but containment (PQV011), ML-DSA's included. --audit-dsa "
                 "files ML-DSA's under PQV008, and --audit-hbs LMS/XMSS's under "
                 "PQV009. PQV001 is the NTT's own rule."),
        "level": "error",
    },
}

# Routing: a finding carries its rule and its key. Each emitter names both at
# the moment it formats the text, add_finding appends the three in lockstep,
# and finding_triples checks them wherever a report is assembled.
#
# The key says what a finding is about -- a stage, a test case, a check, a
# function -- and nothing it measured: no count, no byte offset, no line
# number. SARIF's fingerprint is built from it (to_sarif), so two findings
# that are not the same differ in it, and a finding that stays the same keeps
# it from run to run while its numbers change.
#
# Findings used to be routed by their text: a table of substrings, first
# match wins, PQV001 when none matched. Its order was load-bearing ("LMS
# malformed" holds "malformed"; an ML-DSA memcheck report begins "ML-DSA:"),
# words a finding quotes from elsewhere -- a library's function name, a
# vector's case, a reason -- could change its rule, and a new kind of
# finding fell to PQV001 unnoticed. A report builder knows the kind when it
# writes the words; the rule now travels with them.


def add_finding(findings, finding_rules, finding_keys, rule, key, text):
    """Append a finding, its rule and its key in lockstep. An unknown rule
    raises: a rule the registry above does not define is a pq-verify defect,
    not a finding about the library. So does a key that is not a non-empty
    string."""
    if rule not in RULES:
        raise ValueError(f"add_finding: {rule!r} is not a rule in RULES")
    if not isinstance(key, str) or not key:
        raise ValueError(f"add_finding: a finding's key must be a non-empty string, "
                         f"not {key!r}")
    findings.append(text)
    finding_rules.append(rule)
    finding_keys.append(key)


def finding_pairs(findings, finding_rules):
    """The two findings arrays a report carries, checked: one rule per
    finding, every rule in RULES. A caller that has one without the other --
    a builder copying a result's findings but not its rules -- fails here,
    loudly, rather than emitting a report whose SARIF ruleIds would have to
    be guessed from the text."""
    if len(findings) != len(finding_rules):
        raise ValueError(f"{len(findings)} finding(s) carry "
                         f"{len(finding_rules)} rule(s)")
    for rule in finding_rules:
        if rule not in RULES:
            raise ValueError(f"a finding carries {rule!r}, which is not in RULES")
    return findings, finding_rules


def finding_triples(findings, finding_rules, finding_keys):
    """The three findings arrays a report carries, checked: one rule and one
    key per finding (finding_pairs, and a non-empty string key for each). A
    builder that copies a result's findings without their keys fails here
    rather than emitting SARIF whose fingerprints would have to be made up."""
    findings, finding_rules = finding_pairs(findings, finding_rules)
    if len(finding_keys) != len(findings):
        raise ValueError(f"{len(findings)} finding(s) carry {len(finding_keys)} key(s)")
    for key in finding_keys:
        if not isinstance(key, str) or not key:
            raise ValueError(f"a finding carries the key {key!r}, which is not a "
                             f"non-empty string")
    return findings, finding_rules, finding_keys


# What this tool does not observe, stated as a field rather than left for the
# reader to infer. Functional conformance and side-channel behaviour are
# independent: KyberSlash and Clangover were byte-exact correct against every
# vector and still leaked the key through timing. A report that is silent
# about this invites "verified" to be read as "safe to deploy".
SIDE_CHANNEL = {
    "measured": False,
    "summary": ("not measured — execution time, power and electromagnetic "
                "behaviour were not observed"),
    "detail": ("pq-verify compares values against NIST's published answers. "
               "It does not execute the implementation under measurement and "
               "cannot detect a timing-dependent, cache-dependent or "
               "power-dependent implementation that computes the correct "
               "result. Establishing that requires leakage assessment against "
               "the deployed binary on the deployed hardware."),
}


def side_channel_scope():
    """The scope declaration carried by every report. Copied, not shared."""
    return dict(SIDE_CHANNEL)


def sarif_notes_for_ct(ct):
    """Note-level SARIF descriptors (PQV012) for the integer divisions a
    constant-time result found reachable from the secret-input entry points.
    A review pointer, not a finding: these never enter the findings count or
    change the verdict. Empty unless reachability was computed and non-empty."""
    from .reach import incomplete_reason
    r = (ct or {}).get("division_reachability")
    if not r or not r.get("reachable_divisions"):
        return []
    why = incomplete_reason(r)
    bound = f" (lower bound: {why}, so others may be reachable too)" if why else ""
    return [{"rule": "PQV012", "fn": fn,
             "text": (f"integer division reachable from the secret-input path in "
                      f"{fn}{bound} -- weigh its operands for timing; pq-verify "
                      f"does not measure instruction timing")}
            for fn in sorted(r["reachable_divisions"])]


def artifact_bound(path):
    """Binding for a run that loaded a file: `artifact: sha256 <hex>`."""
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    digest = h.hexdigest()
    return {"bound": True, "sha256": digest, "path": os.path.abspath(path),
            "summary": f"sha256 {digest}",
            "detail": "The audited computation was performed by this file."}


def artifact_unbound(reason):
    """Binding for a run that loaded no file: `artifact: none — <reason>`."""
    return {"bound": False, "sha256": None, "path": None,
            "summary": f"none — {reason}",
            "detail": ("No binary was loaded, so the result is not bound to "
                       "any artifact.")}


SCHEMA_VERSION = "1.3"


def tool():
    """The pq-verify that wrote a report. A result is evidence about the
    version that produced it; without this a report from an old release and
    one from the current release read the same."""
    from . import __version__
    return {"name": "pq-verify", "version": __version__}


def to_json(results, extra=None, artifact=None):
    """Native schema — stable, versioned, safe to parse.

    `artifact` states the binding: what file, if any, produced the audited
    computation. It is a field rather than a caveat so a reader can see what
    was bound and what was not, the same way the coverage counts are data.
    """
    passed = sum(r.get("passed", 0) for r in results)
    total = sum(r.get("total", 0) for r in results)
    findings = sum(len(r.get("findings", [])) for r in results)
    doc = {
        "schema": "pq-verify/scan-result",
        "schema_version": SCHEMA_VERSION,
        "tool": tool(),
        "timestamp": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "summary": {
            "targets": len(results),
            "checks_passed": passed,
            "checks_total": total,
            "findings": findings,
            # Every counted check passed, not only "no finding was written":
            # a scan whose failing check named nothing used to verify here,
            # and --audit-so's exit code reads this.
            "verified": findings == 0 and total > 0 and passed == total,
        },
        "targets": [
            {
                "name": r.get("name"),
                "checks_passed": r.get("passed"),
                "checks_total": r.get("total"),
                "findings": r.get("findings", []),
                "finding_rules": finding_triples(
                    r.get("findings", []), r.get("finding_rules", []),
                    r.get("finding_keys", []))[1],
                "finding_keys": r.get("finding_keys", []),
                "kat": r.get("kat"),
            }
            for r in results
        ],
        "side_channel": side_channel_scope(),
    }
    if artifact is not None:
        doc["artifact"] = artifact
    if extra:
        doc.update(extra)
    return doc


def to_json_response(result):
    """Native schema for a prompt/response run (pq_verify.response)."""
    doc = {
        "schema": "pq-verify/response-result",
        "schema_version": SCHEMA_VERSION,
        "tool": tool(),
        "timestamp": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "parameter_set": result.get("parameter_set"),
        "status": result.get("status"),
        "verified": result.get("verified", False),
        "artifact": result.get("artifact") or artifact_unbound(
            "vendor-supplied response"),
        "side_channel": side_channel_scope(),
        "prompt": {
            "prompt_id": result.get("prompt_id"),
            "response_prompt_id": result.get("response_prompt_id"),
            "binding": result.get("prompt_binding"),
            "vector_source": result.get("vector_source"),
        },
        "response": {
            "file": result.get("response_file"),
            "sha256": result.get("response_sha256"),
            "implementation": result.get("implementation"),
        },
        "coverage": {
            "questions": result.get("questions", 0),
            "answered": result.get("answered", 0),
            "unanswered": result.get("unanswered", 0),
            "unknown": result.get("unknown", []),
            # groups the pinned bundle has that the vectors read lacked, so
            # the prompt never asked them (pq_verify.coverage)
            "not_asked": result.get("not_asked", []),
        },
        "summary": {
            "checks_passed": result.get("passed", 0),
            "checks_total": result.get("total", 0),
            "malformed": result.get("malformed", 0),
            "findings": len(result.get("findings", [])),
        },
        "groups": {k: {"passed": v[0], "answered": v[1], "total": v[2]}
                   for k, v in (result.get("detail") or {}).items()},
        "findings": result.get("findings", []),
        "finding_rules": finding_triples(
            result.get("findings", []), result.get("finding_rules", []),
            result.get("finding_keys", []))[1],
        "finding_keys": result.get("finding_keys", []),
    }
    return doc


def _not_run_stages(result):
    """_scope's not_run arguments: the stages no vector reached, and the checks
    that could not be made. A run that could not be confirmed as a whole
    (harness_audit.RUN) left no check out."""
    from .harness_audit import RUN
    outcomes = result.get("outcomes")
    got = [o for s, o in outcomes.items() if s != RUN] if isinstance(outcomes, dict) else []
    kinds = [(got.count(o), why) for o, why in (
        (_NOT_RUN, "stage(s) no vector reached"),
        (_CANNOT_CHECK, "check(s) that could not be made")) if o in got]
    if not kinds:
        return {}
    return {"not_run": sum(n for n, _ in kinds),
            "not_run_why": kinds[0][1] if len(kinds) == 1 else
            ", ".join(f"{n} {why}" for n, why in kinds)}


def _finalize_audit(doc, result, scheme, findings=False):
    """An audit's report, given its verdict: the last thing its builder does,
    with every stage, count and finding in place.

    The status and `verified` come from the outcome of each stage, which the
    audit's result carries, through pq_verify.verdict.finalize; the result's
    own status is not taken, only held to the same answer. A result without
    outcomes, with one that is not an outcome, or with another status than
    its outcomes give is a pq-verify defect: CANNOT VERIFY, saying which.
    `findings`: there are findings outside the stages. Every audit's builder
    in tests/test_pqverify.py's _FINALIZED ends here."""
    def add(key, text):
        add_finding(doc["findings"], doc["finding_rules"], doc["finding_keys"], "PQV000",
                    key, f"cannot verify: {text}")
        doc["summary"]["findings"] = len(doc["findings"])
    outcomes = result.get("outcomes")
    if not isinstance(outcomes, dict):
        add("outcomes:missing", "the audit's result carries no stage outcomes")
        return finalize(doc, {}, findings, said=result)
    for s in _never_ran(outcomes):
        add(f"not_run:{s}", f"{scheme}: stage {s} was not run, so it was not checked")
    try:
        return finalize(doc, outcomes, findings, said=result)
    except ValueError as exc:            # an outcome that is not one
        add("outcomes:invalid", str(exc))
        return finalize(doc, {}, findings, said=result)


def _scope(checked, not_applicable=0, not_run=0, na_why=None,
           not_run_why="sampled or over budget", stopped=False):
    """What a verdict covers, as data.

    VERIFIED says every check that ran passed. It does not say how many did
    not run: a library can declare a parameter set unsupported (its adapter
    decides that), and signing is sampled within a budget by default. Without
    this field a VERIFIED over one parameter set and a VERIFIED over all of
    them read the same. --require-full-coverage fails on a partial scope.
    `stopped`: the run ended before it had asked everything, so what it found
    first is all it checked.
    """
    complete = checked > 0 and not not_applicable and not not_run and not stopped
    bits = ["the run stopped before the rest"] if stopped and checked else []
    if not_applicable:
        bits.append(f"{not_applicable} not applicable"
                    + (f" ({na_why})" if na_why else ""))
    if not_run:
        bits.append(f"{not_run} not run ({not_run_why})")
    return {"complete": complete, "checked": checked,
            "not_applicable": not_applicable, "not_run": not_run,
            "statement": ("full: every case pq-verify has for this target ran"
                          if complete else
                          f"partial: {checked} checked; " + "; ".join(bits)
                          if bits else "nothing checked")}


def _envelope(schema, artifact, reason="no binary was loaded"):
    """Common head of every native report: what it is, which pq-verify wrote
    it, when, and what it binds to."""
    return {
        "schema": schema,
        "schema_version": SCHEMA_VERSION,
        "tool": tool(),
        "timestamp": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "artifact": artifact if artifact is not None else artifact_unbound(reason),
        "side_channel": side_channel_scope(),
    }


def to_json_kem(result, artifact=None, param_set=None, library=None,
                reason=None):
    """Native schema for pqverify_audit_kem.

    `result` is None when the library exposed no derandomised entry points:
    that is CANNOT VERIFY, not a failure, and the artifact stays bound because
    the file was still read.
    """
    doc = _envelope("pq-verify/kem-audit-result", artifact)
    doc["parameter_set"] = param_set
    doc["library"] = library or (result or {}).get("library")
    # Placeholders that keep the fields' order: the verdict is set last, by
    # _finalize_audit, from the stages' outcomes the audit reports.
    doc["status"], doc["verified"] = "CANNOT VERIFY", False
    if result is None:
        doc["summary"] = {"checks_passed": 0, "checks_total": 0, "findings": 1}
        doc["stages"] = {}
        doc["symbols"] = {}
        doc["findings"], doc["finding_rules"], doc["finding_keys"] = (["cannot verify: " + (
            reason or "the library exposes no derandomised keygen/encaps entry "
                     "points, so NIST's seeded vectors cannot be driven "
                     "through it")], ["PQV000"], ["cannot-verify"])
        return finalize(doc, {})
    doc["symbols"] = result.get("symbols", {})
    doc["summary"] = {"checks_passed": result.get("passed", 0),
                      "checks_total": result.get("total", 0), "findings": 0}
    if result.get("accumulated"):
        doc["accumulated"] = result["accumulated"]
    if result.get("constant_time"):
        doc["constant_time"] = result["constant_time"]
        ct = result["constant_time"]
        if "unavailable" not in ct:
            doc["side_channel"]["constant_time_checked"] = {
                "operations": sorted(ct["stages"]), "tool": ct.get("tool"),
                "scope": (("secret-dependent branches and memory addresses in this "
                           "binary, by Valgrind memcheck taint, and the operands of "
                           "every integer division executed while secrets were live "
                           "(x86-64, shadow registers through vgdb); not instruction "
                           "timing itself, power, EM or microarchitecture, and not "
                           "key generation")
                          if (ct.get("division_check") or {}).get("checked") else
                          ("secret-dependent branches and memory addresses in this "
                           "binary, by Valgrind memcheck taint; not instruction "
                           "timing (division), power, EM or microarchitecture, "
                           "and not key generation")),
                # False when an operation leaked, whatever else could not be
                # checked. Unknown, not false, when none leaked and a run did
                # not finish: a stage that failed for that reason is not a leak.
                "leak_free": (False if any((ct.get("leaks") or {}).values()) else
                              None if ct.get("failed") else
                              all(p == t for p, t in ct["stages"].values()))}
    doc["stages"] = {k: {"passed": v[0], "total": v[1]}
                     for k, v in (result.get("detail") or {}).items()}
    if result.get("bounds"):
        doc["bounds"] = result["bounds"]
    if result.get("decaps_not_run"):
        doc["decaps_not_run"] = result["decaps_not_run"]
    keycheck = result.get("keycheck") or {}
    doc["keycheck"] = keycheck
    # Every finding names its rule. Where the library differs from what
    # ML-KEM requires -- NIST's stages, the Wycheproof/CCTV edge cases, the
    # accumulated vectors, the key checks, the bounds stage -- it is PQV016,
    # SchemeConformanceFailure; PQV001 is the NTT's own rule. A constant-time
    # check that could not run is PQV015, a division on a secret PQV013, any
    # other secret dependence PQV014, and a stage nothing checked PQV000.
    findings, finding_rules, finding_keys = [], [], []
    edge = result.get("edge") or {}
    if edge:
        doc["edge"] = {"vectors": edge.get("vectors"),
                       "not_applicable": edge.get("not_applicable", 0),
                       "failures": edge.get("failures", [])}
    _edge_msg = {
        "edgeValid": lambda p, t: (f"stage edgeValid: {p}/{t} Wycheproof/CCTV edge-case "
                                   f"vectors reproduced byte-for-byte"),
        "edgeEk": lambda p, t: (f"stage edgeEk: accepted {t - p} of {t} invalid "
                                f"encapsulation keys (Wycheproof/CCTV, FIPS 203 §7.2)"),
        "edgeDk": lambda p, t: (f"stage edgeDk: accepted {t - p} of {t} invalid "
                                f"decapsulation keys (Wycheproof, FIPS 203 §7.3)"),
    }
    for k, v in (result.get("detail") or {}).items():
        if v[0] == v[1]:
            continue
        if k in _edge_msg:
            add_finding(findings, finding_rules, finding_keys, "PQV016", f"stage:{k}",
                        _edge_msg[k](v[0], v[1]))
            continue
        if k == "accumulated":
            add_finding(findings, finding_rules, finding_keys, "PQV016", "stage:accumulated",
                        "stage accumulated: "
                        + (result.get("accumulated") or {}).get(
                            "detail", "CCTV accumulated vectors did not match"))
            continue
        if k.startswith("ct:"):
            ct = result.get("constant_time") or {}
            if "unavailable" in ct:
                add_finding(findings, finding_rules, finding_keys, "PQV015", f"{k}:unavailable",
                            f"constant time: requested but could not run ({ct['unavailable']})")
            elif k[3:] in (ct.get("failed") or {}):
                add_finding(findings, finding_rules, finding_keys, "PQV000", f"{k}:failed",
                            f"stage {k}: cannot verify: {ct['failed'][k[3:]]}")
            else:
                op_leaks = (ct.get("leaks") or {}).get(k[3:], [])
                divs = [l for l in op_leaks if l.get("site")]
                rest = [l for l in op_leaks if not l.get("site")]
                if rest or not divs:
                    where = "; ".join(f"{l['kind']} in {l['function']}" for l in rest)
                    add_finding(findings, finding_rules, finding_keys, "PQV014", f"{k}:leak",
                                f"stage {k}: secret-dependent behaviour under Valgrind "
                                f"memcheck: {where}")
                for l in divs:          # one finding per division, each PQV013
                    # keyed by its function: its site, fn+offset, moves when
                    # the function is rebuilt
                    add_finding(findings, finding_rules, finding_keys, "PQV013",
                                f"{k}:division:{l['function']}",
                                f"stage {k}: secret-dependent division at {l['site']}: its "
                                f"{l['operand']} carried secret bits in {l['count']} of the "
                                f"{l['checked']} executions checked while secrets were live")
            continue
        if k == "bounds":
            from .bounds import finding as _bounds_finding
            add_finding(findings, finding_rules, finding_keys, "PQV016", "stage:bounds",
                        _bounds_finding(result["bounds"]))
            continue
        if k.startswith("not_run:"):
            add_finding(findings, finding_rules, finding_keys, "PQV000", k,
                        f"stage {k[8:]}: no NIST vector ran, so it was not checked")
            continue
        if k == "decapsSkipped":
            add_finding(findings, finding_rules, finding_keys, "PQV000", "stage:decapsSkipped",
                        f"stage decaps: {v[1]} vector(s) lack dk, c or k and were "
                        f"not run, so they were not checked")
            continue
        m = keycheck.get(k)
        if m is None:
            add_finding(findings, finding_rules, finding_keys, "PQV016", f"stage:{k}",
                        f"stage {k}: {v[0]}/{v[1]} match NIST byte-for-byte")
            continue
        sec = "7.2" if k == "ekCheck" else "7.3"
        if m.get("accepted_invalid"):
            add_finding(findings, finding_rules, finding_keys, "PQV016",
                        f"stage:{k}:accepted_invalid",
                        f"stage {k}: accepted {m['accepted_invalid']} key(s) NIST marks "
                        f"invalid (FIPS 203 §{sec}); this API does not perform the "
                        f"input check, so every caller must")
        if m.get("rejected_valid"):
            add_finding(findings, finding_rules, finding_keys, "PQV016",
                        f"stage:{k}:rejected_valid",
                        f"stage {k}: rejected {m['rejected_valid']} key(s) NIST marks valid")
    doc["findings"], doc["finding_rules"], doc["finding_keys"] = finding_triples(
        findings, finding_rules, finding_keys)
    doc["summary"]["findings"] = len(findings)
    return _finalize_audit(doc, result, "ML-KEM")


def to_json_dsa(result, artifact=None, param_set=None, library=None, reason=None):
    """Native schema for pqverify_audit_dsa.

    Stages the library has no entry point for are reported under
    `not_applicable` with the reason, and are never counted as passed: a
    library that exposes only pure ML-DSA is VERIFIED for what it exposes,
    and the report says what that leaves out.
    """
    doc = _envelope("pq-verify/dsa-audit-result", artifact)
    doc["parameter_set"] = param_set
    doc["library"] = library or (result or {}).get("library")
    # Placeholders that keep the fields' order: the verdict is set last, by
    # _finalize_audit, from the stages' outcomes the audit reports.
    if result is None:
        doc.update(status="CANNOT VERIFY", verified=False, stages={}, symbols={},
                   not_applicable={},
                   summary={"checks_passed": 0, "checks_total": 0, "findings": 1},
                   findings=["cannot verify: " + (
                       reason or "no ML-DSA entry point could be bound unambiguously")],
                   finding_rules=["PQV000"], finding_keys=["cannot-verify"])
        return finalize(doc, {})
    doc["verified"], doc["status"] = False, "CANNOT VERIFY"
    p, t = result.get("passed", 0), result.get("total", 0)
    ct = result.get("constant_time")
    if ct:
        doc["constant_time"] = ct
        if "cannot_verify" not in ct and "unavailable" not in ct:
            doc["side_channel"]["constant_time_checked"] = {
                "operations": sorted(ct["stages"]), "tool": ct.get("tool"),
                "policy": ct.get("policy"),
                "scope": ("secret-dependent branches and memory addresses in this "
                          "binary, by Valgrind memcheck taint, and every "
                          "declassification judged by the implementation's site "
                          "table (CONSTANT-TIME.md); not instruction timing "
                          "(division), intermediate values, power, EM or "
                          "microarchitecture"),
                "leak_free": all(p == t for p, t in ct["stages"].values())}
    doc["calling_convention"] = result.get("abi")
    doc["randomness_harness"] = bool(result.get("harness"))
    doc["symbols"] = result.get("symbols", {})
    doc["stages"] = {k: {"passed": v[0], "total": v[1],
                         "via": (result.get("via") or {}).get(k)}
                     for k, v in (result.get("detail") or {}).items()}
    doc["not_applicable"] = {k: {"count": v[0], "reason": v[1]}
                             for k, v in (result.get("not_applicable") or {}).items()}
    edge = result.get("edge") or {}
    if edge:
        doc["edge"] = {"vectors": edge.get("vectors"),
                       "not_applicable": edge.get("not_applicable", 0),
                       "failures": edge.get("failures", [])}
    if result.get("bounds"):
        doc["bounds"] = result["bounds"]
    findings, finding_rules, finding_keys = [], [], []
    acvp_fail = result.get("failures") or []
    edge_fail = edge.get("failures") or []
    for k, v in (result.get("detail") or {}).items():
        if k == "accumulated" and v[0] != v[1]:
            add_finding(findings, finding_rules, finding_keys, "PQV008", "stage:accumulated",
                        "ML-DSA: stage accumulated: "
                        + (result.get("accumulated") or {})
                        .get("detail", "CCTV accumulated vectors did not match"))
            continue
        if k == "bounds":
            from .bounds import finding as _bounds_finding
            add_finding(findings, finding_rules, finding_keys, "PQV008", "stage:bounds",
                        "ML-DSA: " + _bounds_finding(result["bounds"]))
            continue
        if k.startswith(_coverage.NOT_RUN):
            add_finding(findings, finding_rules, finding_keys, "PQV000", k,
                        "ML-DSA: " + _coverage.finding(k[len(_coverage.NOT_RUN):]))
            continue
        if k.startswith("ct:") and v[0] != v[1]:
            ct = ct or {}
            # Both rows were PQV008 when findings were routed by text,
            # through their "ML-DSA:" prefix. A constant-time check that was
            # asked for and did not run is PQV015.
            if "cannot_verify" in ct:
                add_finding(findings, finding_rules, finding_keys, "PQV015", f"{k}:cannot_verify",
                            f"ML-DSA: constant time: cannot verify: {ct['cannot_verify']}")
            elif "unavailable" in ct:
                add_finding(findings, finding_rules, finding_keys, "PQV015", f"{k}:unavailable",
                            f"ML-DSA: constant time: requested but could not run "
                            f"({ct['unavailable']})")
            else:
                op = k[3:]
                leaks = "; ".join(f"{lk['kind']} in {lk['function']}"
                                  for lk in (ct.get("leaks") or {}).get(op, []))
                pol = (ct.get("findings") or {}).get(op, [])
                parts = []
                if leaks:
                    parts.append(f"memcheck: {leaks}")
                if pol:
                    parts.append(f"declassification policy: {pol[0]}"
                                 + (f" (and {len(pol) - 1} more)" if len(pol) > 1 else ""))
                # a memcheck report makes it the leak rule, PQV014; the
                # declassification policy's findings alone are ML-DSA's
                # conformance rule, PQV008 (CONSTANT-TIME.md)
                add_finding(findings, finding_rules, finding_keys, "PQV014" if leaks else "PQV008",
                            f"{k}:leak", f"ML-DSA: stage {k}: " + "; ".join(parts))
            continue
        if v[0] != v[1]:
            what = ("Wycheproof edge cases handled as specified" if k.startswith("edge:")
                    else "pre-hash round trips verify" if k == "preHashVerify"
                    else "signatures from its own randomness verify" if k == "roundTrip"
                    else "signatures of NIST's verify" if k == "sigGenVerify"
                    else "verdicts match NIST" if k.startswith("sigVer")
                    else "outputs match NIST byte-for-byte")
            if k.startswith("edge:"):
                first = next((f for f in edge_fail if f["stage"] == k[5:]), None)
                where = (f"; first: {first['case']} {first['flags']}: {first['detail']}"
                         if first else "")
            else:
                first = next((f for f in acvp_fail if f["stage"] == k), None)
                where = ("" if first is None else
                         f"; first: {first['case']}: {first['detail']}" if "case" in first
                         else f"; first: NIST tcId {first['tcId']}: {first['detail']}")
            add_finding(findings, finding_rules, finding_keys, "PQV008", f"stage:{k}",
                        f"ML-DSA: stage {k}: {v[0]}/{v[1]} {what}{where}")
    # A randomness finding's key is the operation that overdrew, which the
    # audit records beside the text; for a result without them, it is the
    # text's own first word, "keypair: drew 40 random byte(s), ...".
    rng = list(result.get("rng") or [])
    rng_keys = list(result.get("rng_keys") or [])
    if len(rng_keys) != len(rng):
        rng_keys = [r.split(":", 1)[0] for r in rng]
    for r, what in zip(rng, rng_keys):
        add_finding(findings, finding_rules, finding_keys, "PQV008",
                    f"randomness:{what}", f"ML-DSA: randomness: {r}")
    if result.get("accumulated"):
        doc["accumulated"] = result["accumulated"]
    doc["failures"] = result.get("failures", [])
    doc["findings"], doc["finding_rules"], doc["finding_keys"] = finding_triples(
        findings, finding_rules, finding_keys)
    doc["summary"] = {"checks_passed": p, "checks_total": t,
                      "not_applicable": result.get("not_applicable_total", 0),
                      "findings": len(findings)}
    doc["scope"] = _scope(t, result.get("not_applicable_total", 0),
                          na_why="no entry point of this build can be given them",
                          **_not_run_stages(result))
    # The randomness checks are outside the stages: a finding there is one,
    # whatever the stages say.
    return _finalize_audit(doc, result, "ML-DSA", findings=bool(rng))


def to_json_hbs(result):
    """Native schema for pqverify_hbs (LMS/HSS, XMSS/XMSS^MT, non-NIST
    vectors). Cases over the key-generation budget are listed under
    `not_run` and never counted as passed."""
    doc = _envelope("pq-verify/hbs-result", None,
                    reason="reference conformance, no vendor binary loaded")
    p, t = result.get("passed", 0), result.get("total", 0)
    doc["verified"] = bool(result.get("verified"))
    doc["status"] = "VERIFIED" if doc["verified"] else (
        "FINDINGS PRESENT" if t else "CANNOT VERIFY")
    doc["vectors"] = result.get("vectors")
    doc["reference"] = result.get("reference")
    doc["budget"] = result.get("budget")
    doc["groups"] = {k: {"passed": v[0], "total": v[1]}
                     for k, v in (result.get("detail") or {}).items()}
    doc["not_run"] = {k: {"count": v[0], "reason": v[1]}
                      for k, v in (result.get("not_run") or {}).items()}
    doc["failures"] = result.get("failures", [])
    doc["summary"] = {"checks_passed": p, "checks_total": t,
                      "not_run": result.get("not_run_total", 0),
                      "findings": 0 if p == t else t - p}
    return doc


def to_json_fndsa(result):
    """Native schema for pqverify_fndsa: FN-DSA verification on the draft
    track. `track` and `standard` say so in every report; a VERIFIED here is
    against Falcon round 3, never against a final FIPS 206."""
    doc = _envelope("pq-verify/fndsa-result", None,
                    reason="reference conformance, no vendor binary loaded")
    p, t = result.get("passed", 0), result.get("total", 0)
    doc["track"] = "draft"
    doc["standard"] = result.get("standard", "FIPS 206 (draft)")
    doc["verified"] = bool(result.get("verified"))
    doc["status"] = "VERIFIED" if doc["verified"] else (
        "FINDINGS PRESENT" if t else "CANNOT VERIFY")
    doc["vectors"] = result.get("vectors")
    doc["reference"] = result.get("reference")
    doc["native_engine"] = bool(result.get("native_engine"))
    doc["groups"] = {k: {"passed": v[0], "total": v[1]}
                     for k, v in (result.get("detail") or {}).items()}
    doc["failures"] = result.get("failures", [])
    doc["summary"] = {"checks_passed": p, "checks_total": t,
                      "findings": 0 if p == t else t - p}
    return doc


def to_json_fndsa_audit(result, artifact=None, param_set=None, library=None,
                        reason=None):
    """Native schema for pqverify_audit_fndsa: a vendor FN-DSA library on the
    draft track. A VERIFIED here is against Falcon round 3, never a final
    FIPS 206, and `track` says so."""
    doc = _envelope("pq-verify/fndsa-audit-result", artifact)
    doc["track"] = "draft"
    doc["standard"] = "FIPS 206 (draft)"
    doc["parameter_set"] = param_set
    doc["library"] = library or (result or {}).get("library")
    # Placeholders that keep the fields' order: the verdict is set last, by
    # _finalize_audit, from the stages' outcomes the audit reports.
    if result is None:
        doc.update(status="CANNOT VERIFY", verified=False, stages={}, symbols={},
                   not_applicable={},
                   summary={"checks_passed": 0, "checks_total": 0, "findings": 1},
                   findings=["cannot verify: " + (
                       reason or "no FN-DSA entry point could be bound unambiguously")],
                   finding_rules=["PQV000"], finding_keys=["cannot-verify"])
        return finalize(doc, {})
    doc["verified"], doc["status"] = False, "CANNOT VERIFY"
    p, t = result.get("passed", 0), result.get("total", 0)
    ct = result.get("constant_time")
    if ct:
        doc["constant_time"] = ct
        if "unavailable" not in ct and "sign" in ct.get("stages", {}):
            doc["side_channel"]["constant_time_checked"] = {
                "operations": ["sign"], "tool": ct.get("tool"), "policy": ct.get("policy"),
                "scope": ("secret-dependent branches and memory addresses in this "
                          "binary, by Valgrind memcheck taint; a branch at one of the "
                          "signer's own sites, matched by function and source line, "
                          "is listed, not judged; not key generation, instruction "
                          "timing, floating-point latency, power, EM or "
                          "microarchitecture"),
                "leak_free": all(p_ == t_ for p_, t_ in ct["stages"].values())}
    doc["calling_convention"] = result.get("abi")
    doc["padded"] = bool(result.get("padded"))
    doc["symbols"] = result.get("symbols", {})
    doc["vectors"] = result.get("vectors")
    doc["stages"] = {k: {"passed": v[0], "total": v[1],
                         "via": (result.get("via") or {}).get(k)}
                     for k, v in (result.get("detail") or {}).items()}
    doc["not_applicable"] = {k: {"count": v[0], "reason": v[1]}
                             for k, v in (result.get("not_applicable") or {}).items()}
    fails = result.get("failures") or []
    findings, finding_rules, finding_keys = [], [], []
    for k, v in (result.get("detail") or {}).items():
        if k == "fpr:cannot-verify" and v[0] != v[1]:
            # the library exports the functions, and nothing could judge them
            add_finding(findings, finding_rules, finding_keys, "PQV000", k,
                        "FN-DSA (draft): emulated arithmetic (fpr_*): cannot verify: "
                        "pq-verify's own reference could not be confirmed: "
                        f"{(result.get('fpr') or {}).get('reference')}")
            continue
        if k.startswith("ct:") and v[0] != v[1]:
            from .ct_fndsa import describe
            ct = ct or {}
            if "unavailable" in ct:
                add_finding(findings, finding_rules, finding_keys, "PQV015", f"{k}:unavailable",
                            f"FN-DSA (draft): constant time: requested but could not "
                            f"run ({ct['unavailable']})")
            elif k == "ct:cannot-verify":
                add_finding(findings, finding_rules, finding_keys, "PQV000", k,
                            "FN-DSA (draft): constant time: cannot verify: "
                            + "; ".join(f"{describe(u)}: {u['why']}"
                                        for u in ct.get("unjudged", [])[:3]))
            else:
                add_finding(findings, finding_rules, finding_keys, "PQV014", f"{k}:leak",
                            "FN-DSA (draft): stage ct:sign: memcheck: "
                            + "; ".join(describe(lk) for lk in ct.get("leaks", [])[:3]))
            continue
        if v[0] != v[1]:
            first = next((f for f in fails if f["stage"] == k), None)
            where = f"; first: {first['case']}: {first['detail']}" if first else ""
            add_finding(findings, finding_rules, finding_keys, "PQV016", f"stage:{k}",
                        f"FN-DSA (draft): stage {k}: {v[0]}/{v[1]}{where}")
    doc["failures"] = fails
    doc["findings"], doc["finding_rules"], doc["finding_keys"] = finding_triples(
        findings, finding_rules, finding_keys)
    # The emulated-arithmetic stages: their seed (to replay the inputs), the
    # functions they bound, and the check on pq-verify's own reference.
    doc["arithmetic"] = result.get("fpr")
    # The sampler stage: how many signatures, and each test's z and detail.
    doc["sampler"] = result.get("sampler")
    doc["summary"] = {"checks_passed": p, "checks_total": t,
                      "not_applicable": result.get("not_applicable_total", 0),
                      "findings": len(findings)}
    doc["scope"] = _scope(t, result.get("not_applicable_total", 0),
                          na_why="the API cannot express them", **_not_run_stages(result))
    return _finalize_audit(doc, result, "FN-DSA (draft)")


def to_json_slhdsa_audit(result, artifact=None, param_set=None, library=None, reason=None):
    """Native schema for pqverify_audit_slhdsa: a vendor SLH-DSA library
    (FIPS 205) against the pinned NIST ACVP vectors."""
    doc = _envelope("pq-verify/slhdsa-audit-result", artifact)
    doc["standard"] = "FIPS 205"
    doc["parameter_set"] = param_set
    doc["library"] = library or (result or {}).get("library")
    # Placeholders that keep the fields' order: the verdict is set last, by
    # _finalize_audit, from the stages' outcomes the audit reports.
    if result is None:
        doc.update(status="CANNOT VERIFY", verified=False, stages={}, symbols={},
                   not_applicable={},
                   summary={"checks_passed": 0, "checks_total": 0, "findings": 1},
                   findings=["cannot verify: " + (
                       reason or "no SLH-DSA entry point could be bound unambiguously")],
                   finding_rules=["PQV000"], finding_keys=["cannot-verify"])
        return finalize(doc, {})
    doc["verified"], doc["status"] = False, "CANNOT VERIFY"
    p, t = result.get("passed", 0), result.get("total", 0)
    doc["calling_convention"] = result.get("abi")
    doc["symbols"] = result.get("symbols", {})
    doc["vectors"] = result.get("vectors")
    doc["stages"] = {k: {"passed": v[0], "total": v[1],
                         "via": (result.get("via") or {}).get(k)}
                     for k, v in (result.get("detail") or {}).items()}
    doc["not_applicable"] = {k: {"count": v[0], "reason": v[1]}
                             for k, v in (result.get("not_applicable") or {}).items()}
    fails = result.get("failures") or []
    if result.get("bounds"):
        doc["bounds"] = result["bounds"]
    findings, finding_rules, finding_keys = [], [], []
    for k, v in (result.get("detail") or {}).items():
        if k == "bounds":
            from .bounds import finding as _bounds_finding
            add_finding(findings, finding_rules, finding_keys, "PQV016", "stage:bounds",
                        "SLH-DSA: " + _bounds_finding(result["bounds"]))
            continue
        if k.startswith(_coverage.NOT_RUN):
            add_finding(findings, finding_rules, finding_keys, "PQV000", k,
                        "SLH-DSA: " + _coverage.finding(k[len(_coverage.NOT_RUN):]))
            continue
        if v[0] != v[1]:
            first = next((f for f in fails if f["stage"] == k), None)
            where = f"; first: {first['case']}: {first['detail']}" if first else ""
            add_finding(findings, finding_rules, finding_keys, "PQV016", f"stage:{k}",
                        f"SLH-DSA: stage {k}: {v[0]}/{v[1]}{where}")
    doc["failures"] = fails
    doc["findings"], doc["finding_rules"], doc["finding_keys"] = finding_triples(
        findings, finding_rules, finding_keys)
    doc["summary"] = {"checks_passed": p, "checks_total": t,
                      "not_applicable": result.get("not_applicable_total", 0),
                      "findings": len(findings)}
    doc["scope"] = _scope(t, result.get("not_applicable_total", 0),
                          na_why="the API cannot express them", **_not_run_stages(result))
    return _finalize_audit(doc, result, "SLH-DSA")


_MCELIECE_STANDARD = "Classic McEliece round 4 (not a FIPS standard)"


def to_json_mceliece(result):
    """Native schema for pqverify_mceliece: pq-verify's Classic McEliece
    reference against the pinned KATs. Classic McEliece is not a FIPS
    standard, and `track` / `standard` say so in every report."""
    doc = _envelope("pq-verify/mceliece-result", None,
                    reason="reference conformance, no vendor binary loaded")
    p, t = result.get("passed", 0), result.get("total", 0)
    doc["track"] = "classic-mceliece"
    doc["standard"] = result.get("standard", _MCELIECE_STANDARD)
    doc["verified"] = bool(result.get("verified"))
    doc["status"] = "VERIFIED" if doc["verified"] else (
        "FINDINGS PRESENT" if t else "CANNOT VERIFY")
    doc["vectors"] = result.get("vectors")
    doc["reference"] = result.get("reference")
    doc["groups"] = {k: {"passed": v[0], "total": v[1]}
                     for k, v in (result.get("detail") or {}).items()}
    doc["failures"] = result.get("failures", [])
    doc["summary"] = {"checks_passed": p, "checks_total": t,
                      "findings": 0 if p == t else t - p}
    return doc


def to_json_mceliece_audit(result, artifact=None, param_set=None, library=None,
                           reason=None):
    """Native schema for pqverify_audit_mceliece: a vendor Classic McEliece
    library. Not a FIPS standard; `track` says so."""
    doc = _envelope("pq-verify/mceliece-audit-result", artifact)
    doc["track"] = "classic-mceliece"
    doc["standard"] = _MCELIECE_STANDARD
    doc["parameter_set"] = param_set
    doc["library"] = library or (result or {}).get("library")
    # Placeholders that keep the fields' order: the verdict is set last, by
    # _finalize_audit, from the stages' outcomes the audit reports.
    doc["status"], doc["verified"] = "CANNOT VERIFY", False
    if result is None:
        doc.update(stages={}, symbols={}, not_applicable={},
                   summary={"checks_passed": 0, "checks_total": 0, "findings": 1},
                   findings=["cannot verify: " + (
                       reason or "no Classic McEliece entry point could be bound "
                                 "unambiguously")],
                   finding_rules=["PQV000"], finding_keys=["cannot-verify"])
        return finalize(doc, {})
    p, t = result.get("passed", 0), result.get("total", 0)
    doc["calling_convention"] = result.get("abi")
    doc["symbols"] = result.get("symbols", {})
    doc["vectors"] = result.get("vectors")
    doc["stages"] = {k: {"passed": v[0], "total": v[1],
                         "via": (result.get("via") or {}).get(k)}
                     for k, v in (result.get("detail") or {}).items()}
    doc["not_applicable"] = {k: {"count": v[0], "reason": v[1]}
                             for k, v in (result.get("not_applicable") or {}).items()}
    fails = result.get("failures") or []
    findings, finding_rules, finding_keys = [], [], []
    ct = result.get("constant_time")
    if ct:
        doc["constant_time"] = ct
        if "unavailable" not in ct:
            doc.setdefault("side_channel", {})["constant_time_checked"] = {
                "operations": sorted(ct["stages"]), "tool": ct.get("tool"),
                "scope": ("secret-dependent branches and memory addresses in this "
                          "binary, by Valgrind memcheck taint, outside the function "
                          "that draws encapsulation's randomness (listed, not "
                          "judged); not key generation, instruction timing, power, "
                          "EM or microarchitecture"),
                "leak_free": all(p == t for p, t in ct["stages"].values())}
    for k, v in (result.get("detail") or {}).items():
        if v[0] != v[1] and k.startswith("ct:"):
            if ct and "unavailable" in ct:
                add_finding(findings, finding_rules, finding_keys, "PQV015", f"{k}:unavailable",
                            f"constant time: requested but could not run "
                            f"({ct['unavailable']})")
            else:
                where = "; ".join(f"{lk['kind']} in {lk['function']}"
                                  for lk in (ct or {}).get("leaks", {}).get(k[3:], []))
                add_finding(findings, finding_rules, finding_keys, "PQV014", f"{k}:leak",
                            f"Classic McEliece: stage {k}: secret-dependent behaviour "
                            f"under Valgrind memcheck: {where}")
        elif v[0] != v[1]:
            first = next((f for f in fails if f["stage"] == k), None)
            where = f"; first: {first['case']}: {first['detail']}" if first else ""
            add_finding(findings, finding_rules, finding_keys, "PQV016", f"stage:{k}",
                        f"Classic McEliece: stage {k}: {v[0]}/{v[1]}{where}")
    doc["failures"] = fails
    doc["findings"], doc["finding_rules"], doc["finding_keys"] = finding_triples(
        findings, finding_rules, finding_keys)
    doc["summary"] = {"checks_passed": p, "checks_total": t,
                      "not_applicable": result.get("not_applicable_total", 0),
                      "findings": len(findings)}
    doc["scope"] = _scope(t, result.get("not_applicable_total", 0),
                          na_why="the parameter set or API has no such case",
                          **_not_run_stages(result))
    return _finalize_audit(doc, result, "Classic McEliece")


_HQC_STANDARD = "HQC code layer (selected by NIST; standard not final)"


def to_json_hqc(result):
    """Native schema for pqverify_hqc: pq-verify's HQC code-layer reference
    against the submitters' generator polynomials and decoder answers. HQC's
    standard is not final; `track` / `standard` say so."""
    doc = _envelope("pq-verify/hqc-result", None,
                    reason="reference conformance, no vendor binary loaded")
    p, t = result.get("passed", 0), result.get("total", 0)
    doc["track"] = "hqc"
    doc["standard"] = result.get("standard", _HQC_STANDARD)
    doc["verified"] = bool(result.get("verified"))
    doc["status"] = "VERIFIED" if doc["verified"] else (
        "FINDINGS PRESENT" if t else "CANNOT VERIFY")
    doc["vectors"] = result.get("vectors")
    doc["reference"] = result.get("reference")
    doc["groups"] = {k: {"passed": v[0], "total": v[1]}
                     for k, v in (result.get("detail") or {}).items()}
    doc["failures"] = result.get("failures", [])
    doc["summary"] = {"checks_passed": p, "checks_total": t,
                      "findings": 0 if p == t else t - p}
    return doc


def to_json_hqc_audit(result, artifact=None, param_set=None, library=None, reason=None):
    """Native schema for pqverify_audit_hqc: a vendor HQC decoder (the code
    layer, not the KEM). Entry points the library does not export are listed
    and make the scope partial."""
    doc = _envelope("pq-verify/hqc-audit-result", artifact)
    doc["track"] = "hqc"
    doc["standard"] = _HQC_STANDARD
    doc["parameter_set"] = param_set
    doc["library"] = library or (result or {}).get("library")
    # Placeholders that keep the fields' order: the verdict is set last, by
    # _finalize_audit, from the stages' outcomes the audit reports.
    if result is None:
        doc.update(status="CANNOT VERIFY", verified=False, stages={}, symbols={},
                   summary={"checks_passed": 0, "checks_total": 0, "findings": 1},
                   findings=["cannot verify: " + (
                       reason or "no HQC decoder entry point could be bound unambiguously")],
                   finding_rules=["PQV000"], finding_keys=["cannot-verify"])
        return finalize(doc, {})
    doc["verified"], doc["status"] = False, "CANNOT VERIFY"
    p, t = result.get("passed", 0), result.get("total", 0)
    doc["profile"] = result.get("profile")
    doc["seed"] = result.get("seed")
    if result.get("rm_symmetry"):
        doc["rm_symmetry"] = result["rm_symmetry"]
    doc["symbols"] = result.get("symbols", {})
    doc["not_exported"] = result.get("not_exported", [])
    doc["stages"] = {k: {"passed": v[0], "total": v[1],
                         "via": (result.get("via") or {}).get(k)}
                     for k, v in (result.get("detail") or {}).items()}
    fails = result.get("failures") or []
    findings, finding_rules, finding_keys = [], [], []
    for k, v in (result.get("detail") or {}).items():
        if v[0] != v[1]:
            first = next((f for f in fails if f["stage"] == k), None)
            where = f"; first: {first['case']}: {first['detail']}" if first else ""
            add_finding(findings, finding_rules, finding_keys, "PQV016", f"stage:{k}",
                        f"HQC: stage {k}: {v[0]}/{v[1]}{where}")
    doc["failures"] = fails
    doc["findings"], doc["finding_rules"], doc["finding_keys"] = finding_triples(
        findings, finding_rules, finding_keys)
    missing = doc["not_exported"]
    doc["summary"] = {"checks_passed": p, "checks_total": t, "findings": len(findings)}
    doc["scope"] = _scope(t, len(missing),
                          na_why="entry points not exported: " + ", ".join(missing),
                          **_not_run_stages(result))
    return _finalize_audit(doc, result, "HQC")


def artifact_harness(path, command):
    """Binding for a harness audit: the harness executable is hashed, and the
    detail says that the library behind it is not."""
    a = artifact_bound(path) if path else artifact_unbound(
        "the harness command runs no file pq-verify could identify")
    a["harness_command"] = list(command)
    a["detail"] = ("A Crucible-protocol harness: this file is the harness. The "
                   "library it wraps is not hashed, and a failure can be the "
                   "harness's wiring as well as the library's.")
    return a


def _harness_document(result, artifact):
    """The harness audit's report, and the contained audit's, which is a
    harness audit: all of it but the verdict, which each sets last."""
    doc = _envelope("pq-verify/harness-audit-result", artifact)
    doc["protocol"] = "crucible-jsonl"
    for k in ("parameter_set", "implementation", "command", "vectors",
              "deterministic", "harness_notes", "calls"):
        doc[k] = result.get(k)
    # Placeholders that keep the fields' order: the verdict is set last, by
    # _finalize_audit, from the stages' outcomes the audit reports.
    doc["status"], doc["verified"] = "CANNOT VERIFY", False
    doc["stages"] = {k: {"passed": v[0], "total": v[1]}
                     for k, v in (result.get("detail") or {}).items()}
    doc["not_applicable"] = {k: {"count": v[0], "reason": v[1]}
                             for k, v in (result.get("not_applicable") or {}).items()}
    fails = result.get("failures") or []
    ps = result.get("parameter_set")
    findings, finding_rules, finding_keys = [], [], []
    for k, v in (result.get("detail") or {}).items():
        if k.startswith(_coverage.NOT_RUN):
            add_finding(findings, finding_rules, finding_keys, "PQV000", k,
                        f"{ps}: " + _coverage.finding(k[len(_coverage.NOT_RUN):]))
        elif k == "decapsSkipped":
            add_finding(findings, finding_rules, finding_keys, "PQV000", f"stage:{k}",
                        f"{ps}: {v[1]} decapsulation vector(s) lack dk, c or k and were "
                        f"not run")
        elif v[0] != v[1]:
            first = next((f for f in fails if f["stage"] == k), None)
            where = f"; first: {first['case']}: {first['detail']}" if first else ""
            # The contained worker's own stage, what its filter stopped or a
            # process left behind, is PQV011; every other stage is PQV016,
            # ML-DSA's included. This report does not tell ML-DSA from other
            # schemes; filing an ML-DSA harness's stages under PQV008, as
            # --audit-dsa does, is deferred.
            add_finding(findings, finding_rules, finding_keys,
                        "PQV011" if k == "containment" else "PQV016", f"stage:{k}",
                        f"{ps}: stage {k}: {v[0]}/{v[1]}{where}")
    if result.get("reason"):
        # the run could not be made, ended or confirmed, whatever it found
        add_finding(findings, finding_rules, finding_keys, "PQV000", "cannot-verify",
                    "cannot verify: " + result["reason"])
    doc["failures"] = fails
    doc["findings"], doc["finding_rules"], doc["finding_keys"] = finding_triples(
        findings, finding_rules, finding_keys)
    doc["summary"] = {"checks_passed": result.get("passed", 0),
                      "checks_total": result.get("total", 0),
                      "not_applicable": result.get("not_applicable_total", 0),
                      "findings": len(findings)}
    return doc


def to_json_harness_audit(result, artifact=None):
    """Native schema for pqverify_audit_harness."""
    doc = _harness_document(result, artifact)
    doc["scope"] = _scope(result.get("total", 0), result.get("not_applicable_total", 0),
                          na_why="the protocol or this harness cannot express them",
                          **_not_run_stages(result))
    return _finalize_audit(doc, result, result.get("parameter_set"))


def to_json_contained_audit(result):
    """Native schema for pqverify_audit_contained: the harness audit's
    document, bound to the sealed copy of the library that ran, with what the
    worker's containment was and how the fresh questions were made."""
    art = dict(result.get("artifact") or artifact_unbound(
        result.get("reason") or "the library could not be read"))
    if result.get("loaded_objects"):
        art["loaded_objects"] = result["loaded_objects"]
    doc = _harness_document(result, art)
    doc["schema"] = "pq-verify/contained-audit-result"
    doc["protocol"] = "crucible-jsonl (pq-verify's contained worker)"
    doc["library"] = result.get("library")
    doc["symbols"] = result.get("symbols")
    doc["containment"] = result.get("containment")
    doc["fresh"] = result.get("fresh")
    # Each count with its own reason, as the run printed it: fresh questions
    # not asked (pq-verify's reference missing) are not inputs the worker's
    # C entry points cannot be handed.
    why = "; ".join(f"{c} fresh questions not asked: {r}" if k == "fresh" else f"{c} {k}: {r}"
                    for k, (c, r) in (result.get("not_applicable") or {}).items())
    doc["scope"] = _scope(result.get("total", 0), result.get("not_applicable_total", 0),
                          na_why=why or None, stopped=bool(result.get("stopped")),
                          **_not_run_stages(result))
    return _finalize_audit(doc, result, result.get("parameter_set"))


def to_json_hbs_audit(result, artifact=None, library=None, reason=None):
    """Native schema for pqverify_audit_hbs. Not applicable (the library
    does not implement it) and not run (over budget or sampled) are listed
    separately and never counted as passed. `summary.not_run` counts those
    cases; `scope.not_run`, a stage that never ran as well."""
    doc = _envelope("pq-verify/hbs-audit-result", artifact)
    doc["library"] = library or (result or {}).get("library")
    # Placeholders that keep the fields' order: the verdict is set last, by
    # _finalize_audit, from the stages' outcomes the audit reports.
    if result is None:
        doc.update(status="CANNOT VERIFY", verified=False, stages={},
                   not_applicable={}, not_run={},
                   summary={"checks_passed": 0, "checks_total": 0, "findings": 1},
                   findings=["cannot verify: " + (reason or "no pqv_hbs adapter")],
                   finding_rules=["PQV000"], finding_keys=["cannot-verify"])
        return finalize(doc, {})
    doc["verified"], doc["status"] = False, "CANNOT VERIFY"
    p, t = result.get("passed", 0), result.get("total", 0)
    doc["implementation"] = result.get("name")
    doc["vectors"] = result.get("vectors")
    doc["budget"] = result.get("budget")
    doc["per_group"] = result.get("per_group")
    doc["stages"] = {k: {"passed": v[0], "total": v[1]}
                     for k, v in (result.get("detail") or {}).items()}
    doc["not_applicable"] = {k: {"count": v[0], "reason": v[1]}
                             for k, v in (result.get("not_applicable") or {}).items()}
    doc["not_run"] = {k: {"count": v[0], "reason": v[1]}
                      for k, v in (result.get("not_run") or {}).items()}
    fails = result.get("failures") or []
    findings, finding_rules, finding_keys = [], [], []
    for k, v in (result.get("detail") or {}).items():
        if v[0] != v[1]:
            first = next((f for f in fails if f["stage"] == k), None)
            add_finding(findings, finding_rules, finding_keys, "PQV009", f"stage:{k}",
                        f"LMS/XMSS: stage {k}: {v[0]}/{v[1]}"
                        + (f"; first: {first['case']}: {first['detail']}" if first else ""))
    lost = _not_run_stages(result)
    if not t and not lost:
        # the adapter declares everything unsupported, or this run left out
        # all that it does support
        add_finding(findings, finding_rules, finding_keys, "PQV000", "cannot-verify",
                    "cannot verify: LMS/XMSS: nothing was checked: the library's adapter "
                    "supports no case of pq-verify's vectors within this run's budget")
    doc["failures"] = fails
    doc["findings"], doc["finding_rules"], doc["finding_keys"] = finding_triples(
        findings, finding_rules, finding_keys)
    doc["summary"] = {"checks_passed": p, "checks_total": t,
                      "not_applicable": result.get("not_applicable_total", 0),
                      "not_run": result.get("not_run_total", 0),
                      "findings": len(findings)}
    # Not run: the cases this run left out, and the stages no case reached.
    left_out, why = result.get("not_run_total", 0), "sampled or over budget"
    if lost:
        why = (f"{left_out} {why}; {lost['not_run']} {lost['not_run_why']}" if left_out
               else lost["not_run_why"])
    doc["scope"] = _scope(t, result.get("not_applicable_total", 0),
                          left_out + lost.get("not_run", 0), not_run_why=why,
                          na_why="declared unsupported by the library's adapter")
    return _finalize_audit(doc, result, "LMS/XMSS")


def to_json_source_audit(result):
    """Native schema for --audit-source. A check counts as passed only if it
    decided: CBMC verified it, its harness's end was reached, or the
    exhaustive comparison found nothing wrong with its control caught."""
    doc = _envelope("pq-verify/source-audit-result", result.get("artifact"),
                    reason="no source directory was read")
    doc["source"] = result.get("source")
    doc["status"], doc["verified"] = result["status"], bool(result["verified"])
    doc["layout"], doc["tools"] = result.get("layout"), result.get("tools")
    doc["selftest"] = result.get("selftest")
    checks = result.get("checks") or []
    # each check names the solver that ran; a split check also says how each
    # group went, and which multiplications its operands' types decided
    # without the solver
    doc["checks"] = [dict((k, r.get(k)) for k in ("function", "profile", "result",
                                                   "properties", "seconds", "contracts",
                                                   "solver", "failed", "groups", "by_types")
                          if k in r)
                     for r in checks]
    ex = result.get("exhaustive") or {}
    doc["exhaustive"] = ex or None

    def decided(r):
        if r["profile"] == "reach":
            return r["result"] == "FAILED" and [f["class"] for f in r["failed"]] == ["reach"]
        if r["result"] == "VERIFIED":
            return True
        # a conversion only the notes describe (no contracts, nothing undefined)
        return (r["profile"] == "conv" and r["result"] == "FAILED" and not r.get("contracts")
                and not any(f["class"].startswith("undefined") for f in r["failed"]))
    passed = sum(1 for r in checks if decided(r))
    ex_checks = ex.get("checks") or {}
    passed += sum(1 for n, c in ex_checks.items()
                  if not c["wrong"] and (ex.get("controls") or {}).get(n))
    total = len(checks) + len(ex_checks)
    # The audit's findings with their rules and keys, checked together: a
    # finding without its rule or key raises here rather than drop out of
    # the report. Each finding's location in the source (the file and line
    # the audit read it at) rides beside it, None where it has none.
    found, rules, keys = finding_triples(result.get("findings") or [],
                                         result.get("finding_rules") or [],
                                         result.get("finding_keys") or [])
    findings, finding_rules, finding_keys = list(found), list(rules), list(keys)
    locations = list(result.get("finding_locations") or [None] * len(findings))
    if len(locations) != len(findings):
        raise ValueError(f"{len(findings)} finding(s) carry {len(locations)} location(s)")
    if result["status"] == "CANNOT VERIFY":
        add_finding(findings, finding_rules, finding_keys, "PQV000", "cannot-verify",
                    "cannot verify: " + (result.get("reason") or "unknown"))
        locations.append(None)
    doc["findings"], doc["finding_rules"], doc["finding_keys"] = finding_triples(
        findings, finding_rules, finding_keys)
    doc["finding_locations"] = locations
    doc["notes"] = list(result.get("notes") or [])
    doc["reason"] = result.get("reason")
    doc["summary"] = {"checks_passed": passed, "checks_total": total,
                      "findings": len(findings), "notes": len(doc["notes"])}
    doc["scheme"] = result.get("scheme")
    doc["scope"] = {
        "complete": result["status"] == "VERIFIED",
        "statement": result.get("scope") or (
            "the source was not read as ML-KEM or ML-DSA, so nothing in it was "
            "checked (SOURCE-AUDIT.md)")}
    return doc


def to_json_acvp(suites, artifact=None):
    """Native schema for the ACVP suites (pqverify_acvp / _mldsa_ / _slhdsa_).

    `suites` maps a suite label to that function's result dict. These runs
    verify the reference chain against NIST's published vectors; no vendor
    binary is involved, so the binding is explicitly none.
    """
    doc = _envelope("pq-verify/acvp-result", artifact,
                    reason="reference-chain conformance, no vendor binary loaded")
    p = t = gone = 0
    doc["suites"] = {}
    doc["groups"] = {}
    for label, r in suites.items():
        if not r:
            doc["suites"][label] = {"ran": False, "checks_passed": 0,
                                    "checks_total": 0, "verified": False}
            continue
        p += r.get("passed", 0)
        t += r.get("total", 0)
        doc["suites"][label] = {"ran": True,
                                "checks_passed": r.get("passed", 0),
                                "checks_total": r.get("total", 0),
                                "verified": bool(r.get("verified")),
                                "vectors": r.get("vectors"),
                                "reference": r.get("reference"),
                                # groups the pinned bundle has that the vectors
                                # read lacked (pq_verify.coverage)
                                "missing": list(r.get("missing") or []),
                                # tests the vectors held that the suite could
                                # not run; the suite is not verified with any
                                "skipped": int(r.get("skipped") or 0)}
        gone += len(r.get("missing") or []) + int(r.get("skipped") or 0)
        for g, v in (r.get("detail") or {}).items():
            doc["groups"][f"{label}/{g}"] = {"passed": v[0], "total": v[1]}
    doc["summary"] = {"checks_passed": p, "checks_total": t,
                      "findings": 0 if p == t else t - p}
    # A requested suite that could not run leaves its claim unchecked, so the
    # run is not verified however well the others did. Nor is it while any
    # suite is not verified by its own account: one that ran no vector, or
    # left a test unrun, read VERIFIED here beside one that passed.
    missing = sorted(k for k, v in doc["suites"].items() if not v["ran"])
    doc["summary"]["not_run"] = missing
    doc["verified"] = (bool(t) and p == t and not missing
                       and all(v["verified"] for v in doc["suites"].values()))
    doc["status"] = ("VERIFIED" if doc["verified"] else
                     "FINDINGS PRESENT" if p < t else "CANNOT VERIFY")
    doc["scope"] = _scope(t, not_run=gone, not_run_why=(
        "vector groups of the pinned bundle, or tests, the vectors read did not let run"))
    return doc


def to_json_hybrid(result):
    """Native schema for a hybrid composition run (pq_verify.hybrid).

    `checks_total` counts only what actually ran. A check with no input is
    reported under `not_checked`, and one that does not exist for this group
    under `not_applicable` — neither is ever folded into the passing count.
    """
    doc = _envelope("pq-verify/hybrid-result", result.get("artifact"),
                    reason="vendor-supplied transcript")
    doc["group"] = result.get("group")
    doc["codepoint"] = result.get("codepoint")
    doc["specification"] = result.get("specification")
    doc["status"] = result.get("status")
    doc["verified"] = bool(result.get("verified"))
    doc["transcript"] = {
        "file": result.get("transcript_file"),
        "sha256": result.get("transcript_sha256"),
        "implementation": result.get("implementation"),
    }
    doc["layout"] = result.get("layout", {})
    doc["summary"] = {
        "checks_passed": result.get("passed", 0),
        "checks_total": result.get("total", 0),
        "not_checked": result.get("skipped", 0),
        "not_applicable": result.get("not_applicable", 0),
        "findings": len(result.get("findings", [])),
    }
    doc["checks"] = [
        {"name": c["name"],
         "result": ("not_applicable" if c.get("kind") == "not_applicable"
                    else "not_checked" if c.get("skipped")
                    else "pass" if c["passed"] else "fail"),
         "detail": c.get("detail", "")}
        for c in result.get("checks", [])
    ]
    doc["findings"], doc["finding_rules"], doc["finding_keys"] = finding_triples(
        result.get("findings", []), result.get("finding_rules", []),
        result.get("finding_keys", []))
    return doc


FINGERPRINT_KEY = "pqVerifyFinding/v2"
# The one partial fingerprint GitHub code scanning reads ("Code scanning only
# uses the primaryLocationLineHash", GitHub's SARIF documentation). Its upload
# action computes one only for a result with a line in a file of the checkout,
# and keeps a value the SARIF already carries; so a finding's identity is
# written here too, or code scanning would not track it by it.
GITHUB_FINGERPRINT_KEY = "primaryLocationLineHash"


def _sarif_uri(path, base=None):
    """A path as a SARIF location names it: relative to `base` (by default the
    working directory) when it is under it, with "/" separators; otherwise a
    file: URI of its absolute path. One file named two ways -- lib.so,
    ./lib.so, its absolute path -- is one URI."""
    absolute = os.path.abspath(path)
    root = os.path.abspath(base or os.getcwd())
    try:
        inside = os.path.commonpath([absolute, root]) == root
    except ValueError:                  # on another drive
        inside = False
    if inside:
        return os.path.relpath(absolute, root).replace(os.sep, "/")
    return pathlib.Path(absolute).as_uri()


def _fingerprint(target, subject, rule, key, occurrence=1):
    """A finding's identity for code scanning: where the audited file is, what
    in it was audited, the rule and the finding's key -- what it is about,
    never what it measured -- and, for a second finding with all four the
    same, its place among them. Two findings that are not the same never
    share it, and a finding keeps it while its counts, its wording or its
    line change. The parts are hashed as a JSON array, so no two lists of
    parts read as one."""
    text = json.dumps([target, subject or "", rule, key, occurrence])
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:32]


def to_sarif(results, tool_version="unknown", source_root=None, artifact=None):
    """SARIF 2.1.0. GitHub Code Scanning renders this inline on pull requests.

    Each result carries its findings and, one per finding, their rules
    (`finding_rules`) and keys (`finding_keys`), as the report builders write
    them; a result without them raises ValueError.

    A result names what it audited: `target`, the file or directory, and
    `subject`, what in it was audited (a symbol, a parameter set, a group),
    called `subject_label` in the message. Its findings are located at the
    target, relative to the working directory when it is under it (or to
    `source_root`, declared as %SRCROOT%); a source finding's own file and
    line ride in `finding_locations`. A result without a target is located
    by its `name` up to the first colon.

    Each finding's identity is a hash of its target, subject, rule and key
    (_fingerprint), written as two partial fingerprints with one value:
    `pqVerifyFinding/v2`, and `primaryLocationLineHash`, the one code scanning
    reads.

    A bound artifact is emitted as the run's `artifacts` entry with its
    sha-256, which is SARIF's own place for "this exact file was analysed".
    """
    base = os.path.abspath(source_root) if source_root else None
    used = set()
    sarif_results = []
    seen = {}

    def fingerprint(target, subject, rule, key):
        # Two results with one identity in a run are still two: each after
        # the first is told apart by its place among them.
        ident = (target, subject or "", rule, key)
        n = seen[ident] = seen.get(ident, 0) + 1
        value = _fingerprint(*ident, n)
        return {FINGERPRINT_KEY: value, GITHUB_FINGERPRINT_KEY: value}

    def location(uri, line=None):
        physical = {"artifactLocation": {"uri": uri}}
        if base and not uri.startswith("file:"):
            physical["artifactLocation"]["uriBaseId"] = "%SRCROOT%"
        if line:
            physical["region"] = {"startLine": int(line)}
        return [{"physicalLocation": physical}]

    for r in results:
        if r.get("target"):
            target = _sarif_uri(r["target"], base)
            subject = r.get("subject")
            label = r.get("subject_label") or "subject"
        else:
            name = r.get("name", "unknown")
            target = name.split(":")[0] if ":" in name else name
            subject = name.split(":", 1)[1] if ":" in name else None
            label = "symbol"
        suffix = f"  ({label}: {subject})" if subject else ""

        # One rule and one key per finding, as the report's builder filed
        # them: a report without them is a pq-verify defect, and
        # finding_triples raises rather than guess either from the text.
        findings, rules, keys = finding_triples(r.get("findings") or [],
                                                r.get("finding_rules") or [],
                                                r.get("finding_keys") or [])
        places = r.get("finding_locations")
        if places is not None and len(places) != len(findings):
            raise ValueError(f"{len(findings)} finding(s) carry {len(places)} location(s)")
        for i, (finding, rule_id, key) in enumerate(zip(findings, rules, keys)):
            used.add(rule_id)
            uri, line = target, None
            where = places[i] if places else None
            if where and where.get("path"):
                uri, line = _sarif_uri(where["path"], base), where.get("line")
            elif not r.get("target"):
                # Without a target, a source finding's file and line are read
                # from its words: "source: ntt.c:89: ..."
                at = re.match(r"source: ([^\s:]+)(?::(\d+))?: ", finding)
                if at:
                    uri, line = at.group(1), at.group(2)
            sarif_results.append({
                "ruleId": rule_id,
                "level": RULES[rule_id]["level"],
                "message": {"text": finding + suffix},
                "locations": location(uri, line),
                "partialFingerprints": fingerprint(target, subject, rule_id, key),
            })

        # Review pointers (currently PQV012, secret-path divisions) ride a
        # separate rail from findings: note level, never counted as a finding,
        # never change the verdict. Each is keyed by its function.
        for note in r.get("notes_sarif", []):
            rid = note["rule"]
            used.add(rid)
            sarif_results.append({
                "ruleId": rid,
                "level": RULES[rid]["level"],
                "message": {"text": note["text"] + suffix},
                "locations": location(target),
                "partialFingerprints": fingerprint(target, subject, rid,
                                                   f"note:{note.get('fn', '')}"),
            })

    # The rules the run's results name, and no others. A clean run declares
    # none: it used to declare PQV001, NttMismatch, which nothing had filed.
    rules = [{
        "id": rid,
        "name": RULES[rid]["name"],
        "shortDescription": {"text": RULES[rid]["short"]},
        "fullDescription": {"text": RULES[rid]["full"]},
        "defaultConfiguration": {"level": RULES[rid]["level"]},
        "properties": {"tags": ["cryptography", "post-quantum", "correctness"]},
    } for rid in sorted(used)]

    run_artifacts = []
    if artifact and artifact.get("bound") and artifact.get("path"):
        entry = {"location": {"uri": "file://" + artifact["path"]}}
        if artifact.get("sha256"):
            entry["hashes"] = {"sha-256": artifact["sha256"]}
        run_artifacts.append(entry)

    run = {
        "$schema": SARIF_SCHEMA,
        "version": SARIF_VERSION,
        "runs": [{
            "tool": {
                "driver": {
                    "name": "pq-verify",
                    "version": tool_version,
                    "informationUri": "https://github.com/bigDSanalyst/pq-verify",
                    "rules": rules,
                }
            },
            "results": sarif_results,
            "invocations": [{
                "executionSuccessful": True,
                "endTimeUtc": datetime.datetime.now(
                    datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            }],
        }],
    }
    if run_artifacts:
        run["runs"][0]["artifacts"] = run_artifacts
    if base:
        run["runs"][0]["originalUriBaseIds"] = {
            "%SRCROOT%": {"uri": pathlib.Path(base).as_uri() + "/"}}
    props = {"pqVerifySideChannel": SIDE_CHANNEL["summary"]}
    if artifact:
        props["pqVerifyArtifact"] = artifact["summary"]
    run["runs"][0]["properties"] = props
    return run


def write(path, doc):
    d = os.path.dirname(os.path.abspath(path))
    if d:
        os.makedirs(d, exist_ok=True)
    with open(path, "w") as fh:
        json.dump(doc, fh, indent=2)
    return path

