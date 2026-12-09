r"""The tool versions CI asserts are the ones EVIDENCE.md records.

Kissat is built at a commit the workflow names, and tests.yml asserts the
Coq the docs name. CBMC and Z3 are not pinned: they are whatever Ubuntu
24.04's packages serve when the job runs, so the only binding they have is
the version strings themselves -- the workflow's --version assertions, and
the source-audit row in EVIDENCE.md. This file keeps each pair in step in
both directions: a version changed in one place and not the other fails
here, naming both files, instead of a green run describing a run nothing
recorded.

An assertion must also match what its tool prints: cbmc --version prints
"5.95.1 (cbmc-5.95.1)" -- the version alone, no "version" word -- so a
grep for 'version 5\.95\.1' names the recorded version and still matches
nothing the tool prints. The banner test runs each workflow assertion, as
written, against the banner its tool prints, so a pattern the real tool
would reject fails in the battery, not on the first red CI run.

The two source-job tests read the assertions from the step itself, a
line each, and the step must run on every leg and fail the job when it
fails: an assertion commented out, suffixed `|| true`, moved to another
job, or in a step behind an `if:` or `continue-on-error:` is still text
in the file, and asserts nothing.

Kept apart from test_pqverify.py for that file's size alone.
"""
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# What --version prints, at the version the assertion names.
_BANNER = {
    "cbmc": "{v} (cbmc-{v})",           # 5.95.1 (cbmc-5.95.1)
    "z3": "Z3 version {v} - 64 bit",   # Z3 version 4.8.12 - 64 bit
}

# The assertion each tool needs, shaped by its banner. Each grep anchors the
# line where its banner begins -- cbmc's at the version, z3's at "Z3 version"
# -- and ends the number at a space or end-of-line, so the banner passes and
# a drifted version does not: cbmc 6.0.0, 5.95.10 and 15.95.1 fail, as do
# z3 4.8.13, 4.8.120 and 14.8.12. A bare cbmc version passes too.
_ASSERTION = {
    "cbmc": "cbmc --version | grep -qE '^{v}( |$)'",
    "z3": "z3 --version | grep -qE '^Z3 version {v}( |$)'",
}


def _vendor_audits_text():
    return (ROOT / ".github/workflows/vendor-audits.yml").read_text(encoding="utf-8")


def _evidence_text():
    return (ROOT / "EVIDENCE.md").read_text(encoding="utf-8")


_STEP = "CBMC and Z3 are the versions EVIDENCE.md records"


def _assertion_lines():
    """The source job's step that asserts CBMC's and Z3's versions, as its
    lines, stripped. Read as text, as test_pqverify.py reads action.yml: CI
    need not have a YAML parser. A comment above a step ends the step
    before it. The step must have no `if:` that could skip it on a leg and
    no `continue-on-error:` that would let it fail without failing the job."""
    job = re.search(r"^  source:\n(.*?)(?=^  \S|\Z)", _vendor_audits_text(),
                    re.M | re.S)
    assert job, "vendor-audits.yml has no source job"
    steps = {}
    for block in re.split(r"\n(?=      - )", job.group(1)):
        name = re.match(r"      - name: (.*)", block)
        if name:
            steps[name.group(1)] = block
    assert _STEP in steps, f"vendor-audits.yml's source job has no step {_STEP!r}"
    gate = re.search(r"^        (?:if|continue-on-error):.*", steps[_STEP], re.M)
    assert not gate, (f"{gate.group(0).strip()!r} on the step {_STEP!r}: it "
                      "must run on every leg, and fail the job when it fails")
    return [line.strip() for line in steps[_STEP].splitlines()]


def _recorded_source_audit_versions():
    """The CBMC and Z3 EVIDENCE.md's source-audit row records, by tool."""
    m = re.search(r"CBMC (\d+\.\d+\.\d+) and Z3 (\d+\.\d+\.\d+) from Ubuntu",
                  _evidence_text())
    assert m, ("EVIDENCE.md no longer records the source audit's tools as "
               '"CBMC X and Z3 Y from Ubuntu ..."; write the new versions '
               "there and in vendor-audits.yml's assertion together")
    return {"cbmc": m.group(1), "z3": m.group(2)}


def _bump(version):
    """The next point release: what a drifted package would print."""
    head, last = version.rsplit(".", 1)
    return f"{head}.{int(last) + 1}"


def _grep(flags, pattern, banner):
    """grep exactly as the workflow runs it, on one banner line."""
    return subprocess.run(["grep", flags, pattern], input=banner + "\n",
                          text=True, capture_output=True).returncode == 0


def test_the_source_job_asserts_the_cbmc_and_z3_evidence_records():
    """vendor-audits.yml installs `cbmc z3` from apt and asserts nothing
    about them, while Kissat is built at a pinned commit behind a rev-parse
    assertion and tests.yml asserts the Coq the docs name. Nothing binds
    which CBMC and Z3 prove the pinned PQClean sources, so a package update
    would change what proves them while EVIDENCE.md went on recording the
    old row, and no run would fail. The workflow now asserts both versions
    -- the rule tests.yml applies to coqc -- and this test binds the
    assertion to the recorded row, so the two can only change together."""
    recorded = _recorded_source_audit_versions()
    lines = _assertion_lines()
    for tool, version in recorded.items():
        expected = _ASSERTION[tool].format(v=version.replace(".", chr(92) + "."))
        assert expected in lines, (
            f"vendor-audits.yml's step {_STEP!r} does not assert {tool} "
            f"{version}, as EVIDENCE.md's source-audit row records it, on a "
            "line of its own; change the two together, or pin the package "
            "and re-record the row in the same change")


def test_each_assertion_matches_the_banner_its_tool_prints():
    r"""An assertion can name the recorded version and still match nothing
    the tool prints: cbmc --version prints "5.95.1 (cbmc-5.95.1)" -- the
    version alone, no "version" word -- so a first draft of the step
    grepped for 'version 5\.95\.1', named the recorded version, and would
    have failed every run. This test runs each workflow assertion, as
    written, against the banner its tool prints at the version the
    assertion names, and against drifted banners, so a pattern the real
    tool would reject fails here, not in CI."""
    lines = _assertion_lines()
    for tool in ("cbmc", "z3"):
        found = [m.groups() for m in (
            re.fullmatch(rf"{tool} --version \| grep (-[a-zA-Z]+) '([^']+)'", line)
            for line in lines) if m]
        assert found, (f"vendor-audits.yml's step {_STEP!r} does not assert "
                       f"{tool} --version on a line of its own")
        for flags, pattern in found:
            vm = re.search(r"\d+(?:\\?\.)\d+(?:\\?\.)\d+", pattern)
            assert vm, (f"vendor-audits.yml's {tool} assertion '{pattern}' "
                        "names no version")
            version = vm.group(0).replace("\\.", ".")
            banner = _BANNER[tool].format(v=version)
            assert _grep(flags, pattern, banner), (
                f"vendor-audits.yml asserts {tool} with '{pattern}', which does "
                f"not match {tool} --version's banner {banner!r}; the source job "
                "would fail on every run -- rewrite the assertion against the "
                "banner")
            # the next point release, and the version with a digit added at
            # either end: 5.95.2, 5.95.10, 15.95.1; 4.8.13, 4.8.120, 14.8.12
            rejects = [_BANNER[tool].format(v=v)
                       for v in (_bump(version), f"{version}0", f"1{version}")]
            for rejected in rejects:
                assert not _grep(flags, pattern, rejected), (
                    f"vendor-audits.yml's {tool} assertion '{pattern}' still "
                    f"matches the drifted banner {rejected!r}; it must accept "
                    "only the version it names")


def test_the_kissat_commit_the_workflow_builds_is_the_one_evidence_records():
    """EVIDENCE.md records the Kissat the NTT proofs ran on by commit, and
    the workflow builds KISSAT_COMMIT behind a rev-parse assertion, but
    nothing bound the record to the build: the recorded commit could move
    alone and every run would stay green. The recorded prefix must remain a
    prefix of the commit the workflow builds."""
    m = re.search(r"Kissat at commit `?([0-9a-f]{7,40})`?", _evidence_text())
    assert m, "EVIDENCE.md no longer records which Kissat commit the proofs ran at"
    recorded = m.group(1)
    m = re.search(r"KISSAT_COMMIT:\s*[\"']?([0-9a-f]{7,40})", _vendor_audits_text())
    assert m, "vendor-audits.yml no longer names KISSAT_COMMIT"
    built = m.group(1)
    assert built.startswith(recorded), (
        f"vendor-audits.yml builds Kissat at {built[:12]}, but EVIDENCE.md "
        f"records {recorded}; change the two together")


def test_the_self_suite_asserts_the_coq_the_docs_name():
    """test_pqverify.py's test_docs_name_the_coq_ci_checks_the_proofs_with
    holds tests.yml's Coq to a "Coq X" somewhere in each of README.md,
    LIMITS.md and EVIDENCE.md. This one holds it to EVIDENCE.md's row, "CI
    uses Coq X": the row could move alone while another mention of the old
    version stayed in the file, and that test would still pass. The
    assertion must be a line of its own, not commented out or suffixed."""
    m = re.search(r"CI uses Coq (\d+\.\d+\.\d+)", _evidence_text())
    assert m, "EVIDENCE.md no longer records which Coq CI uses"
    escaped = m.group(1).replace(".", chr(92) + ".")
    expected = f"coqc --version | grep -q 'version {escaped}'"
    wf = (ROOT / ".github/workflows/tests.yml").read_text(encoding="utf-8")
    assert expected in [line.strip() for line in wf.splitlines()], (
        f"tests.yml does not assert the Coq {m.group(1)} EVIDENCE.md "
        "records on a line of its own; change the two together")
