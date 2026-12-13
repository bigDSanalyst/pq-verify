"""The Action's `constant-time` input: pq-verify's --constant-time, through action.yml.

The command line runs its constant-time check with --audit-kem, --audit-dsa,
--audit-fndsa and --audit-mceliece: the library under Valgrind memcheck with
its secret inputs marked, failing on any branch or memory access that depends
on them. The Action had no input for it, so a workflow that used the Action
could not run the check at all.

(a) action.yml declares `constant-time`, default 'false', and the input
    reaches the shell through `env:` alone: no step's script holds a ${{ }}
    expression, which the runner would substitute into it as code.
(b) The run step adds --constant-time to the kem, dsa and fndsa audits when
    the input is 'true', and nothing when it is 'false'. With any other value,
    or with 'true' and another audit or none, it refuses the input, with exit
    2, before anything runs: a check asked for and left out is not a pass.
    The step's exit status is pq-verify's, so a finding, a check that could
    not run, or a pq-verify that is not there never exits 0; fail-on-finding
    'false' reports only, and still publishes verified=false. Through the
    real command line, on the reference ML-KEM-768 in tests/data: the audit
    verifies without the input. With it, the audit is CANNOT VERIFY (PQV015)
    where memcheck cannot run. Where it can, the secret branch in Decaps is a
    finding (PQV014).
(c) The README's table of the Action's inputs documents the input.
"""

import json
import pathlib
import re
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent

# The Action's audits that pq-verify --constant-time runs with, as the flag
# and a parameter set for each (the Action has no mceliece audit).
CT_AUDITS = {"kem": ("--audit-kem", "ML-KEM-768"),
             "dsa": ("--audit-dsa", "ML-DSA-65"),
             "fndsa": ("--audit-fndsa", "FN-DSA-512")}

# A stand-in for pq-verify: it records its arguments, writes the reports it
# was asked for, saying verified or not as told, and exits as told.
_RECORDER = '''\
import json, os, sys
argv = sys.argv[1:]
with open(os.environ["PQV_TEST_CALLS"], "a") as fh:
    fh.write(json.dumps(argv) + "\\n")
ok = os.environ["PQV_TEST_VERIFIED"] == "true"
report = {"status": "VERIFIED" if ok else "FINDINGS PRESENT", "verified": ok,
          "summary": {"checks_passed": 1, "checks_total": 1, "findings": 0 if ok else 1},
          "findings": [] if ok else ["stage ct:decaps: secret-dependent behaviour"]}
for flag, doc in (("--json", report), ("--sarif", {"version": "2.1.0", "runs": []})):
    if flag in argv:
        with open(argv[argv.index(flag) + 1], "w") as fh:
            json.dump(doc, fh)
sys.exit(int(os.environ["PQV_TEST_RC"]))
'''


def _t():
    """test_pqverify's helpers that run the Action's script."""
    from tests import test_pqverify
    return test_pqverify


def _outputs(written):
    return dict(line.split("=", 1) for line in written.splitlines() if "=" in line)


def _lib(tmp_path):
    """A file at the library's path: the stand-in loads nothing."""
    lib = tmp_path / "lib.so"
    lib.write_bytes(b"\x7fELF")
    return str(lib)


def _run(tmp_path, monkeypatch, rc=0, verified=True, pqv=None, **inputs):
    """The Action's run step with the recording stand-in for pq-verify:
    (exit, outputs, the stand-in's calls, the log)."""
    calls, recorder = tmp_path / "calls.jsonl", tmp_path / "recorder.py"
    calls.write_text("")
    recorder.write_text(_RECORDER)
    monkeypatch.setenv("PQV_TEST_CALLS", str(calls))
    monkeypatch.setenv("PQV_TEST_RC", str(rc))
    monkeypatch.setenv("PQV_TEST_VERIFIED", "true" if verified else "false")
    inputs.setdefault("acvp", "false")
    code, written, _, log = _t()._run_action_raw(
        tmp_path, pqv or f'exec "{sys.executable}" "{recorder}" "$@"', **inputs)
    return (code, _outputs(written),
            [json.loads(line) for line in calls.read_text().splitlines()], log)


def _call(audit, lib, *more):
    flag, ps = CT_AUDITS[audit]
    return [flag, lib, ps, *more, "--sarif", "pq-verify.sarif", "--json", "pq-verify.json"]


def _sarif_results(path):
    run = json.loads(path.read_text())["runs"][0]
    return [(r["ruleId"], r["level"]) for r in run["results"]]


def _scripts():
    """Each action.yml step's `run` script, by the step's name, read as text
    (CI need not have a YAML parser): the lines after `run: |`, up to the
    first that is neither blank nor indented as the script is."""
    scripts = {}
    for name, block in _t()._action_steps().items():
        if "\n      run: |\n" in block:
            lines = block.split("\n      run: |\n", 1)[1].split("\n")
            body = []
            for line in lines:
                if line.strip() and not line.startswith(" " * 8):
                    break
                body.append(line)
            scripts[name] = "\n".join(body)
    return scripts


# -- (a) the input, and how it reaches the shell ---------------------------------

def test_a_action_yml_declares_constant_time():
    """The Action had no input for pq-verify's constant-time check."""
    action = (ROOT / "action.yml").read_text()
    block = action.split("\ninputs:\n", 1)[1].split("\noutputs:\n", 1)[0]
    m = re.search(r"^  constant-time:\n((?:(?: {4}.*)?\n)+?)(?=  \S|\Z)", block + "\n", re.M)
    assert m, "action.yml declares no constant-time input"
    body = m.group(1)
    assert "    required: false\n" in body and "    default: 'false'\n" in body, body
    words = " ".join(body.split())
    for word in ("'kem'", "'dsa'", "'fndsa'", "--constant-time"):
        assert word in words, (word, words)
    assert "valgrind" in words.lower(), words


def test_a_constant_time_reaches_the_shell_through_env_only():
    """The input is read by the steps that need it from their environment,
    and no step's script holds a ${{ }} expression: the runner substitutes
    one into the script before the shell reads it, so an input there is code
    (GitHub's script-injection guidance; zizmor's template-injection audit)."""
    action = (ROOT / "action.yml").read_text()
    line = "        IN_CONSTANT_TIME: ${{ inputs.constant-time }}"
    assert [l for l in action.splitlines() if "inputs.constant-time" in l] == [line] * 2
    steps = _t()._action_steps()
    for name in ("Toolchain preflight", "Run verification"):
        env = steps[name].split("\n      env:\n", 1)[1].split("\n      run: |\n", 1)[0]
        assert line in env.splitlines(), (name, env)
    scripts = _scripts()
    assert {"Toolchain preflight", "Run verification"} <= set(scripts), sorted(scripts)
    assert {n: s for n, s in scripts.items() if "${{" in s} == {}


# -- (b) the command the run step builds, and its exit status ----------------------

@pytest.mark.parametrize("fail", ["true", "false"])
@pytest.mark.parametrize("audit", sorted(CT_AUDITS))
def test_b_constant_time_is_passed_to_each_audit_that_takes_it(tmp_path, monkeypatch,
                                                               audit, fail):
    """'true' adds --constant-time to the audit's command, after the audit
    and before the reports; fail-on-finding 'false' adds --no-fail as before."""
    lib = _lib(tmp_path)
    code, outputs, calls, log = _run(tmp_path, monkeypatch, audit=audit, library=lib,
                                     param_set=CT_AUDITS[audit][1], constant_time="true",
                                     fail=fail)
    gate = ["--no-fail"] if fail == "false" else []
    assert calls == [_call(audit, lib, "--constant-time") + gate], calls
    assert code == 0 and outputs["verified"] == "true", (code, outputs, log[-2000:])


@pytest.mark.parametrize("value", ["false", ""])
def test_b_constant_time_false_adds_nothing(tmp_path, monkeypatch, value):
    lib = _lib(tmp_path)
    code, outputs, calls, log = _run(tmp_path, monkeypatch, audit="kem", library=lib,
                                     param_set="ML-KEM-768", constant_time=value)
    assert calls == [_call("kem", lib)], calls
    assert code == 0 and outputs["verified"] == "true", (code, outputs, log[-2000:])


@pytest.mark.parametrize("others", [
    {"audit": "slhdsa", "library": "LIB", "param_set": "SLH-DSA-SHA2-128f"},
    {"audit": "hbs", "library": "LIB"},
    {"audit": "ntt", "library": "LIB", "symbol": "noop_ntt"},
    {"library": "LIB", "symbol": "noop_ntt"},
    {"acvp": "true"},
], ids=["slhdsa", "hbs", "ntt", "ntt-by-symbol", "acvp-only"])
def test_b_constant_time_is_refused_where_it_cannot_run(tmp_path, monkeypatch, others):
    """pq-verify runs --constant-time with --audit-kem, --audit-dsa,
    --audit-fndsa and --audit-mceliece only, and the Action has no mceliece
    audit. 'true' with any other audit, or with none, would have left the
    check out of a run that could still publish verified=true: it is refused,
    with exit 2, before anything runs or any output is written."""
    lib = _lib(tmp_path)
    inputs = {k: lib if v == "LIB" else v for k, v in others.items()}
    code, outputs, calls, log = _run(tmp_path, monkeypatch, constant_time="true", **inputs)
    commands = _t()._runner_commands(log)
    assert (code, calls, outputs) == (2, [], {}), (code, calls, outputs, log[-2000:])
    assert [c for c, _ in commands] == ["error"], commands
    assert "constant-time" in commands[0][1], commands


@pytest.mark.parametrize("value", ["True", "yes", "1", "on", " true", "true "])
def test_b_a_constant_time_value_but_true_or_false_is_refused(tmp_path, monkeypatch, value):
    """A value read as neither would have run the audit without the check."""
    lib = _lib(tmp_path)
    code, outputs, calls, log = _run(tmp_path, monkeypatch, audit="kem", library=lib,
                                     param_set="ML-KEM-768", constant_time=value)
    commands = _t()._runner_commands(log)
    assert (code, calls, outputs) == (2, [], {}), (code, calls, outputs, log[-2000:])
    assert [c for c, _ in commands] == ["error"], commands
    assert "constant-time" in commands[0][1], commands


@pytest.mark.parametrize("rc", [1, 2])
def test_b_the_step_exits_with_pq_verify_s_status(tmp_path, monkeypatch, rc):
    """A finding (1) or an input pq-verify refuses (2) fails the step with
    pq-verify's own status, and verified is false."""
    lib = _lib(tmp_path)
    code, outputs, calls, log = _run(tmp_path, monkeypatch, rc=rc, verified=False,
                                     audit="kem", library=lib, param_set="ML-KEM-768",
                                     constant_time="true")
    assert calls == [_call("kem", lib, "--constant-time")], calls
    assert code == rc and outputs["verified"] == "false", (code, outputs, log[-2000:])


def test_b_report_only_still_publishes_not_verified(tmp_path, monkeypatch):
    """fail-on-finding 'false' reports only: pq-verify exits 0 with --no-fail,
    and the report's verdict, not the exit code, gives verified=false."""
    lib = _lib(tmp_path)
    code, outputs, calls, log = _run(tmp_path, monkeypatch, rc=0, verified=False,
                                     audit="kem", library=lib, param_set="ML-KEM-768",
                                     constant_time="true", fail="false")
    assert calls == [_call("kem", lib, "--constant-time") + ["--no-fail"]], calls
    assert code == 0 and outputs["verified"] == "false", (code, outputs, log[-2000:])


def test_b_a_pq_verify_that_is_not_there_fails_the_step(tmp_path, monkeypatch):
    """bash's status for a command it cannot find, 127, is the step's."""
    lib = _lib(tmp_path)
    code, outputs, calls, log = _run(
        tmp_path, monkeypatch, pqv='echo "pq-verify: command not found" >&2; exit 127',
        audit="kem", library=lib, param_set="ML-KEM-768", constant_time="true")
    assert code == 127 and outputs["verified"] == "false", (code, outputs, log[-2000:])


@pytest.mark.slow
def test_b_through_the_command_line_the_input_decides_the_verdict(tmp_path):
    """The reference ML-KEM-768 in tests/data, through the Action's script and
    the real pq-verify. Every stage of the KEM audit passes, so without the
    input the step verifies. With it, the check runs or says it could not: a
    valgrind that fails stands in for one that is missing or broken, and the
    audit is CANNOT VERIFY, PQV015 in its SARIF, and the step fails with
    exit 1. (Where valgrind's headers are missing, as in CI's test jobs, the
    check stops there, with the same verdict.)"""
    T = _t()
    lib = T._mlkem_ref_so(tmp_path)
    inputs = dict(acvp="false", audit="kem", library=lib, param_set="ML-KEM-768")
    plain = tmp_path / "plain"
    plain.mkdir()
    code, written, _, log = T._run_action_raw(plain, **inputs)
    outputs = _outputs(written)
    assert (code, outputs["verified"], outputs["findings"]) == (0, "true", "0"), log[-3000:]
    assert _sarif_results(plain / "wd" / "pq-verify.sarif") == []
    broken = tmp_path / "broken"
    (broken / "bin").mkdir(parents=True)
    valgrind = broken / "bin" / "valgrind"
    valgrind.write_text("#!/bin/sh\nexit 1\n")
    valgrind.chmod(0o755)
    code, written, _, log = T._run_action_raw(broken, constant_time="true", **inputs)
    outputs = _outputs(written)
    assert (code, outputs["verified"]) == (1, "false"), log[-3000:]
    assert _sarif_results(broken / "wd" / "pq-verify.sarif") == [("PQV015", "error")]
    doc = json.loads((broken / "wd" / "pq-verify.json").read_text())
    assert doc["status"] == "CANNOT VERIFY", doc["findings"]


@pytest.mark.slow
def test_b_through_the_command_line_a_secret_branch_fails_the_step(tmp_path):
    """Where memcheck can run, the reference Decaps's secret-dependent branch
    (its re-encryption check compares with memcmp) is a finding: PQV014 in
    the SARIF, ct:decaps failed, and the step fails with exit 1."""
    from pq_verify import ct_audit
    why = ct_audit.available()
    if why:
        pytest.skip(why)
    T = _t()
    lib = T._mlkem_ref_so(tmp_path)
    code, written, _, log = T._run_action_raw(tmp_path, acvp="false", audit="kem",
                                              library=lib, param_set="ML-KEM-768",
                                              constant_time="true")
    outputs = _outputs(written)
    assert (code, outputs["verified"]) == (1, "false"), log[-3000:]
    assert ("PQV014", "error") in _sarif_results(tmp_path / "wd" / "pq-verify.sarif")
    doc = json.loads((tmp_path / "wd" / "pq-verify.json").read_text())
    assert doc["stages"]["ct:decaps"] == {"passed": 0, "total": 1}, doc["stages"]


# -- (c) the README --------------------------------------------------------------

def test_c_the_readme_documents_the_input():
    """Its row in the README's table of the Action's inputs: the default, the
    audits it runs with, that the Action installs valgrind, that it is refused
    elsewhere, and that releases up to v2.23.0 do not have it."""
    readme = (ROOT / "README.md").read_text()
    table = readme.split("| Input | Default | Purpose |\n")[1].split("\n\n")[0]
    rows = {}
    for line in table.splitlines()[1:]:
        cells = line.split(" | ")
        for name in re.findall(r"`([a-z-]+)`", cells[0]):
            rows[name] = cells[1:]
    assert "constant-time" in rows, sorted(rows)
    default, purpose = rows["constant-time"]
    assert default == "`false`", default
    for word in ("`kem`", "`dsa`", "`fndsa`", "`--constant-time`", "exit 2", "v2.23.0"):
        assert word in purpose, (word, purpose)
    assert "valgrind" in purpose.lower(), purpose
