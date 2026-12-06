"""The compiled GF(2) fuzz: tests/fuzz_gf2_harness.c against core.py's engine.

The harness includes the engine's C source, so what it checks must be the
string pq-verify compiles: GF2_C in pq_verify/core.py. tests/gen_gf2_engine.py
writes that string (read with ast) into a temporary directory beside a copy
of the harness, so a stale tests/gf2_bfpass_v1_pretty.c cannot stand in for
it. Built with ASan+UBSan, every report fatal, the harness runs the form the
Colab record ran: seed 20261206, three rounds, 5868 systems. Anything but its
one OK line, or a non-zero exit, fails the test. It skips only where there is
no C compiler, or where the compiler cannot build and run an ASan+UBSan
program.
"""
import os
import pathlib
import shutil
import subprocess
import sys

import pytest

TESTS = pathlib.Path(__file__).resolve().parent
HARNESS = TESTS / "fuzz_gf2_harness.c"
GENERATOR = TESTS / "gen_gf2_engine.py"
ENGINE_FILE = "gf2_bfpass_v1_pretty.c"         # the name the harness includes
SANITIZE = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-g", "-O1"]
OK = "gf2 fuzz: OK - 5868 systems, 0 failures (seed=20261206 rounds=3)\n"


def _run_env():
    env = dict(os.environ)
    env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=1"
    env["MallocNanoZone"] = "0"     # macOS: libmalloc would warn on stderr under ASan
    return env


def test_gf2_engine_passes_the_compiled_fuzz(tmp_path):
    cc = shutil.which("cc") or shutil.which("gcc")
    if not cc:
        pytest.skip("no C compiler")
    (tmp_path / "probe.c").write_text("int main(void) { return 0; }\n")
    probe = subprocess.run([cc, *SANITIZE, "probe.c", "-o", "probe"], cwd=tmp_path,
                           capture_output=True, text=True)
    if probe.returncode == 0:
        probe = subprocess.run([str(tmp_path / "probe")], env=_run_env(),
                               capture_output=True, text=True)
    if probe.returncode != 0:
        pytest.skip(f"{cc} cannot build and run an ASan+UBSan program here: "
                    f"{(probe.stderr or '').strip()[-300:]}")

    from pq_verify import core
    gen = subprocess.run([sys.executable, str(GENERATOR), str(tmp_path / ENGINE_FILE)],
                         capture_output=True, text=True)
    assert gen.returncode == 0, gen.stdout + gen.stderr
    assert (tmp_path / ENGINE_FILE).read_bytes() == core.GF2_C.encode("utf-8"), \
        "the generated engine is not the GF2_C string pq-verify compiles"
    shutil.copyfile(HARNESS, tmp_path / HARNESS.name)

    build = subprocess.run([cc, *SANITIZE, HARNESS.name, "-o", "fuzz_gf2"],
                           cwd=tmp_path, capture_output=True, text=True)
    assert build.returncode == 0, f"the harness did not build:\n{build.stderr[-3000:]}"
    run = subprocess.run([str(tmp_path / "fuzz_gf2"), "20261206", "3"], cwd=tmp_path,
                         env=_run_env(), capture_output=True, text=True, timeout=1800)
    assert (run.returncode, run.stdout, run.stderr) == (0, OK, ""), (
        f"exit {run.returncode}\nstdout:\n{run.stdout[-3000:]}\n"
        f"stderr:\n{run.stderr[-3000:]}")
