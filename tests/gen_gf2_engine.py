#!/usr/bin/env python3
"""Write the GF(2) engine's C source, as pq_verify/core.py holds it, to a file.

tests/fuzz_gf2_harness.c includes the engine's translation unit directly
(`#include "gf2_bfpass_v1_pretty.c"`), so the harness reaches its static
functions. The source of truth is the GF2_C string in pq_verify/core.py, the
string pq-verify compiles. This reads it with ast, without importing
pq_verify, and writes it byte for byte:

    python3 tests/gen_gf2_engine.py          # writes tests/gf2_bfpass_v1_pretty.c
    python3 tests/gen_gf2_engine.py OUT.c    # writes OUT.c

The file is generated and never committed (.gitignore): run this again after
core.py changes, or the harness builds against a stale copy. Then, from the
repository's root:

    d=$(mktemp -d)
    gcc -fsanitize=address,undefined -o "$d/fuzz_gf2" tests/fuzz_gf2_harness.c
    "$d/fuzz_gf2" 20261206 3                 # three rounds, 5868 systems

tests/test_gf2_fuzz.py runs that form under pytest, on a fresh copy each time.
"""
import ast
import hashlib
import pathlib
import sys

TESTS = pathlib.Path(__file__).resolve().parent
CORE = TESTS.parent / "pq_verify" / "core.py"
ENGINE_FILE = "gf2_bfpass_v1_pretty.c"        # the name the harness includes


def engine_source(core=CORE):
    """GF2_C exactly as core.py assigns it: its one top-level assignment."""
    tree = ast.parse(pathlib.Path(core).read_text(encoding="utf-8"),
                     filename=str(core))
    assigned = [node for node in tree.body
                if isinstance(node, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == "GF2_C"
                        for t in node.targets)]
    if len(assigned) != 1 or not (isinstance(assigned[0].value, ast.Constant)
                                  and isinstance(assigned[0].value.value, str)):
        raise SystemExit(f"{core}: expected one assignment of a string to GF2_C, "
                         f"found {len(assigned)} assignment(s)")
    return assigned[0].value.value


def write_engine(out, core=CORE):
    """Write the engine to `out` and return the bytes written."""
    data = engine_source(core).encode("utf-8")
    pathlib.Path(out).write_bytes(data)
    return data


def main(argv):
    if len(argv) > 1:
        raise SystemExit("usage: gen_gf2_engine.py [OUT.c]")
    out = pathlib.Path(argv[0]) if argv else TESTS / ENGINE_FILE
    data = write_engine(out)
    print(f"{out}: {len(data)} bytes, sha256 {hashlib.sha256(data).hexdigest()}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
