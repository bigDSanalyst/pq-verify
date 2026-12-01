"""pq_verify.symbols and pq_verify.reach on libraries built here.

symbols lists the functions a library exports, which every --audit-* binds
its roles from; reach decides which listed integer divisions are reachable
from the audited secret-input entry points (PQV012), and whether "not
reached" is exact. Each test builds the library whose code shows the case,
with the system's gcc, and reads it as the audit does: nm, and objdump -d.
The objdump-based ones read x86-64 code and run only there.

Kept apart from test_pqverify.py for that file's size alone.
"""
import os
import platform
import re
import shutil
import subprocess
import sys
import textwrap

import pytest


def _toolchain(*tools):
    if not sys.platform.startswith("linux") or platform.machine() not in ("x86_64", "AMD64"):
        pytest.skip("reads objdump's x86-64 listing of a library built here")
    for t in ("gcc", *tools):
        if not shutil.which(t):
            pytest.skip(f"{t} not installed")


def _lib(tmp_path, name, sources, *flags):
    """A shared library built from {file: C source}, with gcc -O2 and `flags`."""
    files = []
    for fname, text in sources.items():
        p = tmp_path / fname
        p.write_text(textwrap.dedent(text))
        files.append(str(p))
    so = tmp_path / f"lib{name}.so"
    subprocess.run(["gcc", "-O2", "-fPIC", "-shared", *flags, "-o", str(so), *files],
                   check=True, capture_output=True)
    return str(so)


def _listing(so):
    from pq_verify import ct_audit
    text, machine, why = ct_audit._disassemble(so)
    assert text is not None, why
    return text, machine


def _body(text, name):
    """The lines objdump lists under <name>:."""
    m = re.search(r"^[0-9a-f]+ <%s>:\n((?:\s+[0-9a-f]+:.*\n)*)" % re.escape(name), text, re.M)
    assert m, f"no <{name}> in the listing"
    return m.group(1)


def _classify(so, entries):
    from pq_verify import ct_audit, reach
    text, machine = _listing(so)
    divs = ct_audit.divisions_in(text, machine)
    return reach.classify(text, machine, entries, divs), divs


_DIVIDER = "__attribute__((noinline)) unsigned divider(unsigned x) { return 1000003u / (x | 1u); }\n"

# Two files, each with a static helper(): file a's is entry's and divides
# nothing; file b's calls dv(), which divides, and only other() calls it.
_TWO_HELPERS = {
    "a.c": """
        __attribute__((noinline)) static unsigned helper(unsigned x) { return x * 3u + 1u; }
        unsigned entry(unsigned x) { return helper(x) ^ 5u; }
    """,
    "b.c": """
        unsigned dv(unsigned x);
        __attribute__((noinline)) static unsigned helper(unsigned x) { return dv(x) + 2u; }
        unsigned other(unsigned x) { return helper(x) * 7u; }
        __attribute__((noinline)) unsigned dv(unsigned x) { return 1000003u / (x | 1u); }
    """,
}
_NO_CLONES = ("-fno-ipa-sra", "-fno-ipa-cp")


def test_reach_counts_a_tail_call_through_a_pointer(tmp_path):
    """`return fp(x)` compiles to a jump through the pointer, not a call. It
    was neither an edge nor counted, so entry's reachable code looked fully
    resolved: complete, and "no integer division is reachable" with no
    lower-bound caveat, though divider() is reached through fp at run time.
    liboqs's OQS_KEM_decaps (kem->decaps) and OQS_randombytes are such
    jumps."""
    _toolchain("objdump")
    from pq_verify import ct_audit
    so = _lib(tmp_path, "tail", {"t.c": """
        unsigned divider(unsigned x);
        static unsigned (*volatile fp)(unsigned) = divider;
    """ + _DIVIDER + """
        unsigned entry(unsigned x) { return fp(x); }
    """})
    text, _ = _listing(so)
    assert re.search(r"\tjmp +\*", _body(text, "entry"))     # the tail jump itself
    r, divs = _classify(so, ["entry"])
    assert divs == {"divider": 1} and r["reachable_divisions"] == {}
    assert r["indirect_calls"] == 1 and r["complete"] is False
    note = ct_audit.reachability_note({"divisions": divs, "division_reachability": r})
    assert "a call or jump through a pointer" in note.lower() and "lower bound" in note


def test_reach_counts_a_tail_call_through_a_table_of_function_pointers(tmp_path):
    """`return table[i](x)` compiles to an indexed jump through memory,
    `jmp *(%rdx,%rax,8)`, with gcc or clang, with CET or without, and no
    `notrack`: the table holds function entries. In a shared library a
    switch's table is reached through a register instead. Read as a jump
    table, it left fa()'s division, reached through the table, "not
    reachable" -- and exact."""
    _toolchain("objdump")
    so = _lib(tmp_path, "fptab", {"t.c": """
        typedef unsigned (*fn)(unsigned);
        __attribute__((noinline)) unsigned fa(unsigned x) { return 1000003u / (x | 1u); }
        __attribute__((noinline)) unsigned fb(unsigned x) { return x + 1u; }
        __attribute__((noinline)) unsigned fc(unsigned x) { return x * 3u; }
        __attribute__((noinline)) unsigned fd(unsigned x) { return x ^ 9u; }
        static fn const table[4] = {fa, fb, fc, fd};
        unsigned entry(unsigned i, unsigned x) { return table[i & 3u](x); }
    """})
    text, _ = _listing(so)
    if not re.search(r"\tjmp +\*\(%\w+,%\w+,8\)", _body(text, "entry")):
        pytest.skip("this gcc does not jump through the table here")
    r, divs = _classify(so, ["entry"])
    assert divs == {"fa": 1} and r["reachable_divisions"] == {}
    assert r["indirect_calls"] == 1 and r["complete"] is False


def test_reach_keeps_two_static_functions_of_one_name_apart(tmp_path):
    """The graph was keyed by name, so the two static helper() functions were
    one node: entry reached file b's helper through file a's, and dv's
    division was reported reachable from entry -- "complete", and false.
    liboqs and Classic McEliece builds have such names (do_sign, gen_e,
    layer)."""
    _toolchain("objdump")
    so = _lib(tmp_path, "dup", _TWO_HELPERS, *_NO_CLONES)
    text, _ = _listing(so)
    assert len(re.findall(r"^[0-9a-f]+ <helper>:", text, re.M)) == 2
    r, divs = _classify(so, ["entry"])
    assert divs == {"dv": 1}
    assert r["reachable_divisions"] == {} and r["complete"] is True
    r, _ = _classify(so, ["other"])
    assert r["reachable_divisions"] == {"dv": 1} and r["complete"] is True


def test_reach_counts_a_call_through_a_retpoline(tmp_path):
    """With retpolines a call through a pointer is a direct call to a thunk,
    __x86_indirect_thunk_<reg>, which was read as a resolved edge."""
    _toolchain("objdump")
    so = _lib(tmp_path, "retpoline", {"r.c": """
        unsigned divider(unsigned x);
        static unsigned (*volatile fp)(unsigned) = divider;
    """ + _DIVIDER + """
        unsigned entry(unsigned x) { return fp(x) + 1u; }
    """}, "-mindirect-branch=thunk", "-fcf-protection=none")
    text, _ = _listing(so)
    assert "<__x86_indirect_thunk_" in _body(text, "entry")
    r, _ = _classify(so, ["entry"])
    assert r["indirect_calls"] == 1 and r["complete"] is False


def test_reach_does_not_follow_a_plt_stub_into_the_lazy_binder(tmp_path):
    """A lazily bound PLT stub ends with a jump to the binder in PLT0, which
    objdump names after the symbol before it: `jmp <_init+0x20>`. Folded by
    name into the function the stub calls, that was an edge to _init, whose
    call through a pointer (__gmon_start__) then made every such function's
    reachability a lower bound: 2,081 exported functions of 26 pinned
    liboqs and Classic McEliece builds."""
    _toolchain("objdump")
    so = _lib(tmp_path, "lazy", _TWO_HELPERS, *_NO_CLONES,
              "-fcf-protection=none", "-Wl,-z,lazy")
    text, _ = _listing(so)
    if not re.search(r"jmp +[0-9a-f]+ <_init\+0x", _body(text, "dv@plt")):
        pytest.skip("this linker's PLT stubs do not jump to a PLT0 named after _init")
    r, _ = _classify(so, ["other"])
    assert r["reachable_divisions"] == {"dv": 1}               # through dv@plt
    assert r["indirect_calls"] == 0 and r["complete"] is True


def test_reach_claims_nothing_for_a_library_without_its_symbol_table(tmp_path):
    """Stripped, a library is listed by its exported names alone: its static
    functions are folded into labels objdump makes up (`<entry-0xd0>`), and a
    call to one reads `call <dv@plt+0xd0>`. Taken by name, that was a call to
    dv: its division "reachable" from entry, complete. No function body can
    be told apart there, so no reachability is claimed."""
    _toolchain("objdump", "strip")
    so = _lib(tmp_path, "stripped", _TWO_HELPERS, *_NO_CLONES)
    subprocess.run(["strip", so], check=True)
    text, _ = _listing(so)
    assert re.search(r"^[0-9a-f]+ <\w+-0x[0-9a-f]+>:", text, re.M)   # a made-up label
    r, divs = _classify(so, ["entry"])
    assert divs and r is None


def test_reach_counts_a_transfer_into_the_middle_of_another_function():
    """A target inside another listed body, not at its start, is code with
    no symbol of its own: it is not that function, and is counted as
    unresolved rather than read as a call to it -- not as a call through a
    pointer, which it is not."""
    from pq_verify import ct_audit, reach
    text = ("0000000000001100 <entry>:\n"
            "    1104:\tcall   1124 <other+0x4>\n"
            "    1109:\tret\n"
            "0000000000001120 <other>:\n"
            "    1120:\tnop\n"
            "    1124:\tcall   1140 <dv>\n"
            "    1129:\tret\n"
            "0000000000001140 <dv>:\n"
            "    1142:\tdiv    %edi\n"
            "    1144:\tret\n")
    divs = ct_audit.divisions_in(text, 62)
    r = reach.classify(text, 62, ["entry"], divs)
    assert r["reachable_divisions"] == {} and r["indirect_calls"] == 0
    assert r["unnamed_targets"] == 1 and r["complete"] is False
    note = ct_audit.reachability_note({"divisions": divs, "division_reachability": r})
    assert "goes to code that is not one named function" in note and "pointer" not in note


def test_reach_reads_a_function_and_its_cold_part_as_one(tmp_path):
    """gcc moves a function's unlikely paths into `foo.cold`, and the two jump
    into each other's middles. They are one function: those jumps are edges,
    and nothing is left unresolved. Main read them by name and got this right;
    the guard is against reading them as transfers into another function, which
    would call every such library a lower bound "through a pointer"."""
    _toolchain("objdump")
    so = _lib(tmp_path, "cold", {"c.c": """
        __attribute__((cold, noinline)) unsigned slow_path(unsigned x) { return 1000003u / (x | 1u); }
        __attribute__((cold, noinline)) unsigned slow2(unsigned x) { return x + 5u; }
        unsigned entry(unsigned x, unsigned y) {
          unsigned acc = 0;
          for (unsigned i = 0; i < y; i++) {
            if (x > 1000000u + i) acc += slow_path(x + i);
            else if (x == 77u + i) acc ^= slow2(x);
            acc = acc * 3u + i;
          }
          return acc;
        }
    """})
    text, _ = _listing(so)
    if not re.search(r"^[0-9a-f]+ <entry\.cold>:", text, re.M) or \
            not re.search(r"<entry\+0x[0-9a-f]+>", _body(text, "entry.cold")):
        pytest.skip("this gcc does not split entry's cold paths off here")
    r, divs = _classify(so, ["entry"])
    assert divs == {"slow_path": 1} and r["reachable_divisions"] == {"slow_path": 1}
    assert r["indirect_calls"] == 0 and r.get("unnamed_targets", 0) == 0
    assert r["complete"] is True


def test_reach_leaves_a_marked_jump_table_uncounted_and_counts_an_unmarked_one(tmp_path):
    """A switch's jump table is a jump through a register too. With CET,
    gcc marks it `notrack`, and it is not counted; without the mark it
    cannot be told from a tail call through a pointer, and is counted: a
    lower bound, never a wrong "complete"."""
    _toolchain("objdump")
    src = {"s.c": """
        unsigned entry(unsigned x) {
          switch (x & 15u) {
            case 0: return 11u; case 1: return 23u; case 2: return 37u; case 3: return 41u;
            case 4: return 53u; case 5: return 67u; case 6: return 71u; case 7: return 83u;
            case 8: return 97u; case 9: return 101u; case 10: return 113u; default: return 7u;
          }
        }
    """}
    cet = _lib(tmp_path, "cet", src, "-fno-tree-switch-conversion", "-fcf-protection=branch")
    plain = _lib(tmp_path, "plain", src, "-fno-tree-switch-conversion", "-fcf-protection=none")
    text, _ = _listing(cet)
    if "notrack jmp" not in _body(text, "entry"):
        pytest.skip("this gcc emits no jump table here")
    r, _ = _classify(cet, ["entry"])
    assert r["indirect_calls"] == 0 and r["complete"] is True
    r, _ = _classify(plain, ["entry"])
    assert r["indirect_calls"] == 1 and r["complete"] is False


def test_reach_aarch64_reads_a_target_after_an_immediate_and_counts_br():
    """AArch64 writes immediates with `#` and comments with `//`. The `#`
    split cut `tbz w0, #3, <tail>` before its target, so the edge was lost;
    and `br`, a jump through a register, was not counted. A PLT stub's own
    `br` is the call it stands for, and is not counted."""
    from pq_verify import ct_audit, reach
    text = ("0000000000000700 <sign>:\n"
            " 704:\ttbz\tw0, #3, 740 <tail>\n"
            " 708:\tbl\t780 <helper@plt>\n"
            " 70c:\tbr\tx3\n"
            "0000000000000740 <tail>:\n"
            " 744:\tudiv\tx0, x0, x1\n"
            " 748:\tret\n"
            "0000000000000780 <helper@plt>:\n"
            " 780:\tadrp\tx16, 11000 <sign+0x10900>\n"
            " 784:\tldr\tx17, [x16, #8]\n"
            " 788:\tbr\tx17\n")
    r = reach.classify(text, 183, ["sign"], ct_audit.divisions_in(text, 183))
    assert r["reachable_divisions"] == {"tail": 1}
    assert r["indirect_calls"] == 1 and r["complete"] is False      # sign's br x3 only


def test_reach_riscv_counts_a_jump_through_a_register():
    """RISC-V's `jr`, a jump through a register, was no edge mnemonic at all."""
    from pq_verify import ct_audit, reach
    text = ("0000000000000600 <decaps>:\n"
            " 604:\tjal\tra,640 <inner>\n"
            " 608:\tjr\ta5\n"
            "0000000000000640 <inner>:\n"
            " 644:\tdivu\ta0,a0,a1\n"
            " 648:\tret\n")
    r = reach.classify(text, 243, ["decaps"], ct_audit.divisions_in(text, 243))
    assert r["reachable_divisions"] == {"inner": 1}
    assert r["indirect_calls"] == 1 and r["complete"] is False


def test_reachability_names_why_it_is_a_lower_bound():
    """The caveat said "a call through a pointer" whatever made the result a
    lower bound, an entry point it could not find included."""
    from pq_verify import ct_audit, report
    base = {"reachable_divisions": {"f": 1}, "entries": ["enc"], "reached_functions": 2}
    missing = dict(base, entries_missing=["dec"], indirect_calls=0, complete=False)
    pointer = dict(base, entries_missing=[], indirect_calls=2, complete=False)
    both = dict(base, entries_missing=["dec"], indirect_calls=1, complete=False)
    unnamed = dict(base, entries_missing=[], indirect_calls=0, unnamed_targets=1,
                   complete=False)
    exact = dict(base, entries_missing=[], indirect_calls=0, complete=True)
    note = lambda r: ct_audit.reachability_note({"divisions": {"f": 1}, "division_reachability": r})
    sarif = lambda r: report.sarif_notes_for_ct({"division_reachability": r})[0]["text"]
    assert "An entry point is not one function in the listing, so" in note(missing)
    assert "pointer" not in note(missing) and "pointer" not in sarif(missing)
    assert "A call or jump through a pointer" in note(pointer)
    assert "entry point" in sarif(both) and "pointer" in sarif(both)
    assert "A call or jump in the reachable code goes to code that is not one named function" \
        in note(unnamed)
    assert "pointer" not in note(unnamed) + sarif(unnamed)
    assert "lower bound" not in note(exact) + sarif(exact)


# --------------------------------------------------------------------------
# pq_verify.symbols

def test_exported_functions_lists_a_versioned_symbol_by_the_name_ctypes_uses(tmp_path):
    """nm -D prints a versioned library's symbols with their version
    (binutils 2.42: `OQS_SIG_ml_dsa_65_sign@@LIBV_1.0`). Listed so, no role
    pattern matched and nothing could be bound: a library with a version
    script could not be audited at all."""
    _toolchain("nm")
    from pq_verify.dsa_audit import resolve_symbols
    from pq_verify.symbols import exported_functions
    (tmp_path / "v.map").write_text("LIBV_1.0 { global: OQS_*; local: *; };\n")
    so = _lib(tmp_path, "versioned", {"v.c": """
        int OQS_SIG_ml_dsa_65_sign(void) { return 0; }
        int OQS_SIG_ml_dsa_65_verify(void) { return 0; }
    """}, f"-Wl,--version-script={tmp_path / 'v.map'}")
    raw = subprocess.run(["nm", "-D", "--defined-only", so], capture_output=True,
                         text=True).stdout
    if "@@LIBV_1.0" not in raw:
        pytest.skip("this nm prints no symbol versions")
    names = exported_functions(so)
    assert sorted(names) == ["OQS_SIG_ml_dsa_65_sign", "OQS_SIG_ml_dsa_65_verify"]
    found, _ = resolve_symbols(names, "ML-DSA-65")
    assert found["sign"] == "OQS_SIG_ml_dsa_65_sign"


def test_exported_functions_keeps_the_default_version_and_drops_a_hidden_one(monkeypatch):
    """`foo@@V2` is what ctypes finds as foo; `foo@V1` alone cannot be found
    by name. Each name is listed once."""
    import pq_verify.symbols as S
    monkeypatch.setattr(S.sys, "platform", "linux")
    monkeypatch.setattr(S, "_nm", lambda args: (
        "0000000000000000 A LIBV_2.0\n"
        "0000000000001100 T kem_dec@@LIBV_2.0\n"
        "0000000000001200 T kem_dec@LIBV_1.0\n"
        "0000000000001300 T old_only@LIBV_1.0\n"
        "0000000000001400 i kem_enc\n"))
    assert S.exported_functions("lib.so") == ["kem_dec", "kem_enc"]


def test_a_library_path_starting_with_a_dash_is_read(tmp_path, monkeypatch):
    """nm and objdump read a relative path starting with "-" as an option:
    no symbols, no listing, so nothing could be audited from it."""
    _toolchain("nm", "objdump")
    from pq_verify import ct_audit
    from pq_verify.symbols import exported_functions
    so = _lib(tmp_path, "dash", {"d.c": "int kem_dec(void) { return 0; }\n"})
    shutil.copy(so, tmp_path / "-lib.so")
    monkeypatch.chdir(tmp_path)
    assert exported_functions("-lib.so") == ["kem_dec"]
    text, _, why = ct_audit._disassemble("-lib.so")
    assert text is not None, why
