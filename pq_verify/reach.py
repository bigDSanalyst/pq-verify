"""
pq_verify.reach -- static call-graph reachability over a compiled library.

This refines ct_audit's integer-division listing. That listing names every
function of the library that contains an integer division (an instruction, or
a call to a division routine), because division latency is operand-dependent
on many cores -- KyberSlash was a division on a secret polynomial, reachable
from Decaps. But the listing is flat: a division in key generation, or in
dead code, is listed exactly like one on the secret path. This module asks the
narrower question a timing reviewer actually has: of those functions, which are
reachable from the audited secret-input entry points (Encaps and Decaps for a
KEM, Sign for a signature)?

The call graph is read from `objdump -d`. Its nodes are the function bodies it
lists, each known by its address, not its name: two static functions of one
name are two nodes, and a division in one of them is never credited to the
other. Every call or branch whose target address the disassembler prints -- a
direct call, a tail jump, a conditional one -- is an edge to the body holding
that address; a call through a PLT stub reaches the library's own function of
that name, when it has exactly one. What it cannot name -- a call or a jump
through a register or memory (a function pointer, a C++ vtable, a GOT slot
read at run time, an indirect tail call), or a call through a retpoline thunk
-- is no edge, and is counted. A jump through a register is also how a switch
statement's jump table is reached, and objdump cannot tell the two apart; only
where the instruction itself says it is a table is it left uncounted: x86's
`notrack`, which CET puts on table jumps (and on a tail call through a function
pointer declared `nocf_check`, which reads as a table too). An indexed jump
through memory, `jmp *(%rdx,%rax,8)`, is not such a mark: in a shared library
it is how a table of function pointers is called, while a switch's table is
reached through a register. A target objdump prints that is not one function's
start is counted apart: inside another function, in code no symbol names, or a
name two functions share. A function and its cold part (`foo.cold`, which gcc
splits off) are one function, and their jumps into each other are edges.

So "reachable" is sound -- a division reported reachable really is reachable
through the code objdump lists -- and the reachable set is a LOWER BOUND: one
reported "not reached" may still be reached through a pointer at run time. The
caller is told how many unresolved calls and jumps the reachable code makes, of
each kind, and "not reached" is called exact only when there are none and every
entry point was found. This is a review pointer, not a verdict -- memcheck cannot see
instruction timing, and a division on public data is harmless even when it is
on the secret path.

Nothing is executed; objdump only disassembles. The arch-specific mnemonics
mirror ct_audit.DIVISION_INSNS (x86, x86-64, ARM, AArch64, RISC-V).
"""
import bisect
import re

# Mnemonics that transfer control: calls, and branches (including an
# unconditional tail `jmp`/`b` to another symbol). A conditional branch almost
# always targets the function it is in and is dropped as a self-edge, so
# sweeping them all in costs nothing and keeps the rare conditional tail call
# as a real edge. Keyed by ELF machine number.
_EDGE = {
    3:   re.compile(r"call|callq|jmpq?|j[a-z]+"),                                # x86
    62:  re.compile(r"call|callq|jmpq?|j[a-z]+"),                                # x86-64
    183: re.compile(r"bl?|bc?\.[a-z]+|c?bn?z|tbn?z|br|blr|bra[ab]z?|blra[ab]z?"),  # AArch64
    40:  re.compile(r"bl?x?|b[a-z]{2}"),                                         # ARM
    243: re.compile(r"jal?|jalr|jr|call|tail|b[a-z]*z?"),                        # RISC-V
}
# Of those, the calls. A call with no named target goes through a pointer the
# disassembler could not resolve. `bl`/`jal` always name their target, so they
# never count; `blr`/`jalr`/`call *reg` do. ARM's `bx` is counted here too, as
# it always was: it also returns, so ARM's "not reached" is never called exact.
_CALL = {
    3:   re.compile(r"call|callq"),
    62:  re.compile(r"call|callq"),
    183: re.compile(r"bl|blr|blra[ab]z?"),
    40:  re.compile(r"bl|blx|bx"),
    243: re.compile(r"jal|jalr|call|tail"),
}
# The jumps that can go through a pointer: an indirect tail call -- `return
# fp(x)`, or `return table[i](x)` -- or a jump table. They count as unresolved,
# except a jump table the instruction itself marks `notrack`.
_IJMP = {
    3:   re.compile(r"jmpq?"),
    62:  re.compile(r"jmpq?"),
    183: re.compile(r"br|bra[ab]z?"),
    243: re.compile(r"jr"),
}
# x86 prefixes objdump prints before the mnemonic. `notrack` is CET's mark on
# an indirect jump whose target is not a function entry: a jump table.
_PREFIX = {"notrack", "bnd", "cs", "ds", "data16", "addr32"}
# objdump's comment marker. AArch64 writes immediates with `#` and comments
# with `//`, so a target after an immediate (`tbz w0, #3, <foo>`) is kept.
_COMMENT = {3: "#", 62: "#", 183: "//", 40: "#", 243: "#"}
# Retpoline thunks: an indirect call or jump compiled to a direct call to one
# (-mindirect-branch=thunk, -mretpoline) is still a call through a pointer.
_THUNK = re.compile(r"__x86_indirect_(?:call_|jump_)?thunk_|__llvm_(?:external_)?retpoline_")
# A return through a thunk (-mfunction-return=thunk): a return, not a call.
_RETURN_THUNK = re.compile(r"__x86_return_thunk")

_OFFSET = re.compile(r"[+-]0x[0-9a-f]+$")
# objdump labels code no symbol names after the section it starts, or as an
# offset from the nearest symbol: what a library without its symbol table
# (stripped) is listed as, beside its exported functions.
_SECTION_LABELS = {".init", ".fini", ".text"}


def symbols_missing(fns):
    """Whether objdump listed code under labels it made up, not symbols: the
    library has no symbol table, its static functions have no names, and the
    bodies between its exported functions cannot be told apart."""
    return any(not f.plt and (f.name in _SECTION_LABELS or _OFFSET.search(f.name))
               for f in fns)

_HEADER = re.compile(r"^(?P<addr>[0-9a-f]+) <(?P<name>.+)>:$")
_INSN = re.compile(r"^\s+(?P<addr>[0-9a-f]+):\s+(?P<mnem>[a-z][a-z0-9.]*)\s*(?P<rest>.*)$")
_TARGET = re.compile(r"(?:(?<=[\s,])|^)(?:(?P<addr>[0-9a-f]+) )?<(?P<sym>[^>]+)>")


def _normalize(sym):
    """A symbol as a name: drop objdump's `@plt` stub marker and any
    `+0xNN`/`-0xNN` offset, so `call <foo@plt>`, `<foo+0x4>` and the function
    `<foo>` all read as `foo`. A compiler clone suffix (`foo.constprop.0`) is
    part of the symbol and is kept, as ct_audit's division listing keys on it."""
    sym = sym.split("@", 1)[0]
    sym = re.split(r"[+-]0x", sym, maxsplit=1)[0]
    return sym


class _Fn:
    """One function body in objdump's listing: its address and name, the
    bodies it transfers control to (`out`), the names it calls by name, the
    calls and jumps through a pointer it makes (`unresolved`), those to a
    target that is not one function's start (`unnamed`), and the integer
    divisions in it (`divs`)."""
    __slots__ = ("addr", "name", "last", "out", "named", "unresolved", "unnamed", "divs",
                 "plt")

    def __init__(self, addr, name):
        self.addr, self.name, self.last = addr, name, None
        self.out, self.named, self.unresolved, self.unnamed, self.divs = set(), set(), 0, 0, 0
        self.plt = "@plt" in name or name.startswith(".plt")


# gcc moves a function's unlikely paths into a body of their own, `foo.cold`
# (`foo.cold.N` before gcc 8), and the two jump into each other's middles.
_COLD = re.compile(r"(?P<base>.+)\.cold(?:\.\d+)?")


def _one_function(f, g):
    """Whether bodies f and g are one function: a function and its cold part."""
    a, b = _COLD.fullmatch(f.name), _COLD.fullmatch(g.name)
    return bool((a and a.group("base") == g.name) or (b and b.group("base") == f.name))


def _division_matchers(machine):
    """ct_audit's own division matchers, so a body's divisions are the ones
    the listing counts for it."""
    from .ct_audit import DIVISION_INSNS, division_matchers
    if machine not in DIVISION_INSNS:
        return (lambda line: False), (lambda name: None)
    return division_matchers(machine)


def functions(disassembly, machine):
    """The function bodies of objdump -d text, as a list of _Fn with their
    edges resolved, or None for an architecture whose mnemonics are unknown."""
    edge_mn = _EDGE.get(machine)
    if edge_mn is None:
        return None
    call_mn, ijmp_mn = _CALL.get(machine), _IJMP.get(machine)
    sep = _COMMENT[machine]
    is_div, is_routine = _division_matchers(machine)
    fns, cur, pending = [], None, []
    for line in disassembly.splitlines():
        h = _HEADER.match(line)
        if h:
            cur = _Fn(int(h.group("addr"), 16), h.group("name"))
            cur.divs = 1 if is_routine(cur.name) else 0
            fns.append(cur)
            continue
        if cur is None:
            continue
        if is_div(line):                # every line divisions_in counts
            cur.divs += 1
        m = _INSN.match(line)
        if not m:
            continue
        cur.last = int(m.group("addr"), 16)
        if cur.plt:
            # A PLT stub's jumps -- through its GOT slot, and to the lazy
            # binder in PLT0, which objdump names after whatever symbol
            # precedes it -- are the call the stub stands for (_resolve).
            continue
        mnem, rest, notrack = m.group("mnem"), m.group("rest"), False
        while mnem in _PREFIX and rest:
            notrack = notrack or mnem == "notrack"
            mnem, _, rest = rest.strip().partition(" ")
            rest = rest.strip()
        if not edge_mn.fullmatch(mnem):
            continue
        # objdump writes the target before any comment; a rip-relative or GOT
        # load names an unrelated symbol in that comment, so read only the
        # part before it. An x86 indirect operand begins with `*`.
        pre = rest.split(sep, 1)[0]
        t = None if "*" in pre else _TARGET.search(pre)
        if t:
            addr = t.group("addr")
            pending.append((cur, int(addr, 16) if addr else None, t.group("sym")))
        elif call_mn and call_mn.fullmatch(mnem):
            cur.unresolved += 1
        elif ijmp_mn and ijmp_mn.fullmatch(mnem) and not notrack:
            cur.unresolved += 1
    _resolve(fns, pending)
    return fns


def _resolve(fns, pending):
    """Point each named transfer at the body holding its target address. A
    target inside another body, not at its start, is that body only when the
    two are one function (`foo` and `foo.cold`); otherwise it is code with no
    symbol of its own, and unresolved. A target in no listed body is read by
    its name only when objdump names it exactly (`<foo>`, not `<foo+0x20>`,
    which is merely the nearest symbol before it): one body of that name is the
    target, none is a function outside the library, and anything else is
    unresolved. A PLT stub, `<foo@plt>`, reaches the library's own `foo`, when
    it has exactly one. What this leaves unresolved is counted in `unnamed`,
    apart from the calls and jumps through a pointer (`unresolved`)."""
    ordered = sorted(fns, key=lambda f: f.addr)
    starts = [f.addr for f in ordered]
    by_name = {}
    for f in fns:
        if not f.plt:
            by_name.setdefault(f.name, []).append(f)

    def at(addr):
        i = bisect.bisect_right(starts, addr) - 1
        if i >= 0:
            f = ordered[i]
            if addr == f.addr or (f.last is not None and addr <= f.last):
                return f
        return None

    for f, addr, sym in pending:
        g = at(addr) if addr is not None else None
        if g is not None and g is not f and addr != g.addr:
            if _one_function(f, g):
                f.named.add(_normalize(g.name))
                f.out.add(g)
                continue
            # Into the middle of another body: code with no symbol of its own,
            # which objdump lists under the nearest one before it.
            f.unnamed += 1
            continue
        if g is None:
            if _OFFSET.search(sym):
                f.unnamed += 1      # code objdump lists under no function
                continue
            cands = by_name.get(_normalize(sym), [])
            if len(cands) > 1:
                f.unnamed += 1      # a name, but whose? Not guessed.
                continue
            g = cands[0] if cands else None
        if g is f:
            continue
        name = g.name if g is not None else _normalize(sym)
        if _RETURN_THUNK.match(name):
            continue
        if _THUNK.match(name):
            f.unresolved += 1
            continue
        f.named.add(_normalize(name))
        if g is not None:
            f.out.add(g)
    for f in fns:
        if f.name.endswith("@plt"):
            cands = by_name.get(f.name[:-len("@plt")].split("@", 1)[0], [])
            if len(cands) == 1:
                f.out.add(cands[0])
            elif len(cands) > 1:
                f.unnamed += 1


def call_graph(disassembly, machine):
    """({caller: {callee, ...}}, {caller: unresolved_count}) from objdump -d
    text, by name: the names each function's named calls and branches go to,
    and the calls and jumps it makes that are not resolved (through a pointer,
    or to a target that is not one function's start). A summary for reading;
    reachability itself is computed over the bodies (functions()), where two
    functions of one name stay apart."""
    fns = functions(disassembly, machine)
    if fns is None:
        return {}, {}
    edges, unresolved = {}, {}
    for f in fns:
        n = _normalize(f.name)
        edges.setdefault(n, set()).update(f.named - {n})
        if f.unresolved or f.unnamed:
            unresolved[n] = unresolved.get(n, 0) + f.unresolved + f.unnamed
    return edges, unresolved


def reachable(edges, roots):
    """The set of nodes reachable from `roots` over `edges` ({node: {node}}),
    roots included. A root absent from `edges` seeds nothing and is the
    caller's to notice."""
    seen, stack = set(), []
    for r in roots:
        if r in edges and r not in seen:
            seen.add(r)
            stack.append(r)
    while stack:
        for g in edges.get(stack.pop(), ()):
            if g not in seen:
                seen.add(g)
                stack.append(g)
    return seen


def incomplete_reason(r):
    """Why a classify() result is a lower bound, in words, or "" when it is
    complete: an entry point not resolved to one body, a call or jump through
    a pointer, one to code that is not one named function -- each that applies."""
    if not r or r.get("complete"):
        return ""
    why = []
    if r.get("entries_missing"):
        why.append("an entry point is not one function in the listing")
    if r.get("indirect_calls"):
        why.append("a call or jump through a pointer in the reachable code is not "
                   "resolved")
    if r.get("unnamed_targets"):
        why.append("a call or jump in the reachable code goes to code that is not one "
                   "named function")
    return ", and ".join(why) or "the reachable set is not known to be complete"


def classify(disassembly, machine, entries, divisions):
    """Split the division listing by reachability from the secret-input entry
    points. Returns None when it cannot be computed: no listing, no entries, an
    architecture whose call mnemonics are unknown, or a library without its
    symbol table, whose function bodies objdump cannot tell apart (no claim is
    better than a wrong one). Otherwise:

        reachable_divisions  {function: count} -- the divisions of `divisions`
                             in bodies reachable from `entries` through named
                             calls and branches
        entries              the entry symbols found with exactly one body
        entries_missing      entry symbols with no body, or more than one
                             (reachability from them is unknown, so the result
                             is a lower bound)
        reached_functions    the number of the library's function bodies
                             reachable (PLT stubs not counted), for context
        indirect_calls       calls and jumps through a pointer inside reachable
                             code, the reason "not reached" is not "cannot be
                             reached"
        unnamed_targets      calls and jumps inside reachable code to a target
                             that is not one function's start: inside another
                             function, code no symbol names, or a name two
                             functions share
        complete             True only when every entry was found and the
                             reachable code makes no unresolved call or jump of
                             either kind; then "not reached" is exact for the
                             code objdump lists
    """
    if divisions is None or not entries or machine not in _EDGE:
        return None
    fns = functions(disassembly, machine)
    if symbols_missing(fns):
        return None
    present, missing, roots = [], [], []
    for e in entries:
        bodies = [f for f in fns if not f.plt and f.name == e]
        if len(bodies) == 1:
            present.append(e)
            roots.append(bodies[0])
        else:
            missing.append(e)
    seen = reachable({f: f.out for f in fns}, roots)
    reached = {}
    for f in seen:
        if f.divs and f.name in divisions:
            reached[f.name] = reached.get(f.name, 0) + f.divs
    ind = sum(f.unresolved for f in seen)
    unn = sum(f.unnamed for f in seen)
    return {
        "reachable_divisions": reached,
        "entries": present,
        "entries_missing": missing,
        "reached_functions": sum(not f.plt for f in seen),
        "indirect_calls": ind,
        "unnamed_targets": unn,
        "complete": not missing and ind == 0 and unn == 0,
    }
