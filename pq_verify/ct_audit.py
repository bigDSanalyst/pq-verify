"""
pq_verify.ct_audit — secret-dependent branches and memory accesses, under Valgrind.

The technique mlkem-native, BoringSSL and libsodium use on themselves
(ctgrind): secret inputs are marked *undefined* with Valgrind's memcheck
client requests, the library runs, and memcheck reports every conditional
branch and every memory address that depends on them -- the leaks behind
cache-timing and branch-timing attacks (Clangover was a compiler-introduced
branch on a secret message bit). pq-verify does it from outside, on the
vendor's own compiled entry points; no source and no rebuild are needed.

What is checked (ML-KEM, through the derandomised API --audit-kem binds):
    encaps   Encaps(ek, m)    with m secret
    decaps   Decaps(c, dk)    with dk's secret parts secret (the K-PKE secret
                              key and z), on a valid ciphertext and on a
                              random one (the implicit-rejection path)

What is not, and why -- each reported as not applicable, never passed:
  * Key generation. The public matrix seed rho is derived from the secret
    seed d and then rejection-sampled, which is a branch on data the check
    must treat as secret. Libraries declassify rho internally (mlkem-native's
    MLK_CT_TESTING_DECLASSIFY); a black-box check cannot.
  * Variable-latency instructions. Memcheck tracks branches and addresses,
    not instruction timing, so a secret division (KyberSlash) is invisible to
    it. The report lists every function of the library with an integer
    division in it (an instruction, or a call to the compiler's division
    routine), for a reviewer to look at -- a listing, not a verdict -- or
    says why it could not make the list.
  * Power, EM and microarchitectural effects beyond branches and addresses.
    This is a software check on one compiled binary, not a lab measurement.

A self-test runs first: a deliberate branch on a marked secret inside the
driver, and a read indexed by one whose value is discarded, must both be
reported. If memcheck does not see them, nothing it says is trusted and the
stage is CANNOT VERIFY. The second needs
--vex-iropt-register-updates=allregs-at-each-insn: by default Valgrind's
translator deletes a load whose value is never used before memcheck
instruments it, though the processor still performs the load and it still
leaks through the cache (CONSTANT-TIME.md, section 5). With every
instruction's result committed, no load can be deleted. Two weaker settings
were rejected: allregs-at-mem-access keeps such a load only while its
register survives to the next memory access, and --vex-iropt-level=0 costs
memcheck precision and reports false branches. Prefetch instructions are
not translated at all, so a secret-indexed prefetch stays invisible.
"""
import os
import re
import shutil
import subprocess
import tempfile
import xml.etree.ElementTree as ET

from .isolate import run_group

# The self-test's discarded secret-indexed read. The loaded register is
# overwritten by the very next instruction, so memcheck sees the load only
# when every instruction's result is committed (MEMCHECK below).
DISCARDED_READ_C = r"""
static const volatile uint8_t lut[16];
static void discarded_read(const uint8_t *s) {
#if defined(__x86_64__)
    uint32_t t;
    __asm__ volatile("movzbl (%1,%2), %0\n\txorl %0, %0"
                     : "=&r"(t) : "r"(lut), "r"((uintptr_t)(s[0] & 15)) : "cc");
#elif defined(__aarch64__)
    uint32_t t;
    __asm__ volatile("ldrb %w0, [%1, %2]\n\tmov %w0, #0"
                     : "=&r"(t) : "r"(lut), "r"((uintptr_t)(s[0] & 15)));
#else
    (void)lut[s[0] & 15];
#endif
}
"""

DRIVER_C = r"""
#ifdef PQV_DIVTAINT
#define _GNU_SOURCE
#include <link.h>
#endif
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/memcheck.h>

typedef int (*kp_t)(uint8_t *, uint8_t *, const uint8_t *);
typedef int (*enc_t)(uint8_t *, uint8_t *, const uint8_t *, const uint8_t *);
typedef int (*dec_t)(uint8_t *, const uint8_t *, const uint8_t *);

static uint64_t st;
static void fill(uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) {
        st ^= st << 13; st ^= st >> 7; st ^= st << 17;
        p[i] = (uint8_t)st;
    }
}
#define SECRET(p, n) VALGRIND_MAKE_MEM_UNDEFINED((p), (n))
#define PUBLIC(p, n) VALGRIND_MAKE_MEM_DEFINED((p), (n))
static volatile int sink;
@DISCARDED_READ@

#ifdef PQV_DIVTAINT
/* The secret-division check (pq_verify.ct_div), in its own build of this
   driver: gdb reads the library's load bias at pqv_ct_loaded, counts
   divisions only between pqv_ct_armed and pqv_ct_disarmed, and requires
   pqv_ct_div's first division (a secret dividend) reported and its second
   (a public one) not. */
__attribute__((noinline)) void pqv_ct_loaded(uintptr_t load_bias)
{ __asm__ volatile("" : : "r"(load_bias) : "memory"); }
__attribute__((noinline)) void pqv_ct_armed(void) { __asm__ volatile("" ::: "memory"); }
__attribute__((noinline)) void pqv_ct_disarmed(void) { __asm__ volatile("" ::: "memory"); }
__attribute__((noinline)) uint32_t pqv_ct_div(uint32_t a, uint32_t b) { return a / b; }
static volatile uint32_t pqv_div_sink;
static int pqv_div_tested;
static void ARM(void) {
    pqv_ct_armed();
    if (!pqv_div_tested) {
        volatile uint32_t q = 3329;
        uint32_t s = 123457, p = 7654321;
        SECRET(&s, sizeof s);
        pqv_div_sink = pqv_ct_div(s, q);      /* a secret dividend: must be reported */
        pqv_div_sink = pqv_ct_div(p, q);      /* a public one: must not be */
        PUBLIC(&s, sizeof s);
        pqv_div_tested = 1;
    }
}
#define DISARM() pqv_ct_disarmed()
#else
#define ARM() ((void)0)
#define DISARM() ((void)0)
#endif

int main(int argc, char **argv) {
    if (argc != 11) { fprintf(stderr, "usage\n"); return 2; }
    const char *mode = argv[1];
    size_t ek_n = strtoul(argv[6], 0, 10), dk_n = strtoul(argv[7], 0, 10);
    size_t ct_n = strtoul(argv[8], 0, 10), k = strtoul(argv[9], 0, 10);
    int iters = atoi(argv[10]);
    st = 0x9E3779B97F4A7C15ULL;
    if (!strcmp(mode, "selftest")) {
        uint8_t s[1]; fill(s, 1); SECRET(s, 1);
        if (s[0] & 1) sink = 1;               /* a branch: must be reported */
        discarded_read(s);                    /* a discarded secret-indexed read:
                                                 must be reported too */
        return 0;
    }
    void *h = dlopen(argv[2], RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr, "dlopen: %s\n", dlerror()); return 3; }
#ifdef PQV_DIVTAINT
    { struct link_map *lm = NULL; uintptr_t b = 0;
      if (dlinfo(h, RTLD_DI_LINKMAP, &lm) == 0 && lm) b = (uintptr_t)lm->l_addr;
      pqv_ct_loaded(b); }
#endif
    kp_t kp = (kp_t)dlsym(h, argv[3]);
    enc_t enc = (enc_t)dlsym(h, argv[4]);
    dec_t dec = (dec_t)dlsym(h, argv[5]);
    if (!kp || !enc || !dec) { fprintf(stderr, "dlsym\n"); return 3; }
    uint8_t *ek = malloc(ek_n), *dk = malloc(dk_n), *c = malloc(ct_n), *c2 = malloc(ct_n);
    uint8_t coins[64], m[32], ss[32];
    for (int it = 0; it < iters; it++) {
        fill(coins, 64);
        if (kp(ek, dk, coins)) { fprintf(stderr, "keypair failed\n"); return 4; }
        fill(m, 32);
        if (!strcmp(mode, "encaps")) {
            SECRET(m, 32);
            ARM();
            if (enc(c, ss, ek, m)) { fprintf(stderr, "encaps failed\n"); return 4; }
            DISARM();
            PUBLIC(c, ct_n); PUBLIC(ss, 32); PUBLIC(m, 32);
        } else {
            if (enc(c, ss, ek, m)) { fprintf(stderr, "encaps failed\n"); return 4; }
            fill(c2, ct_n);
            /* dk = dk_pke (384k) || ek || H(ek) || z: the first and last parts are secret */
            SECRET(dk, 384 * k); SECRET(dk + dk_n - 32, 32);
            ARM();
            if (dec(ss, c, dk)) { fprintf(stderr, "decaps failed\n"); return 4; }
            PUBLIC(ss, 32);
            if (dec(ss, c2, dk)) { fprintf(stderr, "decaps (implicit rejection) failed\n"); return 4; }
            DISARM();
            PUBLIC(ss, 32); PUBLIC(dk, dk_n);
        }
    }
    return 0;
}
"""

DRIVER_C = DRIVER_C.replace("@DISCARDED_READ@", DISCARDED_READ_C)

KINDS = {"UninitCondition": "branch on a secret",
         "UninitValue": "secret used as a memory address"}
# memcheck's options for every constant-time run. allregs-at-each-insn
# keeps a secret-indexed load whose value is discarded visible to memcheck
# (see the module docstring); the self-test plants one.
MEMCHECK = ("--track-origins=yes", "--error-limit=no", "--leak-check=no",
            "--vex-iropt-register-updates=allregs-at-each-insn")
SELFTEST_KINDS = {"UninitCondition", "UninitValue"}
SELFTEST_MISSED = ("memcheck did not report the self-test's deliberate secret branch "
                   "and secret-indexed read, so its silence would mean nothing")
_RANK = {"ML-KEM-512": 2, "ML-KEM-768": 3, "ML-KEM-1024": 4}
OPS = ("encaps", "decaps")


class Unavailable(RuntimeError):
    """Valgrind, its headers or a compiler is missing."""


def available():
    """None if the check can run, else why not."""
    if not shutil.which("valgrind"):
        return "valgrind is not installed"
    if not any(os.path.exists(os.path.join(d, "valgrind", "memcheck.h"))
               for d in ("/usr/include", "/usr/local/include", "/opt/homebrew/include")):
        return "valgrind's headers (valgrind/memcheck.h) are not installed"
    if not (shutil.which("cc") or shutil.which("gcc")):
        return "no C compiler"
    return None


def _driver(work, div=False):
    """The constant-time driver; div=True builds the secret-division check's
    variant (-DPQV_DIVTAINT), whose hooks the memcheck driver does without."""
    tag = "_div" if div else ""
    src = os.path.join(work, f"pqv_ct_driver{tag}.c")
    exe = os.path.join(work, f"pqv_ct_driver{tag}")
    with open(src, "w") as fh:
        fh.write(DRIVER_C)
    cc = shutil.which("cc") or shutil.which("gcc")
    p = subprocess.run([cc, "-O1", "-g", *(["-DPQV_DIVTAINT"] if div else []),
                        "-o", exe, src, "-ldl"],
                       capture_output=True, text=True)
    if p.returncode:
        raise Unavailable(f"the driver did not build: {p.stderr.strip()[-300:]}")
    return exe


def _run(exe, args, work, tag, timeout):
    xml = os.path.join(work, f"memcheck-{tag}.xml")
    cmd = ["valgrind", "--tool=memcheck", *MEMCHECK, "--xml=yes", f"--xml-file={xml}",
           exe, *args]
    p = run_group(cmd, timeout=timeout)
    if p.returncode not in (0,):
        raise RuntimeError(f"the driver failed ({tag}, {_ended(p.returncode)})"
                           + "".join(f": {l}" for l in (p.stderr or "").strip().splitlines()[-1:]))
    return _parse(xml)


def _ended(rc):
    """How a process ended, for a report: 'exit 3' or 'killed by SIGABRT'."""
    if rc < 0:
        import signal
        try:
            return f"killed by {signal.Signals(-rc).name}"
        except ValueError:
            return f"killed by signal {-rc}"
    return f"exit {rc}"


def _parse(path):
    """[(kind, [frames])] for every secret-dependence error; frames are
    (function, object file)."""
    out = []
    root = ET.parse(path).getroot()
    for err in root.iter("error"):
        kind = err.findtext("kind")
        if kind not in KINDS:
            continue
        stack = err.find("stack")
        frames = [(f.findtext("fn") or "??", f.findtext("obj") or "")
                  for f in (stack.findall("frame") if stack is not None else [])]
        out.append((kind, frames))
    return out


def _attribute(errors, lib):
    """Errors whose innermost frame inside the library is known, as
    {(kind, function)}: where in the vendor's code the secret was used."""
    real = os.path.realpath(lib)
    found = {}
    for kind, frames in errors:
        fn = next((f for f, o in frames if o and os.path.realpath(o) == real), None)
        where = fn or (frames[0][0] if frames else "??")
        found[(kind, where)] = found.get((kind, where), 0) + 1
    return found


# Integer division, by ELF machine, as objdump prints it. A hardware division
# takes time that depends on its operands on many cores (KyberSlash).
DIVISION_INSNS = {
    3: r"i?div[bwlq]?",                                   # x86
    62: r"i?div[bwlq]?",                                  # x86-64
    40: r"[su]div(?:eq|ne|cs|hs|cc|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le)?",  # ARM
    183: r"[su]div",                                      # AArch64
    243: r"(?:div|rem)u?w?|v(?:div|rem)u?\.v[vx]",        # RISC-V
}
# Where the processor has no division (ARM without one, RISC-V without M,
# 64-bit division on 32-bit x86), the compiler calls a division routine of its
# runtime instead: a loop whose time depends on the operands just the same.
# Listed are the calls objdump names and a routine linked into the library.
DIVISION_ROUTINE = r"__aeabi_u?[il]div(?:mod)?|__u?(?:div|mod)[sdt]i3|__u?divmod[sdt]i4"


def elf_machine(lib):
    """The ELF machine number of lib, or None when it is not an ELF file."""
    try:
        with open(lib, "rb") as f:
            head = f.read(20)
    except OSError:
        return None
    if len(head) < 20 or head[:4] != b"\x7fELF" or head[5] not in (1, 2):
        return None
    return int.from_bytes(head[18:20], "little" if head[5] == 1 else "big")


def division_matchers(machine):
    """(is_division(line), is_routine(name)) for objdump -d output of that ELF
    machine: whether a line is an integer division -- an instruction, or a call
    to a division routine -- and whether a function is itself one. The listing
    below and pq_verify.reach use the same two, so they cannot disagree."""
    insn = re.compile(r"\s(?:%s)\s" % DIVISION_INSNS[machine])
    call = re.compile(r"<(?:%s)(?:@plt)?>" % DIVISION_ROUTINE)
    routine = re.compile(r"(?:%s)$" % DIVISION_ROUTINE)
    return (lambda line: bool(insn.search(line) or call.search(line))), routine.match


def divisions_in(disassembly, machine):
    """{function: count} of the integer divisions in objdump -d output for
    that ELF machine: division instructions and calls to a division routine."""
    is_div, is_routine = division_matchers(machine)
    out, fn = {}, "?"
    for line in disassembly.splitlines():
        m = re.match(r"^[0-9a-f]+ <(.+)>:$", line)
        if m:
            fn = m.group(1)
            if is_routine(fn):
                out[fn] = 1
        elif is_div(line):
            out[fn] = out.get(fn, 0) + 1
    return out


def _disassemble(lib):
    """(objdump -d text, machine, None), or (None, machine, why) when the
    library cannot be disassembled -- so the division listing and the
    reachability refinement share one objdump pass and one set of reasons."""
    machine = elf_machine(lib)
    if machine is None:
        return None, None, "not an ELF file"
    if machine not in DIVISION_INSNS:
        return None, machine, (f"pq-verify does not know the division instructions "
                               f"of this architecture (ELF machine {machine})")
    if not shutil.which("objdump"):
        return None, machine, "objdump not found"
    try:
        # An absolute path: a relative one starting with "-" is an option.
        p = subprocess.run(["objdump", "-d", "--no-show-raw-insn", os.path.abspath(lib)],
                           capture_output=True, text=True)
    except OSError as exc:
        return None, machine, f"objdump could not run: {exc}"
    if p.returncode != 0 or "Disassembly of section" not in p.stdout:
        why = (p.stderr.strip().splitlines() or ["no code"])[-1]
        return None, machine, f"objdump could not disassemble it: {why}"
    return p.stdout, machine, None


def division_listing(lib):
    """({function: count}, None): every function of the library with an
    integer division in it (objdump). (None, why) when no list could be made,
    so that an absent list is never read as an empty one. Not a verdict:
    memcheck cannot see instruction timing, and a division on public data is
    harmless. A reviewer's list."""
    text, machine, why = _disassemble(lib)
    if text is None:
        return None, why
    return divisions_in(text, machine), None


def division_note(ct):
    """The report's line on a constant-time result's division list."""
    divs = ct.get("divisions")
    if divs:
        how = ("operands checked at run time, below"
               if (ct.get("division_check") or {}).get("checked") else
               "not checked for timing")
        return f"integer divisions ({how}): {', '.join(sorted(divs))}"
    if divs is None:
        return f"integer divisions: not listed ({ct.get('divisions_not_listed') or 'no list made'})"
    return "integer divisions: none in the library's code"


def division_check_note(ct):
    """The report's line on the secret-division check (PQV013), or None when
    there was no division to check (division_note already says so)."""
    dc = ct.get("division_check")
    if not dc or dc.get("sites") == 0:
        return None
    if not dc.get("checked"):
        return f"secret-division check (PQV013): not run: {dc.get('why')}"
    parts = []
    for op, r in dc.get("ops", {}).items():
        if r.get("not_verified"):
            parts.append(f"{op}: cannot verify: {r['not_verified']}")
            continue
        n = len(r["executed"])
        s = f"{op}: {n} of {dc['sites']} division site(s) executed while secrets were live"
        s += (f", secret operand at {', '.join(r['secret'])}" if r.get("secret")
              else ", no secret operand" if n else "")
        if r.get("capped"):
            s += (f" (the first {dc['max_checks']} executions of "
                  f"{', '.join(r['capped'])} checked)")
        parts.append(s)
    return "secret-division check (PQV013, shadow registers via vgdb): " + "; ".join(parts)


def reachability_note(ct):
    """The report's line on which divisions are reachable from the secret-input
    entry points, or None when no reachability was computed. A review pointer,
    never a verdict: the lower-bound caveat is spelled out when it applies."""
    r = ct.get("division_reachability")
    if not r:
        return None
    from .reach import incomplete_reason
    reached = sorted(r["reachable_divisions"])
    others = len(ct.get("divisions") or {}) - len(reached)
    why = incomplete_reason(r)
    tail = (f" {why[0].upper()}{why[1:]}, so this is a lower bound, not proof the rest "
            f"are unreachable." if why else "")
    if reached:
        more = f"; {others} more present but not reached" if others > 0 else ""
        return (f"reachable from the secret-input path: {', '.join(reached)} "
                f"-- the divisions a timing reviewer must weigh{more}.{tail}")
    return ("no integer division is reachable from the secret-input path through "
            "resolved calls" + (f" ({others} present elsewhere)" if others else "")
            + "." + tail)


def division_fields(lib, entries=None):
    """The division listing's keys in a constant-time result. When `entries`
    (the audited secret-input entry symbols -- encaps/decaps, or sign) are
    given, add `division_reachability`: which of those divisions are reachable
    from the entry points through calls objdump could resolve (pq_verify.reach).
    """
    text, machine, why = _disassemble(lib)
    divs = None if text is None else divisions_in(text, machine)
    fields = {"divisions": divs, "divisions_not_listed": why}
    if entries and text is not None:
        from . import reach
        r = reach.classify(text, machine, entries, divs)
        if r is not None:
            fields["division_reachability"] = r
    return fields


def run_kem(lib, param_set, kp, enc, dec, iterations=4, timeout=600):
    """{'stages': {op: (passed, 1)}, 'leaks': {op: [...]}, 'failed': {op:
    why}, 'not_applicable': {...}, 'divisions': {...} or None,
    'divisions_not_listed': why or None, 'division_reachability': {...}
    (pq_verify.reach), 'selftest': bool} -- or raises Unavailable.

    An operation whose run under memcheck crashed, failed or did not finish,
    or whose report memcheck left unreadable, fails its own stage and says
    why in 'failed'; the others keep their results. It used to raise, which
    lost the whole audit, NIST results and all. So does an operation the
    secret-division check could not cover (_division_check). Unavailable
    stays what it says: the tools, or memcheck's self-test, are not there."""
    why = available()
    if why:
        raise Unavailable(why)
    from .core import _KEM_SIZES
    ek_n, dk_n, ct_n, _ = _KEM_SIZES[param_set]
    work = tempfile.mkdtemp(prefix="pqv-ct-")
    try:
        exe = _driver(work)
        base = [lib, kp, enc, dec, str(ek_n), str(dk_n), str(ct_n),
                str(_RANK[param_set]), str(iterations)]
        try:
            st = _run(exe, ["selftest", *base], work, "selftest", timeout)
        except (RuntimeError, OSError, ET.ParseError, subprocess.TimeoutExpired) as exc:
            raise Unavailable(f"memcheck's self-test did not run: {exc}") from exc
        if not SELFTEST_KINDS <= {kind for kind, _ in st}:
            raise Unavailable(SELFTEST_MISSED)
        stages, leaks, failed = {}, {}, {}
        for op in OPS:
            try:
                found = _attribute(_run(exe, [op, *base], work, op, timeout), lib)
            except subprocess.TimeoutExpired as exc:
                stages[op], leaks[op] = (0, 1), []
                failed[op] = f"the run under memcheck did not finish within {exc.timeout:g} s"
                continue
            except RuntimeError as exc:
                stages[op], leaks[op] = (0, 1), []
                failed[op] = f"the run under memcheck failed: {exc}"
                continue
            except (OSError, ET.ParseError) as exc:      # missing, or cut short
                stages[op], leaks[op] = (0, 1), []
                failed[op] = f"the run under memcheck failed: its report could not be read ({exc})"
                continue
            stages[op] = (int(not found), 1)
            leaks[op] = [{"kind": KINDS[k], "function": f, "count": n}
                         for (k, f), n in sorted(found.items())]
        div = _division_check(lib, work, base, stages, leaks, failed, timeout)
        return {"stages": stages, "leaks": leaks, "failed": failed, "selftest": True,
                "division_check": div,
                "not_applicable": {
                    "keyGen": "the public matrix seed is derived from the secret seed "
                              "and rejection-sampled; libraries declassify it "
                              "internally, which a black-box check cannot"},
                **division_fields(lib, entries=[enc, dec]), "iterations": iterations,
                "tool": subprocess.run(["valgrind", "--version"], capture_output=True,
                                       text=True).stdout.strip()}
    finally:
        shutil.rmtree(work, ignore_errors=True)


DIVISION_KIND = "secret operand of an integer division"


def _division_check(lib, work, base, stages, leaks, failed, timeout):
    """The secret-division check (pq_verify.ct_div, PQV013) on every
    operation memcheck could run. A division that took a secret operand
    while secrets were live fails that operation's stage, as a memcheck leak
    does. Returns what the report says: whether it ran and, if not, why."""
    from . import ct_div
    text, machine, why = _disassemble(lib)
    if text is None:
        return {"checked": False, "why": why}
    if machine != ct_div.X86_64:
        return {"checked": False,
                "why": (f"it reads x86-64 registers; the library is for ELF machine "
                        f"{machine}")}
    lib_sites = ct_div.sites(text)
    if not lib_sites:
        return {"checked": False, "sites": 0,
                "why": "the library's code has no integer division instruction"}
    why = ct_div.available()
    if why:
        return {"checked": False, "sites": len(lib_sites), "why": why}

    def not_verified(why):
        # Its own instrumentation failed after the check began: no operation
        # it was to cover is verified, but what memcheck found stands. It used
        # to raise, and every memcheck result, a finding among them, was lost
        # to "constant time: could not run".
        for op in OPS:
            if op in failed:
                continue
            stages[op] = (0, 1)
            if not leaks[op]:
                failed[op] = f"the secret-division check could not run: {why}"
        return {"checked": False, "sites": len(lib_sites), "why": why}

    try:
        exe = _driver(work, div=True)
    except (Unavailable, OSError) as exc:
        return not_verified(f"its driver could not be built: {exc}")
    exe_text, _, why = _disassemble(exe)
    if exe_text is None:
        return not_verified(f"its driver could not be disassembled: {why}")
    try:
        selftest = ct_div.selftest_site(exe_text)
    except ct_div.Unavailable as exc:
        return not_verified(str(exc))
    ops = {}
    for op in OPS:
        if op in failed:                    # memcheck's run of it already failed
            continue
        try:
            res = ct_div.run(exe, [op, *base], lib_sites, selftest, timeout=timeout)
        except (ct_div.Unavailable, OSError) as exc:
            # The tools gone, or the system refusing a file or a process: this
            # operation is not verified (judge says so), the others go on.
            res = {"errors": [str(exc)], "selftest": [], "sites": {}}
        secret, why_not = ct_div.judge(res)
        recs = res.get("sites", {})
        ops[op] = {"executed": sorted(k for k, r in recs.items() if r.get("checked")),
                   "capped": sorted(k for k, r in recs.items() if r.get("capped")),
                   "secret": [s["site"] for s in secret]}
        if why_not:
            # Not checked is not a pass. A stage memcheck already failed keeps
            # its leaks; otherwise it fails saying why.
            ops[op]["not_verified"] = why_not
            stages[op] = (0, 1)
            if not leaks[op]:
                failed[op] = why_not
            continue
        if secret:
            stages[op] = (0, 1)
            leaks[op] += [{"kind": DIVISION_KIND, "function": s["fn"], "count": s["secret"],
                           "site": s["site"], "operand": " and ".join(s["what"]),
                           "checked": s["checked"]} for s in secret]
    return {"checked": True, "sites": len(lib_sites), "ops": ops,
            "max_checks": ct_div.MAX_CHECKS}


# ─────────────────────── Classic McEliece (not FIPS) ───────────────────────
# The NIST API takes no coins: encapsulation draws its error vector from
# randombytes(). The driver defines randombytes() and PQCLEAN_randombytes()
# (exported, so they interpose on a library's own) and installs itself through
# liboqs's OQS_randombytes_custom_algorithm when present; a call that draws no
# randomness through it is refused (exit 5), never reported clean. Key pairs
# and the valid ciphertexts come from the library itself, outside Valgrind:
# key generation is minutes per key under memcheck, and it is not checked.

MCE_DRIVER_C = r"""
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/memcheck.h>

typedef int (*enc_t)(uint8_t *, uint8_t *, const uint8_t *);
typedef int (*dec_t)(uint8_t *, const uint8_t *, const uint8_t *);
typedef void (*oqs_rng_t)(void (*)(uint8_t *, size_t));

static uint64_t st;
static int mark_secret;
static long calls;
static void fill(uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) {
        st ^= st << 13; st ^= st >> 7; st ^= st << 17;
        p[i] = (uint8_t)st;
    }
}
#define SECRET(p, n) VALGRIND_MAKE_MEM_UNDEFINED((p), (n))
#define PUBLIC(p, n) VALGRIND_MAKE_MEM_DEFINED((p), (n))
static volatile int sink;
@DISCARDED_READ@

int randombytes(uint8_t *out, size_t n) {
    fill(out, n);
    if (mark_secret) SECRET(out, n);
    calls++;
    return 0;
}
int PQCLEAN_randombytes(uint8_t *out, size_t n) { return randombytes(out, n); }
static void oqs_rng(uint8_t *out, size_t n) { randombytes(out, n); }

static uint8_t *slurp(const char *path, size_t n) {
    uint8_t *b = malloc(n);
    FILE *f = fopen(path, "rb");
    if (!f || fread(b, 1, n, f) != n) { fprintf(stderr, "read %s\n", path); exit(3); }
    fclose(f);
    return b;
}

/* mode lib enc dec pk_n sk_n ct_n pad_bits keys dir */
int main(int argc, char **argv) {
    if (argc != 11) { fprintf(stderr, "usage\n"); return 2; }
    const char *mode = argv[1];
    size_t pk_n = strtoul(argv[5], 0, 10), sk_n = strtoul(argv[6], 0, 10);
    size_t ct_n = strtoul(argv[7], 0, 10);
    unsigned pad = (unsigned)strtoul(argv[8], 0, 10);
    int keys = atoi(argv[9]);
    st = 0x9E3779B97F4A7C15ULL;
    if (!strcmp(mode, "selftest")) {
        uint8_t s[1]; fill(s, 1); SECRET(s, 1);
        if (s[0] & 1) sink = 1;               /* a branch: must be reported */
        discarded_read(s);                    /* a discarded secret-indexed read:
                                                 must be reported too */
        return 0;
    }
    void *h = dlopen(argv[2], RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr, "dlopen: %s\n", dlerror()); return 3; }
    enc_t enc = (enc_t)dlsym(h, argv[3]);
    dec_t dec = (dec_t)dlsym(h, argv[4]);
    if (!enc || !dec) { fprintf(stderr, "dlsym\n"); return 3; }
    oqs_rng_t custom = (oqs_rng_t)dlsym(h, "OQS_randombytes_custom_algorithm");
    if (custom) custom(oqs_rng);
    uint8_t *c = malloc(ct_n), *c2 = malloc(ct_n), ss[32];
    char path[4096];
    for (int k = 0; k < keys; k++) {
        snprintf(path, sizeof path, "%s/pk%d", argv[10], k);
        uint8_t *pk = slurp(path, pk_n);
        snprintf(path, sizeof path, "%s/sk%d", argv[10], k);
        uint8_t *sk = slurp(path, sk_n);
        snprintf(path, sizeof path, "%s/ct%d", argv[10], k);
        uint8_t *ct = slurp(path, ct_n);
        if (!strcmp(mode, "encaps")) {
            long before = calls;
            mark_secret = 1;
            if (enc(c, ss, pk)) { fprintf(stderr, "encaps failed\n"); return 4; }
            mark_secret = 0;
            if (calls == before) { fprintf(stderr, "no randomness through the driver\n"); return 5; }
            PUBLIC(c, ct_n); PUBLIC(ss, 32);
        } else {
            fill(c2, ct_n);
            if (pad) c2[ct_n - 1] &= (uint8_t)((1u << pad) - 1);
            SECRET(sk, sk_n);
            if (dec(ss, ct, sk)) { fprintf(stderr, "decaps failed\n"); return 4; }
            PUBLIC(ss, 32);
            if (dec(ss, c2, sk)) { fprintf(stderr, "decaps (implicit rejection) failed\n"); return 4; }
            PUBLIC(ss, 32); PUBLIC(sk, sk_n);
        }
        free(pk); free(sk); free(ct);
    }
    return 0;
}
"""
MCE_DRIVER_C = MCE_DRIVER_C.replace("@DISCARDED_READ@", DISCARDED_READ_C)
MCE_OPS = ("encaps", "decaps")


def _parse_origins(path):
    """[(kind, [frames], [origin frames])]: the origin is the stack that made
    the value secret (a client request: the driver's marking, or the
    randomness it handed the library)."""
    out = []
    root = ET.parse(path).getroot()
    for err in root.iter("error"):
        kind = err.findtext("kind")
        if kind not in KINDS:
            continue
        stacks = err.findall("stack")
        fr = [[(f.findtext("fn") or "??", f.findtext("obj") or "") for f in st.findall("frame")]
              for st in stacks]
        out.append((kind, fr[0] if fr else [], fr[1] if len(fr) > 1 else []))
    return out


def _classify(errors, lib):
    """Split memcheck's reports into leaks and the sampler's.

    A report inside the library function that drew the random bytes it
    depends on (the first library frame of its origin that is not a
    randombytes wrapper) is the error vector's sampler: listed, not judged.
    Its range and repetition checks are rejection sampling, which the
    submitters' code declassifies (crypto_declassify, a no-op in a build),
    and memcheck, which does not follow branches, then also taints what the
    function computes after them -- GCC reuses the register holding the
    rejection flag, provably zero once the loop exits, as a later loop's
    counter or index. A real leak in the sampler's own construction of the
    error vector would land in the same list. Everything else -- any report
    outside the sampler, or in a library without symbols -- is a leak."""
    real = os.path.realpath(lib)

    def inlib(frames):
        return [fn for fn, o in frames if o and os.path.realpath(o) == real]
    leaks, sampling = {}, {}
    for kind, frames, origin in errors:
        mine = inlib(frames)
        where = mine[0] if mine else (frames[0][0] if frames else "??")
        drew = next((fn for fn in inlib(origin) if "randombytes" not in fn.lower()), None)
        excused = bool(drew) and where == drew and where not in ("??", "")
        bucket = sampling if excused else leaks
        bucket[(kind, where)] = bucket.get((kind, where), 0) + 1
    return leaks, sampling


def run_mceliece(lib, param_set, enc, dec, material, timeout=1800):
    """Classic McEliece Encaps and Decaps under memcheck. `material` is
    [(pk, sk, ct)] made by the library itself. -> {'stages': {op: (p, 1)},
    'leaks': {op: [...]}, 'sampling': {op: [...]}, 'not_applicable': {...},
    'divisions', 'divisions_not_listed', 'division_reachability', 'selftest',
    'tool'} -- or raises Unavailable."""
    why = available()
    if why:
        raise Unavailable(why)
    from .mceliece import Params
    P = Params(param_set)
    work = tempfile.mkdtemp(prefix="pqv-ct-mce-")
    try:
        src = os.path.join(work, "pqv_ct_mce.c")
        exe = os.path.join(work, "pqv_ct_mce")
        with open(src, "w") as fh:
            fh.write(MCE_DRIVER_C)
        cc = shutil.which("cc") or shutil.which("gcc")
        p = subprocess.run([cc, "-O1", "-g", "-rdynamic", "-o", exe, src, "-ldl"],
                           capture_output=True, text=True)
        if p.returncode:
            raise Unavailable(f"the driver did not build: {p.stderr.strip()[-300:]}")
        for k, (pk, sk, ct) in enumerate(material):
            for name, data in (("pk", pk), ("sk", sk), ("ct", ct)):
                with open(os.path.join(work, f"{name}{k}"), "wb") as fh:
                    fh.write(data)
        pad = P.mt % 8 if P.padded else 0
        base = [lib, enc, dec, str(P.pk_bytes), str(P.sk_bytes), str(P.ct_bytes),
                str(pad), str(len(material)), work]
        st = _parse(_run_or_refuse(exe, ["selftest", *base], work, "selftest", timeout))
        if not SELFTEST_KINDS <= {kind for kind, _ in st}:
            raise Unavailable(SELFTEST_MISSED)
        stages, leaks, sampling = {}, {}, {}
        for op in MCE_OPS:
            found, excused = _classify(
                _parse_origins(_run_or_refuse(exe, [op, *base], work, op, timeout)), lib)
            stages[op] = (int(not found), 1)
            leaks[op] = [{"kind": KINDS[k], "function": f, "count": n}
                         for (k, f), n in sorted(found.items())]
            sampling[op] = [{"kind": KINDS[k], "function": f, "count": n}
                            for (k, f), n in sorted(excused.items())]
        return {"stages": stages, "leaks": leaks, "sampling": sampling, "selftest": True,
                "not_applicable": {
                    "keyGen": "key generation retries when an attempt fails (a "
                              "polynomial that is not irreducible, repeated support "
                              "elements, a matrix that is not systematic); the "
                              "submitters declassify those comparisons, which a "
                              "black-box check cannot tell from a leak, and it takes "
                              "minutes per key under memcheck"},
                **division_fields(lib, entries=[enc, dec]), "keys": len(material),
                "tool": subprocess.run(["valgrind", "--version"], capture_output=True,
                                       text=True).stdout.strip()}
    finally:
        shutil.rmtree(work, ignore_errors=True)


def _run_or_refuse(exe, args, work, tag, timeout):
    """Run under memcheck; return the XML path. A driver that could not
    exercise the library (no randomness through it, a failed call) raises
    Unavailable: silence from a call that did not run is not a pass."""
    xml = os.path.join(work, f"memcheck-{tag}.xml")
    cmd = ["valgrind", "--tool=memcheck", *MEMCHECK, "--xml=yes", f"--xml-file={xml}",
           exe, *args]
    p = run_group(cmd, timeout=timeout)
    if p.returncode:
        last = (p.stderr or "").strip().splitlines()[-1:] or [""]
        raise Unavailable(f"the {tag} driver could not exercise the library "
                          f"(exit {p.returncode}): {last[0]}")
    return xml
