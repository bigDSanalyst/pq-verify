"""Audit an implementation through a Crucible-protocol harness.

Crucible (github.com/symbolicsoft/crucible, Apache-2.0) drives ML-KEM and
ML-DSA implementations in any language through a small program -- a harness
-- that speaks JSON lines over stdin/stdout. Harnesses exist for Go's
crypto/mlkem, CIRCL, Bouncy Castle, libcrux, AWS-LC, wolfCrypt, liboqs, the
Zig standard library and more. pq-verify speaks the same protocol, so any of
them can be audited here, unchanged, with pq-verify's vectors and verdicts:

    ML-KEM   keyGen / encaps / decaps byte-exact against NIST's ACVP vectors,
             NIST's invalid encapsulation and decapsulation keys (FIPS 203
             §7.2/§7.3), and the Wycheproof/CCTV edge cases
    ML-DSA   NIST's keyGen, sigGen and sigVer for every interface the
             protocol can carry, Wycheproof's edge cases, and a HashML-DSA
             signature made and verified through the harness for each of the
             twelve pre-hash functions (preHashVerify; NIST's sigVer vectors
             hold a valid one for only three)

Protocol (Crucible's README, "Harness Protocol"): the harness prints a
handshake {"implementation", "functions"}; each request is
{"function", "inputs" (hex), "params"}; each reply is {"outputs" (hex)},
{"error"} or {"unsupported": true}.
  ML_KEM_KeyGen  randomness = d || z (64), param_set  -> ek, dk
  ML_KEM_Encaps  ek, randomness = m (32)              -> c, K
  ML_KEM_Decaps  c, dk                                -> K
  ML_DSA_KeyGen  seed (32), param_set                 -> pk, sk
  ML_DSA_Sign    sk, message = M', rnd (32)           -> signature
  ML_DSA_Verify  pk, message = M', signature          -> valid ("01"/"00")
ML-DSA's "message" is FIPS 204's M' (Sign_internal / Verify_internal), so
pq-verify formats M' itself and sends NIST's internal, pure and pre-hash
cases through it. External mu has no route and is not applicable.

What a verdict here binds to. A harness is a separate program wrapping a
library; pq-verify hashes the harness executable, not the library behind
it, and a failure can sit in the harness's wiring as well as in the library.
The report says both.

Five rules keep a harness from producing a false pass:
  * A harness that crashes, hangs, breaks the protocol, or answers
    "unsupported" for a function it advertised ends the audit: CANNOT
    VERIFY. It is never read as the library refusing an input -- which, for
    the invalid-input checks, would have scored as a pass. Breaking the
    protocol includes any reply that is not one JSON object of its shape:
    unparseable or too deeply nested, outputs that are not an object of hex
    strings, or a line over MAX_REPLY_BYTES.
  * Determinism is tested, not assumed. Crucible's harnesses differ: some
    ignore the seed. Each operation is asked twice with the same inputs. Two
    different results, and nothing else, make its byte-exact checks not
    applicable, with the reason, never a pass. What such a harness makes is
    checked all the same, by the operation published answers do score (stage
    roundTrip): its own key pairs have to open what it encapsulates to them,
    to the same shared secret, and its own signatures have to verify. An ML-DSA
    library can still agree with itself on keys that are not FIPS 204's: they
    have to be of its lengths, and one of NIST's has to sign as well.
  * Signer and verifier may be wrong alike. Where NIST's ML-DSA cases cannot
    all be sent, because the signer draws its own rnd or takes no expanded key,
    or the harness carries no context, the verifier has to accept NIST's own
    signatures as well (stage sigGenVerify).
  * A library that keeps its private keys as seeds is not known by its
    refusals alone. NIST's keys, which are expanded, do not apply to it only
    if its own are as long as a seed (64 bytes for ML-KEM, 32 for ML-DSA), it
    takes a published seed or KeyGen gives back the one it was sent, and it
    refuses every one of NIST's. Its Decaps or Sign then has to give
    Wycheproof's published answers for seeds (stages decapsSeed and
    sigGenSeed), whatever else the audit leaves out.
  * An "error" reply is a refusal, as a nonzero return is for a C library.

The verdict follows from each stage's outcome (pq_verify.verdict), and from
RUN below where the run itself did not hold: a harness that died, or that
could not be stopped cleanly.
"""
import copy as _copy
import json as _json
import os as _os
import queue as _queue
import shlex as _shlex
import shutil as _shutil
import signal as _signal
import subprocess as _sp
import threading as _threading

from . import coverage as _coverage, verdict as _verdict
from .display import shown

DEFAULT_CALL_TIMEOUT = 60          # seconds per request
# The run as a whole, among the stages' outcomes only when it could not be
# made, ended or confirmed: cannot_check, and the result's 'reason' says why.
RUN = "run"
# A reply carries at most a few keys and a signature: tens of kilobytes in
# hex. A longer line is a protocol break, not something to buffer.
MAX_REPLY_BYTES = 1 << 20
# What an ML-DSA harness is asked first: M' for "pq-verify", with no context.
PROBE_SEED, PROBE_MESSAGE = bytes(range(32)), b"\x00\x00pq-verify"
_TOO_LONG = object()


class HarnessDied(BaseException):
    """The harness crashed, hung, or broke the protocol. A BaseException on
    purpose: the vector runners read any Exception from a backend as the
    library refusing the input, and a dead harness must never score as a
    refusal."""


class Refused(Exception):
    """The harness answered {"error": ...}: the implementation refused."""


class Harness:
    """A running Crucible-protocol harness."""

    def __init__(self, argv, timeout=DEFAULT_CALL_TIMEOUT):
        self.argv = list(argv)
        self.timeout = timeout
        self.calls = 0
        try:
            self.proc = self._spawn()
        except OSError as exc:
            raise HarnessDied(f"cannot start the harness: {exc}") from None
        self._lines = _queue.Queue()
        t = _threading.Thread(target=self._pump, daemon=True)
        t.start()
        try:
            self._before_handshake()
        except HarnessDied as exc:
            self._abandon(str(exc))
        try:
            hs = self._read("the handshake")
        except HarnessDied as exc:
            self._abandon(str(exc))     # and whatever it had started
        functions = hs.get("functions") if isinstance(hs, dict) else None
        if not isinstance(hs, dict) or "implementation" not in hs \
                or not isinstance(functions, (list, type(None))):
            self._abandon(f"the first line is not a handshake: {str(hs)[:120]}")
        self.implementation = str(hs["implementation"])
        self.functions = [str(f) for f in functions or []]

    def _spawn(self):
        # A process group of its own, so close() stops the harness and
        # anything it started (a wrapper script's child, say) together.
        return _sp.Popen(self.argv, stdin=_sp.PIPE, stdout=_sp.PIPE,
                         stderr=_sp.DEVNULL, bufsize=0, start_new_session=True)

    def _before_handshake(self):
        """What a subclass exchanges with its harness before the handshake."""

    def _pump(self):
        while True:
            line = self.proc.stdout.readline(MAX_REPLY_BYTES + 1)
            if not line:
                break
            if len(line) > MAX_REPLY_BYTES:
                self._lines.put(_TOO_LONG)
                return
            self._lines.put(line)
        self._lines.put(None)

    def _next_line(self):
        """The next line, None once the harness is gone, or _queue.Empty at
        the time limit. The harness's exit is watched as well as its output:
        a process it started can hold its stdout open after it has died, and
        the end of the output then never comes."""
        import time as _time
        end = None if self.timeout is None else _time.monotonic() + self.timeout
        gone = False
        while True:
            left = None if end is None else end - _time.monotonic()
            if left is not None and left <= 0:
                raise _queue.Empty
            try:
                return self._lines.get(timeout=0.2 if left is None else min(0.2, left))
            except _queue.Empty:
                if gone:
                    return None          # exited, and nothing more came
                gone = self.proc.poll() is not None

    def _read(self, what):
        try:
            line = self._next_line()
        except _queue.Empty:
            self.close()
            raise HarnessDied(f"no answer to {what} within {self.timeout} s") from None
        if line is None:
            code = self.proc.wait()
            raise HarnessDied(f"the harness exited (status {code}) during {what}")
        if line is _TOO_LONG:
            self.close()
            raise HarnessDied(f"the reply to {what} is longer than {MAX_REPLY_BYTES} bytes")
        try:
            return _json.loads(line)
        except (ValueError, RecursionError):
            # RecursionError: JSON nested deeper than the parser goes. Like
            # any reply that is not the protocol's, it ends the audit; were it
            # to escape as an ordinary exception, a vector runner would read
            # it as the library refusing the input.
            self.close()
            raise HarnessDied(f"not JSON in reply to {what}: {line[:120]!r}") from None

    def call(self, function, inputs=None, params=None):
        """outputs as bytes; Refused on an error reply; HarnessDied otherwise."""
        req = {"function": function,
               "inputs": {k: bytes(v).hex() for k, v in (inputs or {}).items()}}
        if params:
            req["params"] = params
        try:
            self.proc.stdin.write((_json.dumps(req) + "\n").encode())
            self.proc.stdin.flush()
        except (BrokenPipeError, OSError):
            raise HarnessDied(f"the harness closed its input before {function}") from None
        self.calls += 1
        r = self._read(function)
        if not isinstance(r, dict):
            raise HarnessDied(f"reply to {function} is not an object")
        if r.get("unsupported"):
            raise HarnessDied(f"the harness answered 'unsupported' for {function}, "
                              f"which it advertised")
        if r.get("error"):
            raise Refused(str(r["error"])[:200])
        outputs = r.get("outputs")
        if outputs is None:
            outputs = {}
        if not isinstance(outputs, dict):
            raise HarnessDied(f"reply to {function} has outputs that are not an object")
        try:
            return {k: bytes.fromhex(v) for k, v in outputs.items()}
        except (ValueError, TypeError):
            raise HarnessDied(f"reply to {function} has non-hex outputs") from None

    def need(self, *functions):
        missing = [f for f in functions if f not in self.functions]
        if missing:
            raise HarnessDied(f"the harness does not advertise {', '.join(missing)}")

    def _abandon(self, why):
        """Stop a harness that did not start, then raise HarnessDied(why). An
        error stopping it is added to the reason, never put in its place: it
        used to replace the reason, and escape the audit as a traceback."""
        try:
            self.close()
        except (OSError, _sp.TimeoutExpired) as exc:
            why = f"{why}; and it could not be stopped cleanly: {exc}"
        raise HarnessDied(why) from None

    def close(self):
        try:
            self.proc.stdin.close()
        except OSError:
            pass
        try:
            self.proc.wait(timeout=5)
        except _sp.TimeoutExpired:
            pass
        # The harness leads its own process group (start_new_session): end
        # the group, so no process the harness started in it outlives the
        # audit.
        try:
            _os.killpg(self.proc.pid, _signal.SIGKILL)
        except (ProcessLookupError, PermissionError, AttributeError):
            pass
        self.proc.kill()
        self.proc.wait()


def _out(outs, key, function):
    if key not in outs:
        raise HarnessDied(f"{function} returned no '{key}'")
    return outs[key]


# ─────────────────────────────── ML-KEM ───────────────────────────────

class HarnessKEM:
    """The edge-case backend contract (pq_verify.edge) over a harness."""
    fixed_buffers = False           # a harness takes any length; it may refuse

    def __init__(self, h, param_set):
        self.h = h
        self.ps = int(param_set.rsplit("-", 1)[1])
        self.seed_dk = False        # its own dk is the 64-byte seed d || z
        self.expanded_dk = True     # held to the answers for an expanded dk
        self.exact_keygen = True    # held to the answer for the seed it is given
        self.exact_encaps = True

    def accepts(self, kind, args, expected):
        """Edge cases this library can be handed. One that keeps its
        decapsulation keys as seeds may take no expanded key. One that draws
        its own randomness has no answer to compare with for a seed it
        ignores; that it refuses an invalid key takes no seed, and is asked."""
        if kind == "decaps":
            return self.expanded_dk
        if kind == "encaps":
            return self.exact_encaps or expected is None
        if kind == "keygen":
            return self.exact_keygen
        return self.exact_keygen or self.seed_dk    # Decaps, with a key as its seed

    def keygen(self, d, z):
        o = self.h.call("ML_KEM_KeyGen", {"randomness": d + z}, {"param_set": self.ps})
        return _out(o, "ek", "ML_KEM_KeyGen"), _out(o, "dk", "ML_KEM_KeyGen")

    def keygen_seed(self, seed):
        return self.keygen(seed[:32], seed[32:])

    def encaps(self, ek, m):
        o = self.h.call("ML_KEM_Encaps", {"ek": ek, "randomness": m})
        return _out(o, "c", "ML_KEM_Encaps"), _out(o, "K", "ML_KEM_Encaps")

    def decaps(self, dk, c):
        return _out(self.h.call("ML_KEM_Decaps", {"c": c, "dk": dk}), "K", "ML_KEM_Decaps")


def _deterministic(f, *args):
    """False only if two calls with the same inputs gave two results: that is
    what excuses a harness from NIST's answers. A refusal is no result, and
    what the harness refuses is scored against them."""
    try:
        return f(*args) == f(*args)
    except Refused:
        return True


def fresh_kem_sets(param_set, seed, count):
    """NIST's two ML-KEM sets, rebuilt from `seed`: the same layout, inputs
    nobody has seen, and the answers pq-verify's reference computes now
    (pq_verify.fresh). FreshError if that reference is not installed."""
    from . import fresh as _fresh
    questions, expected = _fresh.build(param_set, seed, count)
    sets = {}
    for q in questions:
        exp = expected[q["suite"]]
        sets[q["suite"]] = {"testGroups": [
            dict(g, tests=[dict(t, **exp[t["tcId"]]) for t in g["tests"]])
            for g in q["testGroups"]]}
    return sets["ML-KEM-keyGen-FIPS203"], sets["ML-KEM-encapDecap-FIPS203"]


def run_kem(h, param_set, load, edge=True, accumulated=0, fresh=None):
    """`fresh` is (seed, tests per group) or None. Returns (tally, na,
    failures, det, outcomes): what each stage counted, what does not apply
    and why, and the outcome of each stage, lost ones included
    (pq_verify.verdict)."""
    from .core import _kem_stages
    from .edge import KEM_STAGES, SEED_STAGE, kem_seeds, run_kem as edge_kem
    h.need("ML_KEM_KeyGen", "ML_KEM_Encaps", "ML_KEM_Decaps")
    b = HarnessKEM(h, param_set)
    # A harness that hands its inputs to fixed-size C buffers (pq-verify's own
    # contained worker) cannot be given an input of another length.
    b.fixed_buffers = bool(getattr(h, "fixed_buffers", False))
    tally, na, failures = {}, {}, []

    def rec(stage, ok, case, why):
        p, t = tally.get(stage, (0, 0))
        tally[stage] = (p + int(ok), t + 1)
        if not ok and len(failures) < 50:
            failures.append({"stage": stage, "case": case, "detail": why})

    def skip(stage, why):
        c, _ = na.get(stage, (0, why))
        na[stage] = (c + 1, why)

    kg = load("ML-KEM-keyGen-FIPS203", "internalProjection.json")
    ed = load("ML-KEM-encapDecap-FIPS203", "internalProjection.json")
    d0, z0 = bytes(range(32)), bytes(range(32, 64))
    try:
        ek0, dk0 = b.keygen(d0, z0)
    except Refused as exc:
        raise HarnessDied(f"the harness refuses {param_set} key generation "
                          f"({exc}); nothing can be checked") from None
    det_kg = _deterministic(b.keygen, d0, z0)
    # Asked with a key of NIST's: one of the harness's own may be wrong, and
    # its refusal would say nothing about randomness.
    ek1, m1 = next(((bytes.fromhex(t["ek"]), bytes.fromhex(t["m"]))
                    for g in ed["testGroups"] if g.get("parameterSet") == param_set
                    and g.get("function") == "encapsulation" for t in g["tests"]),
                   (ek0, bytes(32)))
    det_en = _deterministic(b.encaps, ek1, m1)
    # A harness may wrap a library whose API takes no seed, and NIST's answers
    # then do not apply to what it makes. pq-verify's contained worker wraps
    # nothing: it calls the derandomised functions themselves, which take the
    # seed as an argument and the expanded decapsulation key. A library that
    # ignores its seed there is wrong, as --audit-kem finds it, and nothing it
    # answers makes a check not applicable.
    derandomised = bool(getattr(h, "derandomised", False))
    b.exact_keygen = det_kg or derandomised
    b.exact_encaps = det_en or derandomised
    exact = b.exact_keygen and b.exact_encaps

    def takes(keys):
        """Whether Decaps answers for any of these (dk, c)."""
        for dk, c in keys:
            try:
                b.decaps(dk, c)
                return True
            except Refused:
                pass
        return False

    # FIPS 203 §7.1 lets an implementation keep the decapsulation key as its
    # seed d || z (Go's crypto/mlkem and BoringSSL do): 64 bytes, which no
    # expanded key is. NIST's decapsulation vectors carry only the expanded
    # key. They are not applicable to a library whose own keys are seeds, if
    # it refuses every one of NIST's: its Decaps is then held to the answers
    # published for seeds, whatever else the audit leaves out (SEED_STAGE).
    if len(dk0) == 64 and not derandomised:
        b.seed_dk = dk0 == d0 + z0 or takes(kem_seeds(param_set))
        b.expanded_dk = not b.seed_dk or takes(
            (bytes.fromhex(t["dk"]), bytes.fromhex(t["c"])) for g in ed["testGroups"]
            if g.get("parameterSet") == param_set and g.get("function") == "decapsulation"
            for t in g["tests"] if "dk" in t and "c" in t)
    why_seed = ("the library keeps decapsulation keys in seed form (d || z, FIPS 203 "
                "§7.1) and refused all of NIST's, which are expanded; Wycheproof's "
                f"seeds check its Decaps instead ({SEED_STAGE})")
    why_kg = "the harness ignores the key-generation randomness (two calls, two results)"
    why_en = "the harness ignores the encapsulation randomness (two calls, two results)"

    def vectors(kg, ed, pre="", ref="NIST"):
        for g in kg["testGroups"]:
            if g.get("parameterSet") != param_set:
                continue
            for t in g["tests"]:
                if not b.exact_keygen:
                    skip(pre + "keyGen", why_kg)
                    continue
                try:
                    d, z = bytes.fromhex(t["d"]), bytes.fromhex(t["z"])
                    ek, dk = b.keygen(d, z)
                    want_dk = d + z if b.seed_dk else bytes.fromhex(t["dk"])
                    ok = ek.hex().upper() == t["ek"].upper() and dk == want_dk
                    rec(pre + "keyGen", ok, f"tcId {t['tcId']}",
                        f"ek differs from {ref}, or dk is not d || z" if b.seed_dk
                        else f"ek or dk differs from {ref}")
                except Refused as exc:
                    rec(pre + "keyGen", False, f"tcId {t['tcId']}", f"refused: {exc}")
        for g in ed["testGroups"]:
            if g.get("parameterSet") != param_set:
                continue
            fn = g.get("function")
            for t in g["tests"]:
                case = f"tcId {t['tcId']}"
                if fn == "encapsulation":
                    if not b.exact_encaps:
                        skip(pre + "encaps", why_en)
                        continue
                    try:
                        c, K = b.encaps(bytes.fromhex(t["ek"]), bytes.fromhex(t["m"]))
                        ok = (c.hex().upper() == t["c"].upper()
                              and K.hex().upper() == t["k"].upper())
                        rec(pre + "encaps", ok, case, f"c or K differs from {ref}")
                    except Refused as exc:
                        rec(pre + "encaps", False, case, f"refused a valid key: {exc}")
                elif fn == "decapsulation":
                    if "dk" not in t or "c" not in t or "k" not in t:
                        # not a pass: it could not be run, as --audit-kem says
                        rec("decapsSkipped", False, case, "a vector without its dk, c or k")
                        continue
                    if not b.expanded_dk:
                        skip(pre + "decaps", why_seed)
                        continue
                    try:
                        K = b.decaps(bytes.fromhex(t["dk"]), bytes.fromhex(t["c"]))
                        rec(pre + "decaps", K.hex().upper() == t["k"].upper(), case,
                            f"K differs from {ref}")
                    except Refused as exc:
                        rec(pre + "decaps", False, case, f"refused: {exc}")
                elif fn in ("encapsulationKeyCheck", "decapsulationKeyCheck"):
                    stage = "ekCheck" if fn == "encapsulationKeyCheck" else "dkCheck"
                    if stage == "dkCheck" and not b.expanded_dk:
                        skip(pre + "dkCheck", why_seed)
                        continue
                    try:
                        if stage == "ekCheck":
                            b.encaps(bytes.fromhex(t["ek"]), bytes(32))
                        else:
                            b.decaps(bytes.fromhex(t["dk"]), bytes(_ct_len(param_set)))
                        accepted = True
                    except Refused:
                        accepted = False
                    want = bool(t["testPassed"])
                    rec(pre + stage, accepted == want, case,
                        "accepted an invalid key" if accepted else "refused a valid key")

    # The stages this audit requires, besides NIST's (coverage.require below)
    # and those of the fresh questions, which are NIST's again. Each is named,
    # so one that never ran is not run, not absent.
    required, no_case = [], set()
    vectors(kg, ed)
    if not exact:
        required.append("roundTrip")
        _kem_round_trips(b, param_set, rec)
    asked = False
    if fresh:
        # Inputs nobody has seen, answers computed here and now: a library
        # that looks NIST's published answers up has nothing to look up.
        from .fresh import FreshError
        seed, count = fresh
        try:
            vectors(*fresh_kem_sets(param_set, seed, count), pre="fresh:",
                    ref="pq-verify's reference on a fresh input")
            asked = True
        except FreshError as exc:
            # Not asked is not checked. The verdict stands on what did run,
            # but the run is degraded: the integrity report names what was
            # skipped and why, and --require-full-coverage fails it.
            from .core import DEGRADED
            na["fresh"] = (5 * count, str(exc))
            DEGRADED["skipped_checks"].append(f"{param_set} fresh questions")
            if exc.missing:
                DEGRADED["deps"].append(exc.missing)

    if edge or b.seed_dk:
        res = edge_kem(b, param_set, seeds_only=not edge)
        required += (KEM_STAGES if edge else ()) + ((SEED_STAGE,) if b.seed_dk else ())
        no_case |= set(res["stages_not_applicable"])
        for stage, (p, t) in res["stages"].items():
            tally[stage] = (p, t)
        failures.extend({"stage": f["stage"], "case": f["case"], "detail": f["detail"]}
                        for f in res["failures"][:20])
        if res["not_applicable"]:
            why = [] if b.expanded_dk else [why_seed]
            if not exact:
                why.append("cases whose seed or randomness this harness ignores")
            na["edge"] = (res["not_applicable"],
                          "; ".join(why) or "inputs this harness cannot be handed")
    if accumulated:
        from . import accumulated as _acc
        required.append("accumulated")
        if not exact:
            na["accumulated"] = (1, "CCTV accumulated vectors need deterministic key "
                                    "generation and encapsulation")
        else:
            ok, why = _acc.run_kem(b, param_set, accumulated, seed_dk=b.seed_dk)
            tally["accumulated"] = (int(ok), 1)
            if not ok:
                failures.append({"stage": "accumulated", "case": f"{accumulated} cases",
                                 "detail": why})
    nist = _kem_stages(param_set)
    _coverage.require(tally, nist | {"fresh:" + s for s in nist if asked}, na)
    outcomes = _stage_outcomes(tally, na, required, no_case)
    return tally, na, failures, {"keyGen": det_kg, "encaps": det_en,
                                 "seed_form_dk": b.seed_dk}, outcomes


def _stage_outcomes(tally, na, required, no_case):
    """Each stage's outcome. In `na` two entries name no stage: "edge", a
    count of cases over all the edge stages (`no_case` has the stages none of
    whose cases apply), and "fresh", questions that could not be built, which
    leaves the run degraded and the scope partial and has no outcome."""
    return _verdict.stage_outcomes(
        tally, required=required, cannot={"decapsSkipped"},
        not_applicable=no_case | (set(na) - {"edge", "fresh"}))


def _kem_round_trips(b, param_set, rec):
    """Stage roundTrip: what a harness makes from randomness of its own.

    NIST's vectors say nothing about those keys, ciphertexts and shared
    secrets. Published answers do score its Decaps, NIST's or those for seeds,
    so Decaps scores them: 25 new key pairs, a ciphertext for each, and the
    shared secret out of it again. Each, and the decapsulation key, has to be
    as long as FIPS 203 says: a Decaps that takes the published keys may take
    its own in another form besides."""
    from .core import _KEM_SIZES
    from .dsa_audit import ROUND_TRIPS
    ek_n, dk_n, ct_n = _KEM_SIZES[param_set][:3]
    sizes = {"ek": ek_n, "dk": 64 if b.seed_dk else dk_n, "c": ct_n, "K": 32}
    seen = set()

    def refused(i):
        """What is wrong with what the harness made, or None."""
        try:
            ek, dk = b.keygen(bytes([i, 0]) * 16, bytes([i, 1]) * 16)
            c, K = b.encaps(ek, bytes([i, 2]) * 16)
            back = b.decaps(dk, c)
        except Refused as exc:
            return f"refused its own key or ciphertext: {exc}"
        for name, made in (("ek", ek), ("dk", dk), ("c", c), ("K", K)):
            if len(made) != sizes[name]:
                return f"{name} is {len(made)} bytes, not {sizes[name]}"
        if ek in seen:
            return "a key pair it had returned before"
        seen.add(ek)
        return None if back == K else "Decaps(dk, c) is not the K that Encaps(ek) gave with c"
    for i in range(ROUND_TRIPS):
        why = refused(i)
        rec("roundTrip", why is None, f"key pair and ciphertext {i + 1}", why)


def _ct_len(param_set):
    from .core import _KEM_SIZES
    return _KEM_SIZES[param_set][2]


# ─────────────────────────────── ML-DSA ───────────────────────────────

class HarnessDSA:
    """The VendorDSA contract (pq_verify.dsa_audit) over a harness, so NIST's
    vectors and the edge cases run through exactly the same scoring."""

    def __init__(self, h, param_set):
        from .dsa_audit import NotApplicable, VendorError
        self.NA, self.VE = NotApplicable, VendorError
        self.h = h
        self.param_set = param_set
        self.ps = int(param_set.rsplit("-", 1)[1])
        self.det_keygen = self.det_sign = True
        self.seed_sk = False        # its own signing key is the 32-byte seed
        self.expanded_sk = True     # held to the answers for an expanded one
        self.name = h.implementation
        # What the harness's "message" means. The protocol says M' (FIPS 204
        # Sign_internal); some of Crucible's own harnesses (CIRCL, liboqs)
        # treat it as M with an empty context. Settled against NIST below.
        self.convention = "M'"

    def detect_convention(self, load):
        """Sign one NIST deterministic, pure, empty-context case both ways and
        keep the convention whose signature is NIST's. A signer that draws its
        own rnd never returns NIST's, and one that takes no expanded key cannot,
        so its verifier is asked instead: of Wycheproof's valid signatures on M
        with an empty context, it takes one as a signature on M' or on M.
        Neither: keep M', the protocol's, and let the vectors report the
        failures."""
        if not self.det_sign or not self.expanded_sk:
            from .edge import dsa_cases
            pk, m, sig = next(args[:3] for _, _, _, kind, args, valid
                              in dsa_cases(self.param_set)
                              if kind == "verify" and valid and not args[3])
            if not self._verify(pk, b"\x00\x00" + m, sig) and self._verify(pk, m, sig):
                self.convention = "M, empty context"
            return self.convention
        p = load("ML-DSA-sigGen-FIPS204", "prompt.json")
        e = load("ML-DSA-sigGen-FIPS204", "expectedResults.json")
        exp = {str(t["tcId"]): t for g in e["testGroups"] for t in g["tests"]}
        for g in p["testGroups"]:
            if (g.get("parameterSet") != self.param_set or not g.get("deterministic")
                    or g.get("signatureInterface") != "external"
                    or g.get("preHash", "pure") != "pure"):
                continue
            for t in g["tests"]:
                if t.get("context", ""):
                    continue
                sk, m = bytes.fromhex(t["sk"]), bytes.fromhex(t["message"])
                want = bytes.fromhex(exp[str(t["tcId"])]["signature"])
                try:
                    if self._sign(sk, b"\x00\x00" + m, bytes(32)) == want:
                        self.convention = "M'"
                    elif self._sign(sk, m, bytes(32)) == want:
                        self.convention = "M, empty context"
                except self.VE:
                    pass
                return self.convention
        return self.convention

    def probe(self):
        """Settle what the harness does with the randomness it is given, and
        that it accepts its own signature. Returns the signing key it made."""
        seed = PROBE_SEED
        try:
            pk1, sk = self._keygen(seed)
        except Refused as exc:
            raise HarnessDied(f"the harness refuses {self.param_set} key generation "
                              f"({exc}); nothing can be checked") from None
        try:
            self.det_keygen = (pk1, sk) == self._keygen(seed)
        except Refused:             # no second result: held to NIST's answers
            pass
        m, rnd = PROBE_MESSAGE, bytes(32)
        try:
            sig = self._sign(sk, m, rnd)
            self.det_sign = sig == self._sign(sk, m, rnd)
        except self.VE as exc:
            raise HarnessDied(f"the harness refuses to sign ({exc})") from None
        # A verify that errors is scored as a rejection, which on invalid
        # vectors is a pass. So the harness must first accept its own fresh
        # signature: if it cannot, its wiring is broken and nothing it
        # rejects means anything.
        try:
            o = self.h.call("ML_DSA_Verify", {"pk": pk1, "message": m,
                                              "signature": sig, "sigma": sig},
                            {"param_set": self.ps})
        except Refused as exc:
            raise HarnessDied(f"the harness's verify errors on its own fresh "
                              f"signature ({exc}); its rejections cannot be scored") from None
        if o.get("valid") != b"\x01":
            raise HarnessDied("the harness rejects its own fresh signature; its "
                              "rejections cannot be scored")
        return sk

    def detect_key_form(self, sk, load):
        """Whether the library keeps its signing keys as the 32-byte seed that
        KeyGen expands, as Go's crypto/mldsa and pyca/cryptography do. NIST's
        signing vectors hold expanded keys only, which such a library refuses.
        It is asked: its own key `sk` is 32 bytes, and is the seed it was sent,
        or its Sign takes a published seed. NIST's keys do not apply to it if it
        refuses every one: its Sign is then held to the signatures published for
        seeds, whatever else the audit leaves out (DSA_SEED_STAGE)."""
        from .edge import dsa_seeds

        def takes(keys):
            """Whether Sign answers with any of these, on a message it has
            signed with its own."""
            for key in keys:
                try:
                    self._sign(key, PROBE_MESSAGE, bytes(32))
                    return True
                except self.VE:
                    pass
            return False
        if len(sk) == 32:
            self.seed_sk = sk == PROBE_SEED or takes(dsa_seeds(self.param_set))
            self.expanded_sk = not self.seed_sk or takes(
                bytes.fromhex(t["sk"])
                for g in load("ML-DSA-sigGen-FIPS204", "prompt.json")["testGroups"]
                if g.get("parameterSet") == self.param_set for t in g["tests"])

    def entry(self, op):
        return {"keygen": "ML_DSA_KeyGen", "sign_mu": None, "verify_mu": None}.get(
            op, "ML_DSA_Sign" if op.startswith("sign") else "ML_DSA_Verify")

    via = entry             # an operation's route is the protocol's function

    def unseeded(self):
        """The operations this harness ignores the randomness it is given for
        (VendorDSA.unseeded)."""
        return [op for op, exact in (("keygen", self.det_keygen), ("sign_pure", self.det_sign))
                if not exact]

    def drawing(self):
        """This harness asked for a key pair or a signature, not for NIST's:
        one that ignores the randomness it is given can be asked too."""
        own = _copy.copy(self)
        own.det_keygen = own.det_sign = True
        return own

    def _keygen(self, seed):
        o = self.h.call("ML_DSA_KeyGen", {"seed": seed}, {"param_set": self.ps})
        return _out(o, "pk", "ML_DSA_KeyGen"), _out(o, "sk", "ML_DSA_KeyGen")

    def _sign(self, sk, mprime, rnd):
        try:
            o = self.h.call("ML_DSA_Sign", {"sk": sk, "message": mprime, "rnd": rnd},
                            {"param_set": self.ps})
        except Refused as exc:
            raise self.VE(f"refused: {exc}") from None
        return _out(o, "signature", "ML_DSA_Sign")

    def _verify(self, pk, mprime, sig):
        try:
            # Crucible's README names this input "signature"; its battery and
            # several harnesses (CIRCL, tob-mldsa) read "sigma". Send both.
            o = self.h.call("ML_DSA_Verify", {"pk": pk, "message": mprime,
                                              "signature": sig, "sigma": sig},
                            {"param_set": self.ps})
        except Refused:
            return False
        v = _out(o, "valid", "ML_DSA_Verify")
        if v not in (b"\x00", b"\x01"):
            raise HarnessDied(f"ML_DSA_Verify returned valid={v.hex()}")
        return v == b"\x01"

    def keygen(self, seed):
        if len(seed) != 32:
            raise self.NA(f"the protocol takes a 32-byte seed, not {len(seed)}")
        if not self.det_keygen:
            raise self.NA("the harness ignores the key-generation seed (two calls, two "
                          "results)")
        try:
            return self._keygen(seed)
        except Refused as exc:
            raise self.VE(f"refused: {exc}") from None

    def _external_only(self, pre):
        """Under the "M, empty context" convention only M' = 0x00 0x00 || M
        can be expressed: send M."""
        if self.convention == "M'":
            return None
        if pre != b"\x00\x00":
            raise self.NA("this harness signs and verifies M with an empty context "
                          "(not the protocol's M'), so internal, pre-hash and "
                          "context cases cannot be passed")
        return True

    def sign_internal(self, pre, m, rnd, sk):
        from .dsa_audit import DSA_SIZES
        if not self.expanded_sk and len(sk) == DSA_SIZES[self.param_set][1]:
            from .edge import DSA_SEED_STAGE
            raise self.NA("the library keeps signing keys as seeds and refused all of NIST's, "
                          "which are expanded; Wycheproof's seeds check its Sign instead "
                          f"({DSA_SEED_STAGE}), and round trips (roundTrip)")
        if not self.det_sign:
            raise self.NA("the harness ignores rnd (two calls, two signatures)")
        if self._external_only(pre):
            return self._sign(sk, m, rnd)
        return self._sign(sk, pre + m, rnd)

    def _prefix(self, kind, ctx):
        if len(ctx) > 255:
            raise self.NA("a context over 255 bytes cannot be encoded in M'")
        return bytes([kind, len(ctx)]) + ctx

    def sign_pure(self, m, ctx, rnd, sk):
        return self.sign_internal(self._prefix(0, ctx), m, rnd, sk)


    def sign_prehash(self, ph, oid, hash_alg, ctx, rnd, sk):
        return self.sign_internal(self._prefix(1, ctx) + oid, ph, rnd, sk)

    def sign_mu(self, mu, rnd, sk):
        raise self.NA("the protocol carries M', not an external mu")

    def verify_internal(self, pre, m, sig, pk):
        if self._external_only(pre):
            return self._verify(pk, m, sig)
        return self._verify(pk, pre + m, sig)

    def verify_pure(self, m, ctx, sig, pk):
        return self.verify_internal(self._prefix(0, ctx), m, sig, pk)

    def verify_prehash(self, ph, oid, hash_alg, ctx, sig, pk):
        return self.verify_internal(self._prefix(1, ctx) + oid, ph, sig, pk)

    def verify_mu(self, mu, sig, pk):
        raise self.NA("the protocol carries M', not an external mu")

    # the edge-case backend (pq_verify.edge.run_dsa)
    def verify(self, pk, msg, sig, ctx):
        return self.verify_pure(msg, ctx, sig, pk)

    def sign(self, seed, msg, mu, ctx, rnd):
        pk, sk = self.keygen(seed)
        r = bytes.fromhex(rnd) if rnd is not None else bytes(32)
        if mu is not None and msg is None:
            return pk, self.sign_mu(bytes.fromhex(mu), r, sk)
        return pk, self.sign_pure(bytes.fromhex(msg), ctx, r, sk)


def run_dsa(h, param_set, load, edge=True, accumulated=0, fresh=None):
    """Returns what run_kem does."""
    from .dsa_audit import require_stages, run_acvp
    from .edge import DSA_SEED_STAGE, DSA_STAGES, run_dsa as edge_dsa
    h.need("ML_DSA_KeyGen", "ML_DSA_Sign", "ML_DSA_Verify")
    v = HarnessDSA(h, param_set)
    v.detect_key_form(v.probe(), load)
    v.detect_convention(load)
    tally, na, failures = run_acvp(v, lambda d: (load(d, "prompt.json"),
                                                 load(d, "expectedResults.json")))
    failures = [{"stage": f["stage"], "case": f"tcId {f.get('tcId')}",
                 "detail": f.get("detail")} for f in failures]
    na = {k: tuple(x) for k, x in na.items()}
    # preHashVerify (pq_verify.dsa_audit): NIST's sigVer vectors hold a valid
    # pre-hash signature for three of the twelve hash functions per set. A
    # harness may send a HashML-DSA M' to its library's own pre-hash code
    # (pq-verify's Bouncy Castle harness does, for SHA2-512), and nothing
    # tells pq-verify which, so each of the twelve is signed and verified
    # through it. Under the "M, empty context" convention none can be sent.
    # A round trip takes any signature that verifies, so a signer that draws
    # its own rnd can be asked too.
    from .dsa_audit import nist_keypair, round_trip_prehashes, round_trips
    own = v.drawing()
    keypair = nist_keypair(lambda d: (load(d, "prompt.json"),
                                      load(d, "expectedResults.json")), param_set,
                           seed=not v.expanded_sk)
    round_trip_prehashes(own, keypair, tally, na, failures)
    # The signatures published for seeds are on messages of 64 bytes at most.
    if v.unseeded() or v.seed_sk:
        round_trips(own, keypair, tally, na, failures, nists=True)
    # the stages this audit requires, besides NIST's and the round trips
    required, no_case = [], set()
    if edge or v.seed_sk:
        # DSA_SEED_STAGE holds no edge cases: it stands in for NIST's sigGen
        name = {s: "edge:" + s for s in DSA_STAGES}
        name[DSA_SEED_STAGE] = DSA_SEED_STAGE
        res = edge_dsa(v, param_set, seeds_only=not edge)
        if edge:
            required += [name[s] for s in DSA_STAGES]
            no_case |= {name[s] for s in res["stages_not_applicable"]}
        if v.seed_sk:
            required.append(DSA_SEED_STAGE)
        for stage, (p, t) in res["stages"].items():
            tally[name[stage]] = (p, t)
        if res["not_applicable"]:
            na["edge"] = (res["not_applicable"], "cases the protocol or this harness "
                                                 "cannot express (a context over 255 "
                                                 "bytes, external mu, or a seed or rnd "
                                                 "the harness ignores)")
        failures.extend({"stage": name[f["stage"]], "case": f["case"],
                         "detail": f["detail"]} for f in res["failures"][:20])
    if accumulated:
        from .dsa_audit import run_accumulated
        required.append("accumulated")
        acc = run_accumulated(v, param_set, accumulated, tally, na)
        if acc and not acc["ok"]:
            failures.append({"stage": "accumulated", "case": f"{accumulated} cases",
                             "detail": acc["detail"]})
    require_stages(v, tally, na, also=("preHashVerify",))
    outcomes = _stage_outcomes(tally, na, required, no_case)
    return tally, na, failures, {"keyGen": v.det_keygen, "sign": v.det_sign,
                                 "message": v.convention,
                                 "seed_form_sk": v.seed_sk}, outcomes


# ─────────────────────────────── the audit ───────────────────────────────

KEM_SETS = ("ML-KEM-512", "ML-KEM-768", "ML-KEM-1024")
DSA_SETS = ("ML-DSA-44", "ML-DSA-65", "ML-DSA-87")


def harness_executable(argv):
    """The file the harness command runs, for binding: the first argument
    that is an existing file (a script's interpreter is skipped)."""
    import re
    interpreter = re.compile(r"(python[0-9.]*|pypy[0-9.]*|java|node|deno|bun|ruby|"
                             r"perl|sh|bash|dash|zsh|env|go|cargo|dotnet)(\.exe)?$")
    for a in argv:
        p = a if _os.sep in a else _shutil.which(a)
        if p and _os.path.isfile(p) and not interpreter.match(_os.path.basename(p)):
            return _os.path.abspath(p)
    return None


def pqverify_audit_harness(command, param_set, timeout=DEFAULT_CALL_TIMEOUT,
                           verbose=True, edge=True, accumulated=10_000,
                           fresh=0, fresh_seed=None, start=None, describe=None,
                           finish=None):
    """Audit the implementation behind a Crucible-protocol harness.

    `command` is the harness command line (a string, split with shlex, or a
    list). Returns a result dict. Its 'status' follows from its 'outcomes'
    ({stage: outcome}, pq_verify.verdict): CANNOT VERIFY, with a 'reason',
    when the harness died or lacks the functions the parameter set needs.

    `edge=False` leaves out Wycheproof's and CCTV's edge cases, but for the
    answers that stand in for NIST's where a library keeps its private keys as
    seeds (stages decapsSeed and sigGenSeed).

    `fresh` (tests per group; ML-KEM only) adds NIST's vector sets rebuilt
    from a seed drawn for this run: inputs nobody has seen, scored against
    answers pq-verify's reference computes. The seed is in the result, and is
    printed only once the harness is gone. `fresh_seed` replays one.

    pq-verify's contained worker (pq_verify.contained) runs on this path:
    `start(argv, timeout)` starts its harness, `describe` gives the lines of
    the banner and the closing note, and `finish(result, harness)` adds what
    only it knows, after the harness has stopped and before the summary.
    """
    from .core import _load_vector_json, _pkg_dir, _vector_label
    argv = _shlex.split(command) if isinstance(command, str) else list(command)
    if param_set not in KEM_SETS + DSA_SETS:
        raise ValueError(f"unknown parameter set {param_set}")
    kem = param_set in KEM_SETS
    vec = _os.path.join(_pkg_dir(), "vectors")
    load = lambda d, f: _load_vector_json(_os.path.join(vec, d, f), f"{d}/{f}")
    dirs = (("ML-KEM-keyGen-FIPS203", "ML-KEM-encapDecap-FIPS203") if kem else
            ("ML-DSA-keyGen-FIPS204", "ML-DSA-sigGen-FIPS204", "ML-DSA-sigVer-FIPS204"))
    base = {"command": argv, "parameter_set": param_set,
            "vectors": _vector_label(vec, *dirs)}
    describe = describe or {}
    seed = None
    if fresh and kem:
        import secrets as _secrets
        from .fresh import DERIVATION
        seed = fresh_seed if fresh_seed is not None else _secrets.token_bytes(32)
        base["fresh"] = {"tests_per_group": fresh, "derivation": DERIVATION,
                         "seed_source": ("supplied by the caller" if fresh_seed is not None
                                         else "drawn for this run")}
    h = None
    died = None
    unfinished = []         # what went wrong stopping the harness or finishing
    ran, calls = ({}, {}, [], {}, {}), 0
    try:
        h = (start or Harness)(argv, timeout=timeout)
        base["implementation"] = h.implementation
        if verbose:
            print("=" * 68)
            print(f"  {describe.get('title', 'HARNESS AUDIT (Crucible protocol)')} — {param_set}")
            banner = describe.get("banner")
            for line in (banner() if callable(banner) else banner) or [
                    f"harness : {shown(' '.join(argv), 400)}"]:
                print(f"  {line}")
            print(f"  reports : {shown(h.implementation)}")
            print(f"  vectors : {base['vectors']}")
            print("=" * 68)
        runner = run_kem if kem else run_dsa
        ran = runner(h, param_set, load, edge=edge, accumulated=accumulated,
                     fresh=(seed, fresh) if seed else None)
        calls = h.calls
    except HarnessDied as exc:
        died = str(exc)
    except (OSError, _sp.TimeoutExpired) as exc:
        # The operating system refused the audit a pipe, a file or a process
        # part way through. A partial run is not an audit: CANNOT VERIFY, as a
        # harness that died. It used to escape as a traceback, with no report.
        # A pq-verify defect is not caught here; it is reported as one.
        died = f"the audit stopped on an operating-system error: {exc}"
    finally:
        if h is not None:
            try:
                h.close()
            except (OSError, _sp.TimeoutExpired) as exc:
                # Said with the outcome, never in its place: raised here, it
                # replaced the result, or the exception in flight.
                unfinished.append(f"the harness could not be stopped cleanly: {exc}")
    tally, na, failures, det, outcomes = ran
    if seed is not None:
        base["fresh"]["seed"] = seed.hex()     # told only now: the harness is gone
        # Whether any was asked, by what was scored: a seed drawn for
        # questions that never ran is not a fresh audit.
        base["fresh"]["asked"] = any(k.startswith("fresh:") for k in tally)
        if not base["fresh"]["asked"]:
            base["fresh"]["not_asked"] = (na.get("fresh") or (0, died or
                                          "no fresh question was posed"))[1]
    if died is not None:
        result = not_made(base, died)
    else:
        result = _result(base, tally, na, failures, det, outcomes, calls)
    if finish is not None:
        try:
            result = finish(result, h)
        except (OSError, _sp.TimeoutExpired) as exc:
            unfinished.append(f"the audit could not be finished: {exc}")
    if unfinished:
        result = cannot_confirm(result, unfinished)
    if verbose:
        _print_result(result, describe.get("closing"),
                      brief=died is not None and result["status"] == "CANNOT VERIFY")
    return result


def not_made(base, reason):
    """The result of an audit that could not be made, or stopped part way: no
    stage counts, and `reason` says why."""
    outcomes = {RUN: _verdict.CANNOT_CHECK}
    status, verified = _verdict.verdict(outcomes)
    return dict(base, verified=verified, status=status, reason=reason, stopped=True,
                outcomes=outcomes, passed=0, total=0, detail={}, not_applicable={},
                not_applicable_total=0, failures=[])


def cannot_confirm(result, why):
    """A run that could not end cleanly (the harness not stopped, the audit's
    last checks not made), or whose checks may not be of the library they
    name, is not verified. Its findings stand, as FINDINGS PRESENT; otherwise
    it is CANNOT VERIFY. Either way it says why. Stopping what the audit
    started is part of the audit: for a contained one, it is how the worker's
    tree is known to be gone."""
    outcomes = dict(result["outcomes"], **{RUN: _verdict.CANNOT_CHECK})
    status, verified = _verdict.verdict(outcomes)
    reasons = [result["reason"]] if result.get("reason") else []
    return dict(result, outcomes=outcomes, status=status, verified=verified,
                reason="; ".join(reasons + list(why)),
                harness_notes=list(result.get("harness_notes") or []) + list(why))


def _result(base, tally, na, failures, det, outcomes, calls):
    p_all = sum(p for p, _ in tally.values())
    t_all = sum(t for _, t in tally.values())
    na_all = sum(c for c, _ in na.values())
    status, verified = _verdict.verdict(outcomes)
    notes = []
    if det.get("message") == "M, empty context":
        notes.append("the harness treats ML_DSA_Sign/Verify's \"message\" as M with an "
                     "empty context (FIPS 204 external signing), not the protocol's M'; "
                     "only pure, empty-context cases can be passed to it")
    if det.get("seed_form_dk"):
        notes.append("the library keeps decapsulation keys in seed form (d || z)")
    if det.get("seed_form_sk"):
        notes.append("the library keeps signing keys in seed form (the 32 bytes that KeyGen "
                     "expands)")
    for k in ("keyGen", "encaps", "sign"):
        if det.get(k) is False and k in tally:
            notes.append(f"the library's {k} ignores the seed it is given (two calls, two "
                         f"results), so its answers cannot be NIST's")
        elif det.get(k) is False:
            notes.append(f"the harness's {k} ignores its randomness input; byte-exact "
                         f"{k} checks are not applicable, and what it makes is checked by "
                         f"round trip instead (roundTrip)")
    return dict(base, verified=verified, status=status, outcomes=outcomes,
                passed=p_all, total=t_all,
                detail=tally, not_applicable={k: list(x) for k, x in na.items()},
                not_applicable_total=na_all, failures=failures, deterministic=det,
                harness_notes=notes, calls=calls)


def _print_result(r, closing=None, brief=False):
    if brief:                       # the harness died: there is nothing to list
        print(f"  CANNOT VERIFY: {shown(r.get('reason'), 400)}")
        return
    for s, (p, t) in r["detail"].items():
        if s.startswith(_coverage.NOT_RUN):
            print(f"  FAIL  {s[len(_coverage.NOT_RUN):]:16s} no vector ran: not checked")
        else:
            print(f"  {'PASS' if p == t else 'FAIL'}  {s:16s} {p}/{t}")
    for s, (c, why) in r["not_applicable"].items():
        print(f"  n/a   {s:16s} {c}: {shown(why, 400)}")
    _verdict.print_never_ran(r["outcomes"])
    for f in r["failures"][:5]:
        print(f"        ✗ {f['stage']} {shown(f['case'])}: {shown(f['detail'], 400)}")
    for n in r.get("harness_notes") or []:
        if n not in (r.get("reason") or ""):        # the reason is printed below
            print(f"  note: {shown(n, 400)}")
    fr = r.get("fresh")
    if fr and fr.get("seed"):
        print(f"  fresh : seed {fr['seed']} ({fr['seed_source']})" if fr.get("asked", True)
              else "  fresh : none asked, so no seed was used")
    if r.get("reason"):
        print(f"  CANNOT VERIFY: {shown(r['reason'], 400)}")
    na_all = r.get("not_applicable_total", 0)
    print("=" * 68)
    print(f"  RESULT: {r['passed']}/{r['total']} — {r['status']}"
          + (f"   ({na_all} not applicable)" if na_all else ""))
    for line in closing or ("Audited: the harness AND the implementation behind it. A failure",
                            "can be the harness's wiring; the library itself is not hashed."):
        print(f"  {line}")
    print("=" * 68)
