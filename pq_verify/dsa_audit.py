"""Audit a THIRD-PARTY ML-DSA implementation against NIST's ACVP vectors.

The ML-KEM counterpart is pqverify_audit_kem. This drives the vendor's own
compiled code with every pinned NIST ACVP ML-DSA vector for one parameter set
(FIPS 204), and with the pinned Wycheproof ML-DSA edge cases:

    keyGen         NIST seed            -> vendor pk, sk      byte-exact
    sigGen*        NIST sk, M, ctx, rnd -> vendor signature   byte-exact
    sigVer*        NIST pk, M, ctx, sig -> vendor verdict     = NIST testPassed
    sigGenVerify   NIST's signatures, from the sigGen vectors, which the
                   library's verifier has to accept: wherever NIST's vectors for
                   an interface cannot all be given to the library, because it
                   draws its own rnd, or takes no context, or no expanded key.
                   NIST's sigVer vectors hold three valid signatures for each
                   interface, and none of the pure ones has an empty context.
                   What a library's signer and verifier get wrong alike would
                   go unseen
    preHashVerify  for each of the twelve pre-hash functions FIPS 204 approves,
                   the library's own HashML-DSA verifier accepts a signature the
                   library made with it. NIST's sigVer vectors hold a valid
                   pre-hash signature for only three of the twelve per parameter
                   set, so a verifier that encodes one of the other nine wrongly
                   passes them all; their sigGen vectors cover all twelve, so a
                   wrong signer fails there
    roundTrip      for a library that draws its own randomness (see Randomness),
                   or keeps its signing keys as seeds behind a harness: its key
                   pairs match, and its signatures verify, each for its own
                   message only
    sigVerify      Wycheproof verify vectors (malleated hints, bad norms, ...)
    sigGen (edge)  Wycheproof sign vectors, incl. inputs that must be refused
    edgeLength     wrong-length signatures, where the API takes a length

for each interface FIPS 204 defines: internal (Algorithms 7/8), external
pure (Algorithms 2/3), external pre-hash (HashML-DSA, Algorithms 4/5) and
external mu. Each NIST case is sent through the most public entry point the
library has for it -- the one its users call -- and the report names that
entry point per stage. A case no entry point can express is counted as
not applicable, with the reason, and never as a pass.

Randomness. NIST's vectors are seeded. Two kinds of API can be audited
byte-exactly:
  - one that takes the seed or rnd as an argument (keypair_internal,
    signature_internal), and
  - one that draws it from randombytes(), when the library is linked with
    pq-verify's harness (pq_verify/harness/pqv_randombytes.c), which lets
    pq-verify queue NIST's bytes before each call. The harness also reports
    a call that draws more randomness than FIPS 204 calls for, or less.
Never ship a build linked with the harness: it is deterministic by design.
A build as it ships often has neither: its keypair() and signature() draw
from the system. NIST's answers do not apply to what they make, so keyGen and
sigGen are not applicable; but the library exports them, and a verdict that
left them out would say nothing about the signatures its users make. They are
called as they are, and the library's own verifier, which NIST's sigVer
vectors score, has to accept each signature under the key pair it was made
with (roundTrip). That shows the signatures are valid, not that the
randomness in them is good.

Three calling conventions are recognised, by symbol name:
  pqcrystals    pq-crystals/dilithium ref and PQClean: signatures carry a
                length (size_t *siglen / size_t siglen). Their plain
                signature() and verify() differ, though, and ctypes cannot
                tell them apart: PQClean's take no context (five arguments,
                crypto_sign/*/api.h) beside *_ctx forms that take it; the
                ref's take it (seven arguments), and it exports no *_ctx
                form. A plain form bound beside its *_ctx form, or under
                PQClean's namespace (PQCLEAN_*), is called as PQClean
                declares it, and a non-empty context through it is not
                applicable, naming the *_ctx form. Any other plain form is
                called as the ref's. A build that leaves the *_ctx forms out
                and does not use PQClean's names still reads as the ref's.
  mldsa-native  pq-code-package/mldsa-native v2 (2.0.0, 2026-08, and
                later): fixed-size signatures, an external-mu flag, a native
                HashML-DSA API
  mldsa-native-v1
                the same API before 2.0.0, as liboqs 0.16 vendors it: every
                signature argument carries its length (size_t *siglen /
                size_t siglen). Told apart by the NIST signed-message entry
                points (_sign, _open) that 2.0.0 removed
  oqs           liboqs's public API, OQS_SIG_ml_dsa_*: the message comes
                first in verify (m, mlen, sig, siglen, pk), and the context
                variants are *_sign_with_ctx_str / *_verify_with_ctx_str.
                Its randomness is supplied through liboqs's own documented
                hook, OQS_randombytes_custom_algorithm, so keyGen and pure
                sigGen are byte-exact against NIST without a special build.
The convention follows the entry points actually bound: liboqs also exports
mldsa-native's own API for each backend, and binding OQS_* symbols with
mldsa-native's argument order would test nothing. A binding that mixes
liboqs's public API with any other entry point is refused.
"""
import copy as _copy
import ctypes as _ct
import os as _os
import re as _re

from .bounds import Guarded, outside_writes, print_line as print_bounds

# (pk, sk, sig) bytes per FIPS 204 Table 2
DSA_SIZES = {
    'ML-DSA-44': (1312, 2560, 2420),
    'ML-DSA-65': (1952, 4032, 3309),
    'ML-DSA-87': (2592, 4896, 4627),
}
# pq-crystals names parameter sets by the round-3 Dilithium level.
_LEVEL_TOKENS = {'ML-DSA-44': ('44', 'dilithium2'), 'ML-DSA-65': ('65', 'dilithium3'),
                 'ML-DSA-87': ('87', 'dilithium5')}

STAGES = ('keyGen',
          'sigGenInternal', 'sigGenPure', 'sigGenPreHash', 'sigGenMu',
          'sigVerInternal', 'sigVerPure', 'sigVerPreHash', 'sigVerMu', 'sigGenVerify')
EDGE_STAGES = ('sigVerify', 'sigGen', 'edgeLength')

# Entry points by role, matched as a suffix of the lowercased symbol.
_ROLES = {
    'keypair_seed':    r'_keypair_internal$',
    'keypair':         r'(?:^|_)keypair$',
    'sign_internal':   r'_signature_internal$',
    'verify_internal': r'_verify_internal$',
    'sign_ctx':        r'(?:_signature_ctx|_sign_with_ctx_str)$',
    'verify_ctx':      r'(?:_verify_ctx|_verify_with_ctx_str)$',
    'sign':            r'(?:_signature|^oqs_sig_ml_dsa_\d+_sign)$',
    'verify':          r'_verify$',
    'sign_mu':         r'_signature_extmu$',
    'verify_mu':       r'_verify_extmu$',
    'sign_prehash':    r'_signature_pre_hash_internal$',
    'verify_prehash':  r'_verify_pre_hash_internal$',
}

# mldsa-native's MLD_PREHASH_* constants (mldsa_native.h). Its own numbering,
# not the OID arc.
_MLDSA_NATIVE_PREHASH = {
    'SHA2-224': 1, 'SHA2-256': 2, 'SHA2-384': 3, 'SHA2-512': 4,
    'SHA2-512/224': 5, 'SHA2-512/256': 6, 'SHA3-224': 7, 'SHA3-256': 8,
    'SHA3-384': 9, 'SHA3-512': 10, 'SHAKE-128': 11, 'SHAKE-256': 12,
}


class NotApplicable(NotImplementedError):
    """The library has no entry point that can express this case."""


class VendorError(Exception):
    """The vendor call returned nonzero (refused the input)."""


def exported_symbols(so_path):
    from .symbols import exported_functions
    return exported_functions(so_path)


def resolve_symbols(exported, param_set, explicit=None, prefix=None):
    """{role: symbol or None}, {role: [candidates]} for ambiguous roles.

    A library exporting several parameter sets (liboqs) names each one, so
    candidates are narrowed to this set's level first. An ambiguous role is
    never guessed: a wrong binding is a false finding against a correct
    library.
    """
    from .symbols import with_prefix
    explicit = explicit or {}
    rng = 'pqv_rng_set' if 'pqv_rng_set' in exported else None   # never prefixed
    exported = with_prefix(exported, prefix)
    tokens = _LEVEL_TOKENS[param_set]
    found, ambiguous = {}, {}
    for role, pat in _ROLES.items():
        if explicit.get(role):
            found[role] = explicit[role]
            continue
        cands = [e for e in exported if _re.search(pat, e.lower())]
        same = [e for e in cands if any(t in e.lower() for t in tokens)]
        if same:
            cands = same
        found[role] = cands[0] if len(cands) == 1 else None
        if len(cands) > 1:
            ambiguous[role] = sorted(cands)
    # PQClean exports crypto_sign_signature (no context) next to
    # crypto_sign_signature_ctx; the context-taking one is FIPS 204's API.
    # An entry point named explicitly is never dropped, and via() uses it
    # before the *_ctx form found beside it.
    for ctx_role, plain in (('sign_ctx', 'sign'), ('verify_ctx', 'verify')):
        if found.get(ctx_role) and not explicit.get(plain):
            found[plain] = None
            ambiguous.pop(plain, None)
    found['rng'] = rng
    return found, ambiguous


class MixedBinding(ValueError):
    """Entry points of liboqs's public API bound next to another's."""


def bound_abi(sym, exported):
    """The convention of the entry points actually bound. liboqs exports
    its OQS_* API and mldsa-native's beside it; each needs its own argument
    order, and one binding must not mix them."""
    bound = [s for r, s in sym.items() if s and r != 'rng']
    oqs = [s for s in bound if s.startswith('OQS_SIG_')]
    if oqs and len(oqs) != len(bound):
        raise MixedBinding("the binding mixes liboqs's public API (OQS_SIG_*) with "
                         f"other entry points: {sorted(bound)}; choose one "
                         "implementation (--symbol-prefix)")
    if oqs:
        return 'oqs'
    abi = detect_abi(exported)
    if abi == 'mldsa-native':
        # v1 exports the signed-message API (crypto_sign / _open) beside the
        # rest, in the same namespace; 2.0.0 removed it.
        for role, name in sym.items():
            m = _re.search(_ROLES[role], name.lower()) if name and role in _ROLES else None
            if m and m.start() > 0 and name[:m.start()] + '_open' in exported:
                return 'mldsa-native-v1'
    return abi


def detect_abi(exported):
    low = [e.lower() for e in exported]
    if any('mldsa_native' in e or e.endswith('_signature_extmu') for e in low):
        return 'mldsa-native'
    return 'pqcrystals'


def _buf(b):
    """A const input: ctypes passes bytes as a pointer to their storage."""
    return _ct.c_char_p(bytes(b))


class _HarnessRNG:
    """pq-verify's randombytes harness linked into the library."""

    def __init__(self, lib):
        self.lib = lib
        lib.pqv_rng_overrun.restype = _ct.c_size_t
        lib.pqv_rng_unused.restype = _ct.c_size_t

    def queue(self, data):
        if self.lib.pqv_rng_set(_buf(data), _ct.c_size_t(len(data))) != 0:
            raise RuntimeError("pqv_rng_set refused the seed")

    def overrun(self):
        return self.lib.pqv_rng_overrun()

    def unused(self):
        return self.lib.pqv_rng_unused()


class _OQSRNG:
    """liboqs's documented RNG hook, OQS_randombytes_custom_algorithm: every
    random byte the library draws comes from the queue, and a draw past its
    end (zeros) is counted, as the harness counts it.

    The hook is process-wide and deterministic, so it is installed only when
    the first seed is queued and always handed back (release: liboqs's
    "system" RNG) when the audit ends. Left in place, a caller using liboqs
    in the same process afterwards would draw zeros."""
    _CB = _ct.CFUNCTYPE(None, _ct.POINTER(_ct.c_uint8), _ct.c_size_t)

    def __init__(self, lib):
        self.lib, self.q, self.over, self.installed = lib, b"", 0, False
        self._cb = self._CB(self._draw)          # kept alive with the object

    def release(self):
        if self.installed:
            self.lib.OQS_randombytes_switch_algorithm(_ct.c_char_p(b"system"))
            self.installed = False

    def _draw(self, buf, n):
        take = self.q[:n]
        self.q = self.q[n:]
        self.over += n - len(take)
        _ct.memmove(buf, take + bytes(n - len(take)), n)

    def queue(self, data):
        if not self.installed:
            self.lib.OQS_randombytes_custom_algorithm(self._cb)
            self.installed = True
        self.q, self.over = bytes(data), 0

    def overrun(self):
        return self.over

    def unused(self):
        return len(self.q)


class _OwnRandomness:
    """In place of the harness, for functions that draw their own randomness:
    nothing is served to them, and nothing they draw is measured."""

    def queue(self, data):
        pass

    def overrun(self):
        return 0

    def unused(self):
        return 0


class VendorDSA:
    """One parameter set of a vendor ML-DSA library, behind FIPS 204's
    algorithms. Methods raise NotApplicable when no entry point can express
    the call, VendorError when the library refuses it."""

    def __init__(self, so_path, param_set, abi=None, symbols=None, prefix=None):
        self.path = _os.path.abspath(_os.path.expanduser(so_path))
        if not _os.path.exists(self.path):
            raise FileNotFoundError(self.path)
        if param_set not in DSA_SIZES:
            raise ValueError(f"unknown parameter set {param_set}")
        self.param_set = param_set
        self.pk_n, self.sk_n, self.sig_n = DSA_SIZES[param_set]
        self.lib = _ct.CDLL(self.path)
        exported = exported_symbols(self.path)
        self.sym, self.ambiguous = resolve_symbols(exported, param_set, symbols, prefix)
        # The roles the caller named (--dsa-symbol, `symbols=`). via() uses a
        # named entry point before one found beside it: a named `sign` or
        # `verify` is not set aside for the *_ctx form auto-detection found.
        self.explicit = {role for role, s in (symbols or {}).items()
                         if s and role in _ROLES}
        try:
            self.abi = abi or bound_abi(self.sym, exported)
        except MixedBinding:
            named = [s for s in (symbols or {}).values() if s]
            if any(s.startswith('OQS_SIG_') for s in named) and \
                    not all(s.startswith('OQS_SIG_') for s in named):
                raise                       # the caller named both: an error
            # Auto-detection reached into two implementations (a liboqs build
            # with one backend): an ambiguity, reported as one -- never audited.
            for role, s in self.sym.items():
                if s and role != 'rng' and not (symbols or {}).get(role):
                    self.ambiguous.setdefault(role, [s])
            self.abi = None
        if self.abi is not None and self.abi not in (
                'pqcrystals', 'mldsa-native', 'mldsa-native-v1', 'oqs'):
            raise ValueError(f"unknown ABI {self.abi!r}")
        self.name = _os.path.basename(self.path)
        self.rng_findings = []
        self.rng_keys = []
        self._fn = {}
        for role, s in self.sym.items():
            if s and role != 'rng':
                f = getattr(self.lib, s)
                f.restype = _ct.c_int
                # Each call's buffers sit between guard bytes (pq_verify.bounds).
                self._fn[role] = Guarded(f, role)
        # Whether a bound plain signature()/verify() takes a context argument
        # (the pqcrystals convention; see the module docstring). ctypes cannot
        # tell the two apart, so this is read off the binding, not probed: a
        # probe would call one of them wrongly.
        self.plain_takes_ctx = {role: self._plain_takes_ctx(role)
                                for role in ('sign', 'verify') if self.has(role)}
        self._rng = None
        if self.sym.get('rng'):
            self._rng = _HarnessRNG(self.lib)
        elif self.abi == 'oqs' and 'OQS_randombytes_custom_algorithm' in exported:
            self.sym['rng'] = 'OQS_randombytes_custom_algorithm'
            self._rng = _OQSRNG(self.lib)
        if self._rng:
            self._fn['rng'] = self._rng

    def close(self):
        """Hand back anything the audit took over (liboqs's RNG hook)."""
        if isinstance(self._rng, _OQSRNG):
            self._rng.release()

    # ---- capability --------------------------------------------------------

    def _plain_takes_ctx(self, role):
        """Whether the plain signature()/verify() bound as `role` takes a
        context argument (the pqcrystals convention). A symbol named like the
        *_ctx form does, whatever role it was named under. PQClean's plain
        forms do not (api.h): told by the *_ctx form bound beside them, or by
        PQClean's namespace when a build leaves the *_ctx forms out. Any other
        plain form is pq-crystals ref's, which takes the context."""
        s = self.sym[role].lower()
        if _re.search(_ROLES[role + '_ctx'], s):
            return True
        return not (self.has(role + '_ctx') or s.startswith('pqclean_'))

    def has(self, role):
        return role in self._fn

    def via(self, op):
        """The entry point `op` would use, or None. For the pure interface,
        the plain signature()/verify() the caller named is used before the
        *_ctx form found beside it; otherwise the *_ctx form, FIPS 204's API,
        before the plain one."""
        r = self.has
        rng = r('rng')

        def pick(plain, ctx):
            if r(plain) and (plain in self.explicit or not r(ctx)):
                return plain
            return ctx if r(ctx) else (plain if r(plain) else None)

        sign, verify = pick('sign', 'sign_ctx'), pick('verify', 'verify_ctx')
        table = {
            'keygen': ('keypair' if r('keypair') and rng else
                       'keypair_seed' if r('keypair_seed') else None),
            'sign_internal': 'sign_internal' if r('sign_internal') else None,
            'verify_internal': 'verify_internal' if r('verify_internal') else None,
            'sign_pure': (sign if sign and rng else
                          'sign_internal' if r('sign_internal') else None),
            'verify_pure': (verify if verify else
                            'verify_internal' if r('verify_internal') else None),
            'sign_prehash': ('sign_prehash' if r('sign_prehash') else
                             'sign_internal' if r('sign_internal') else None),
            'verify_prehash': ('verify_prehash' if r('verify_prehash') else
                               'verify_internal' if r('verify_internal') else None),
            'sign_mu': ('sign_mu' if r('sign_mu') and rng else
                        'sign_internal' if r('sign_internal') and self.abi.startswith('mldsa-native')
                        else None),
            'verify_mu': ('verify_mu' if r('verify_mu') else
                          'verify_internal' if r('verify_internal') and self.abi.startswith('mldsa-native')
                          else None),
        }
        return table[op]

    def entry(self, op):
        role = self.via(op)
        return self.sym.get(role) if role else None

    def drawing(self):
        """This library called as its users call it: with nothing serving its
        randomness, so that the functions that draw their own have a route."""
        own = _copy.copy(self)
        own._rng = _OwnRandomness()
        own._fn = dict(self._fn, rng=own._rng)
        return own

    def unseeded(self):
        """The operations the library exports only in a form that draws its
        own randomness: those NIST's vectors have no route to."""
        own = self.drawing()
        return [op for op in ('keygen', 'sign_pure', 'sign_mu')
                if own.via(op) and not self.via(op)]

    def _unseeded_why(self, op, missing):
        """Why `op` has no route: an entry point that draws its own
        randomness, by name, or none at all."""
        if op in self.unseeded():
            return (f"{self.drawing().entry(op)} draws its own randomness, and the library "
                    f"is not linked with pq-verify's randomness harness")
        return missing

    # ---- randomness --------------------------------------------------------

    def _queue(self, data):
        self._rng.queue(data)

    def _drained(self, what, want):
        over = self._rng.overrun()
        left = self._rng.unused()
        if over or left:
            self.rng_keys.append(what)
            self.rng_findings.append(
                f"{what}: drew {want + over - left} random byte(s), FIPS 204 "
                f"calls for {want}")
            return False
        return True

    # ---- FIPS 204 operations -------------------------------------------------

    def keygen(self, seed):
        role = self.via('keygen')
        if len(seed) != 32:
            raise NotApplicable(f"keypair takes a 32-byte seed; a {len(seed)}-byte "
                                f"one cannot be passed")
        pk = _ct.create_string_buffer(self.pk_n)
        sk = _ct.create_string_buffer(self.sk_n)
        if role == 'keypair':
            self._queue(seed)
            rc = self._fn['keypair'](pk, sk)
            exact = self._drained('keypair', len(seed))
        elif role == 'keypair_seed':
            rc = self._fn['keypair_seed'](pk, sk, _buf(seed))
            exact = True
        else:
            raise NotApplicable(self._unseeded_why("keygen", "no key-generation entry point"))
        if rc != 0:
            raise VendorError(f"keypair returned {rc}")
        if not exact:
            raise VendorError("keypair drew the wrong amount of randomness")
        return pk.raw, sk.raw

    def _sig_out(self):
        return _ct.create_string_buffer(self.sig_n), _ct.c_size_t(0)

    def _finish(self, rc, sig, siglen, fixed):
        if rc != 0:
            raise VendorError(f"returned {rc}")
        if not fixed and siglen.value != self.sig_n:
            raise VendorError(f"signature length {siglen.value}, FIPS 204 says "
                              f"{self.sig_n}")
        return sig.raw

    def sign_internal(self, pre, m, rnd, sk):
        """Sign_internal(sk, pre || m, rnd): the caller formats M'."""
        if not self.has('sign_internal'):
            raise NotApplicable("no signature_internal entry point")
        sig, siglen = self._sig_out()
        if self.abi == 'pqcrystals':
            rc = self._fn['sign_internal'](sig, _ct.byref(siglen), _buf(m),
                                           _ct.c_size_t(len(m)), _buf(pre),
                                           _ct.c_size_t(len(pre)), _buf(rnd), _buf(sk))
            return self._finish(rc, sig, siglen, False)
        if self.abi == 'mldsa-native-v1':
            rc = self._fn['sign_internal'](sig, _ct.byref(siglen), _buf(m),
                                           _ct.c_size_t(len(m)), _buf(pre),
                                           _ct.c_size_t(len(pre)), _buf(rnd), _buf(sk),
                                           _ct.c_int(0))
            return self._finish(rc, sig, siglen, False)
        rc = self._fn['sign_internal'](sig, _buf(m), _ct.c_size_t(len(m)), _buf(pre),
                                       _ct.c_size_t(len(pre)), _buf(rnd), _buf(sk),
                                       _ct.c_int(0))
        return self._finish(rc, sig, siglen, True)

    def sign_pure(self, m, ctx, rnd, sk):
        role = self.via('sign_pure')
        if role == 'sign_internal':
            if len(ctx) > 255:
                raise NotApplicable("context over 255 bytes cannot be encoded "
                                    "for signature_internal")
            return self.sign_internal(bytes([0, len(ctx)]) + ctx, m, rnd, sk)
        if role is None:
            raise NotApplicable(self._unseeded_why("sign_pure", "no pure signing entry point"))
        sig, siglen = self._sig_out()
        if self.abi == 'oqs' and role == 'sign' and ctx:
            raise NotApplicable("OQS_SIG_*_sign takes no context; a non-empty one "
                                "needs *_sign_with_ctx_str")
        # PQClean's plain signature() takes no context (five arguments); the
        # ref's does (seven). Which one is bound is plain_takes_ctx.
        plain = (self.abi == 'pqcrystals' and role == 'sign'
                 and not self.plain_takes_ctx['sign'])
        if plain and ctx:
            raise NotApplicable(self._no_context('sign'))
        self._queue(rnd)
        if self.abi == 'oqs':
            ctx_args = (_buf(ctx), _ct.c_size_t(len(ctx))) if role == 'sign_ctx' else ()
            rc = self._fn[role](sig, _ct.byref(siglen), _buf(m), _ct.c_size_t(len(m)),
                                *ctx_args, _buf(sk))
            fixed = False
        elif plain:
            rc = self._fn[role](sig, _ct.byref(siglen), _buf(m), _ct.c_size_t(len(m)),
                                _buf(sk))
            fixed = False
        elif self.abi in ('pqcrystals', 'mldsa-native-v1'):
            rc = self._fn[role](sig, _ct.byref(siglen), _buf(m), _ct.c_size_t(len(m)),
                                _buf(ctx), _ct.c_size_t(len(ctx)), _buf(sk))
            fixed = False
        else:
            rc = self._fn[role](sig, _buf(m), _ct.c_size_t(len(m)), _buf(ctx),
                                _ct.c_size_t(len(ctx)), _buf(sk))
            fixed = True
        out = self._finish(rc, sig, siglen, fixed)
        if not self._drained(role, len(rnd)):
            raise VendorError("signing drew the wrong amount of randomness")
        return out

    def sign_prehash(self, ph, oid, hash_alg, ctx, rnd, sk):
        role = self.via('sign_prehash')
        if role == 'sign_internal':
            if len(ctx) > 255:
                raise NotApplicable("context over 255 bytes")
            return self.sign_internal(bytes([1, len(ctx)]) + ctx + oid, ph, rnd, sk)
        if role is None:
            raise NotApplicable("no pre-hash signing entry point")
        alg = _MLDSA_NATIVE_PREHASH.get(hash_alg)
        if alg is None:
            raise NotApplicable(f"{hash_alg} has no MLD_PREHASH constant")
        sig, siglen = self._sig_out()
        v1 = self.abi == 'mldsa-native-v1'
        rc = self._fn[role](sig, *((_ct.byref(siglen),) if v1 else ()), _buf(ph),
                            _ct.c_size_t(len(ph)), _buf(ctx), _ct.c_size_t(len(ctx)),
                            _buf(rnd), _buf(sk), _ct.c_int(alg))
        return self._finish(rc, sig, siglen, not v1)

    def sign_mu(self, mu, rnd, sk):
        role = self.via('sign_mu')
        sig, siglen = self._sig_out()
        v1 = self.abi == 'mldsa-native-v1'
        sl = (_ct.byref(siglen),) if v1 else ()
        if role == 'sign_mu':
            self._queue(rnd)
            rc = self._fn[role](sig, *sl, _buf(mu), _buf(sk))
            out = self._finish(rc, sig, siglen, not v1)
            if not self._drained(role, len(rnd)):
                raise VendorError("signing drew the wrong amount of randomness")
            return out
        if role == 'sign_internal':
            rc = self._fn[role](sig, *sl, _buf(mu), _ct.c_size_t(len(mu)), _buf(b''),
                                _ct.c_size_t(0), _buf(rnd), _buf(sk), _ct.c_int(1))
            return self._finish(rc, sig, siglen, not v1)
        raise NotApplicable(self._unseeded_why("sign_mu", "no external-mu signing entry point"))

    def _sig_arg(self, sig):
        """A signature argument. A fixed-size API reads sig_n bytes, so a
        signature of another length cannot be passed to it at all."""
        if self.abi == 'mldsa-native' and len(sig) != self.sig_n:
            raise NotApplicable("fixed-size signature argument: a signature of "
                                f"{len(sig)} bytes cannot be passed")
        return _buf(sig)

    def _pk_arg(self, pk):
        if len(pk) != self.pk_n:
            raise NotApplicable(f"fixed-size public key argument: a key of "
                                f"{len(pk)} bytes cannot be passed")
        return _buf(pk)

    def _no_context(self, role):
        """Why a case with a context cannot go through the plain `role`
        (signature() or verify()): it takes none. The *_ctx form, where the
        library has one, is the entry point that does."""
        plain, ctx = self.sym[role], self.sym.get(role + '_ctx')
        return (f"{plain} takes no context, as PQClean's api.h declares: a non-empty "
                f"one cannot be passed to it" + (f" and needs {ctx}" if ctx else ""))

    def verify_internal(self, pre, m, sig, pk):
        if not self.has('verify_internal'):
            raise NotApplicable("no verify_internal entry point")
        f, s, p = self._fn['verify_internal'], self._sig_arg(sig), self._pk_arg(pk)
        if self.abi == 'pqcrystals':
            rc = f(s, _ct.c_size_t(len(sig)), _buf(m), _ct.c_size_t(len(m)), _buf(pre),
                   _ct.c_size_t(len(pre)), p)
        elif self.abi == 'mldsa-native-v1':
            rc = f(s, _ct.c_size_t(len(sig)), _buf(m), _ct.c_size_t(len(m)), _buf(pre),
                   _ct.c_size_t(len(pre)), p, _ct.c_int(0))
        else:
            rc = f(s, _buf(m), _ct.c_size_t(len(m)), _buf(pre), _ct.c_size_t(len(pre)),
                   p, _ct.c_int(0))
        return rc == 0

    def verify_pure(self, m, ctx, sig, pk):
        role = self.via('verify_pure')
        if role == 'verify_internal':
            if len(ctx) > 255:
                raise NotApplicable("context over 255 bytes")
            return self.verify_internal(bytes([0, len(ctx)]) + ctx, m, sig, pk)
        if role is None:
            raise NotApplicable("no pure verification entry point")
        f, s, p = self._fn[role], self._sig_arg(sig), self._pk_arg(pk)
        # PQClean's plain verify() takes no context (five arguments); the
        # ref's does (seven). Which one is bound is plain_takes_ctx.
        plain = (self.abi == 'pqcrystals' and role == 'verify'
                 and not self.plain_takes_ctx['verify'])
        if plain and ctx:
            raise NotApplicable(self._no_context('verify'))
        if self.abi == 'oqs':
            if role == 'verify' and ctx:
                raise NotApplicable("OQS_SIG_*_verify takes no context; a non-empty "
                                    "one needs *_verify_with_ctx_str")
            ctx_args = (_buf(ctx), _ct.c_size_t(len(ctx))) if role == 'verify_ctx' else ()
            rc = f(_buf(m), _ct.c_size_t(len(m)), s, _ct.c_size_t(len(sig)), *ctx_args, p)
        elif plain:
            rc = f(s, _ct.c_size_t(len(sig)), _buf(m), _ct.c_size_t(len(m)), p)
        elif self.abi in ('pqcrystals', 'mldsa-native-v1'):
            rc = f(s, _ct.c_size_t(len(sig)), _buf(m), _ct.c_size_t(len(m)), _buf(ctx),
                   _ct.c_size_t(len(ctx)), p)
        else:
            rc = f(s, _buf(m), _ct.c_size_t(len(m)), _buf(ctx), _ct.c_size_t(len(ctx)), p)
        return rc == 0

    def verify_prehash(self, ph, oid, hash_alg, ctx, sig, pk):
        role = self.via('verify_prehash')
        if role == 'verify_internal':
            if len(ctx) > 255:
                raise NotApplicable("context over 255 bytes")
            return self.verify_internal(bytes([1, len(ctx)]) + ctx + oid, ph, sig, pk)
        if role is None:
            raise NotApplicable("no pre-hash verification entry point")
        alg = _MLDSA_NATIVE_PREHASH.get(hash_alg)
        if alg is None:
            raise NotApplicable(f"{hash_alg} has no MLD_PREHASH constant")
        sl = (_ct.c_size_t(len(sig)),) if self.abi == 'mldsa-native-v1' else ()
        rc = self._fn[role](self._sig_arg(sig), *sl, _buf(ph), _ct.c_size_t(len(ph)),
                            _buf(ctx), _ct.c_size_t(len(ctx)), self._pk_arg(pk),
                            _ct.c_int(alg))
        return rc == 0

    def verify_mu(self, mu, sig, pk):
        role = self.via('verify_mu')
        sl = (_ct.c_size_t(len(sig)),) if self.abi == 'mldsa-native-v1' else ()
        if role == 'verify_mu':
            return self._fn[role](self._sig_arg(sig), *sl, _buf(mu),
                                  self._pk_arg(pk)) == 0
        if role == 'verify_internal':
            return self._fn[role](self._sig_arg(sig), *sl, _buf(mu), _ct.c_size_t(len(mu)),
                                  _buf(b''), _ct.c_size_t(0), self._pk_arg(pk),
                                  _ct.c_int(1)) == 0
        raise NotApplicable("no external-mu verification entry point")

    # ---- the edge-case backend (pq_verify.edge.run_dsa) -------------------

    def verify(self, pk, msg, sig, ctx):
        return self.verify_pure(msg, ctx, sig, pk)

    def sign(self, seed, msg, mu, ctx, rnd):
        pk, sk = self.keygen(seed)
        r = bytes.fromhex(rnd) if rnd is not None else bytes(32)
        if mu is not None and msg is None:
            return pk, self.sign_mu(bytes.fromhex(mu), r, sk)
        return pk, self.sign_pure(bytes.fromhex(msg), ctx, r, sk)


# ─────────────────────────────── the audit ───────────────────────────────

_ROUTES = {   # NIST group -> (stage, operation)
    ('sigGen', 'internal', False): ('sigGenInternal', 'sign_internal'),
    ('sigGen', 'internal', True):  ('sigGenMu', 'sign_mu'),
    ('sigGen', 'pure', None):      ('sigGenPure', 'sign_pure'),
    ('sigGen', 'preHash', None):   ('sigGenPreHash', 'sign_prehash'),
    ('sigVer', 'internal', False): ('sigVerInternal', 'verify_internal'),
    ('sigVer', 'internal', True):  ('sigVerMu', 'verify_mu'),
    ('sigVer', 'pure', None):      ('sigVerPure', 'verify_pure'),
    ('sigVer', 'preHash', None):   ('sigVerPreHash', 'verify_prehash'),
}


def _route(mode, g):
    if g.get('signatureInterface') == 'internal':
        return _ROUTES[(mode, 'internal', bool(g.get('externalMu')))]
    return _ROUTES[(mode, g.get('preHash', 'pure'), None)]


def _passed(v):
    return v if isinstance(v, bool) else str(v).lower() == 'true'


def run_acvp(v, load):
    """NIST's keyGen/sigGen/sigVer for v.param_set. Returns
    (tally {stage: [p, t]}, na {stage: [count, reason]}, failures [...])."""
    from .core import _SLHDSA_PREHASH as PREHASH
    tally, na, failures = {}, {}, []

    def rec(stage, ok, why=None, tc=None):
        p, t = tally.get(stage, (0, 0))
        tally[stage] = (p + int(ok), t + 1)
        if not ok and len(failures) < 50:
            failures.append({'stage': stage, 'tcId': tc, 'detail': why})

    def skip(stage, reason):
        c, _ = na.get(stage, (0, reason))
        na[stage] = (c + 1, reason)

    # keyGen. A library behind a harness may keep the seed for its signing key.
    seed_sk = getattr(v, 'seed_sk', False)
    p, e = load('ML-DSA-keyGen-FIPS204')
    exp = {str(t['tcId']): t for g in e['testGroups'] for t in g['tests']}
    for g in p['testGroups']:
        if g.get('parameterSet') != v.param_set:
            continue
        for t in g['tests']:
            ref = exp[str(t['tcId'])]
            try:
                pk, sk = v.keygen(bytes.fromhex(t['seed']))
            except NotApplicable as ex:
                skip('keyGen', str(ex))
                continue
            except VendorError as ex:
                rec('keyGen', False, f"keypair: {ex}", t['tcId'])
                continue
            want_sk = t['seed'] if seed_sk else ref['sk']
            ok = pk.hex().upper() == ref['pk'].upper() and sk.hex().upper() == want_sk.upper()
            rec('keyGen', ok, None if ok else "pk differs from NIST, or sk is not the seed"
                if seed_sk else "pk or sk differs from NIST", t['tcId'])

    for mode in ('sigGen', 'sigVer'):
        p, e = load(f'ML-DSA-{mode}-FIPS204')
        exp = {str(t['tcId']): t for g in e['testGroups'] for t in g['tests']}
        for g in p['testGroups']:
            if g.get('parameterSet') != v.param_set:
                continue
            stage, op = _route(mode, g)
            for t in g['tests']:
                ref = exp[str(t['tcId'])]
                try:
                    ok, why = _one(v, mode, op, g, t, ref, PREHASH)
                except NotApplicable as ex:
                    skip(stage, str(ex))
                    continue
                rec(stage, ok, why, t['tcId'])

    # sigGenVerify. Those vectors leave the public key out; the signing key
    # determines it.
    from .ct_dsa import public_key
    stages = _verified_too(v, na)
    p, e = load('ML-DSA-sigGen-FIPS204')
    exp = {str(t['tcId']): t for g in e['testGroups'] for t in g['tests']}
    for g in p['testGroups']:
        if g.get('parameterSet') != v.param_set or _route('sigGen', g)[0] not in stages:
            continue
        for t in g['tests']:
            signed = dict(t, signature=exp[str(t['tcId'])]['signature'],
                          pk=public_key(v.param_set, bytes.fromhex(t['sk'])).hex())
            try:
                ok, why = _one(v, 'sigVer', _verifier(_route('sigGen', g)[1]), g, signed,
                               {'testPassed': True}, PREHASH)
            except NotApplicable:       # as it was to the signer
                continue
            rec('sigGenVerify', ok, why, t['tcId'])
    return tally, na, failures


def _verifier(op):
    return op.replace('sign', 'verify')


def _verified_too(v, na):
    """The sigGen stages whose signatures v's verifier is given as well
    (sigGenVerify, see the module docstring)."""
    return {stage for stage, op in _ROUTES.values() if op != _verifier(op)
            and (stage in na or stage.replace('Gen', 'Ver') in na) and v.via(_verifier(op))}


def _one(v, mode, op, g, t, ref, PREHASH):
    h = bytes.fromhex
    ctx = h(t.get('context', ''))
    if mode == 'sigGen':
        rnd = bytes(32) if g.get('deterministic') else h(t['rnd'])
        sk = h(t['sk'])
        try:
            if op == 'sign_internal':
                sig = v.sign_internal(b'', h(t['message']), rnd, sk)
            elif op == 'sign_mu':
                sig = v.sign_mu(h(t['mu']), rnd, sk)
            elif op == 'sign_pure':
                sig = v.sign_pure(h(t['message']), ctx, rnd, sk)
            else:
                arc, ph = PREHASH[t['hashAlg']]
                sig = v.sign_prehash(ph(h(t['message'])),
                                     h('06096086480165030402') + bytes([arc]),
                                     t['hashAlg'], ctx, rnd, sk)
        except VendorError as ex:
            return False, f"{v.entry(op)} {ex}"
        ok = sig.hex().upper() == ref['signature'].upper()
        return ok, None if ok else "signature differs from NIST"
    pk, sig = h(t['pk']), h(t['signature'])
    if op == 'verify_internal':
        got = v.verify_internal(b'', h(t['message']), sig, pk)
    elif op == 'verify_mu':
        got = v.verify_mu(h(t['mu']), sig, pk)
    elif op == 'verify_pure':
        got = v.verify_pure(h(t['message']), ctx, sig, pk)
    else:
        arc, ph = PREHASH[t['hashAlg']]
        got = v.verify_prehash(ph(h(t['message'])), h('06096086480165030402') + bytes([arc]),
                               t['hashAlg'], ctx, sig, pk)
    want = _passed(ref['testPassed'])
    return got == want, None if got == want else (
        f"{'accepted' if got else 'rejected'} a signature NIST marks "
        f"{'valid' if want else 'invalid'}")


def _expected_stages(v):
    """The stages the pinned bundle has vectors for, for v.param_set, that v
    has an entry point for: those every vector source must reach
    (pq_verify.coverage). preHashVerify signs with NIST's first key pair, so
    it is one of them wherever the library has its own HashML-DSA signer and
    verifier and the bundle has a keyGen vector for the set."""
    from .coverage import pinned, groups
    stages = set()
    has_key = any(groups(pinned('ML-DSA-keyGen-FIPS204', 'prompt.json'), v.param_set))
    if has_key and v.via('keygen'):
        stages.add('keyGen')
    for mode in ('sigGen', 'sigVer'):
        for g in groups(pinned(f'ML-DSA-{mode}-FIPS204', 'prompt.json'), v.param_set):
            stage, op = _route(mode, g)
            if v.via(op):
                stages.add(stage)
    if has_key and v.via('verify_prehash') == 'verify_prehash' and v.via('sign_prehash'):
        stages.add('preHashVerify')
    if v.unseeded() or getattr(v, 'seed_sk', False):
        stages.add('roundTrip')
    return stages


_NO_KEY_PAIR = "no NIST key pair for this parameter set"


def require_stages(v, tally, na, also=()):
    """Fail, as not_run:<stage>, each stage the vectors should have reached
    through v and none did (pq_verify.coverage): _expected_stages(v)'s, and
    those of `also`, which the caller runs besides. The pre-hash round trips'
    key pair comes from the source's keyGen vectors: without one they did not
    run, which is not the same as not applying."""
    from . import coverage
    expected = _expected_stages(v) | set(also)
    if _verified_too(v, na):
        expected.add('sigGenVerify')
    if 'preHashVerify' in expected and na.get('preHashVerify', (0, None))[1] == _NO_KEY_PAIR:
        del na['preHashVerify']               # not run, which require() now says
    coverage.require(tally, expected, na)


def nist_keypair(load, param_set, seed=False):
    """(pk, sk) of NIST's first keyGen case for the set, or None. `seed`: with
    the seed in place of sk, for a library that takes no expanded key."""
    p, e = load('ML-DSA-keyGen-FIPS204')
    exp = {str(t['tcId']): t for g in e['testGroups'] for t in g['tests']}
    for g in p['testGroups']:
        if g.get('parameterSet') == param_set:
            for t in g['tests']:
                ref = exp[str(t['tcId'])]
                return bytes.fromhex(ref['pk']), bytes.fromhex(t['seed'] if seed else ref['sk'])
    return None


def run_prehash_round_trips(v, keypair, tally, na, failures):
    """preHashVerify (see the module docstring). It checks the library's own
    HashML-DSA verifier, so it is not applicable without one: where pq-verify
    reaches pre-hash verification only through verify_internal, it formats M'
    itself, and NIST's sigVerPreHash already checks that encoding."""
    from .core import _SLHDSA_PREHASH as PREHASH
    stage, n = 'preHashVerify', len(PREHASH)
    sv, vv = v.via('sign_prehash'), v.via('verify_prehash')
    if vv != 'verify_prehash':
        na[stage] = (n, "no pre-hash verification entry point" if vv is None else
                        "no HashML-DSA verifier of its own: pq-verify formats M' itself "
                        "for verify_internal, so no pre-hash code of the library is reached")
        return
    if sv is None:
        na[stage] = (n, "no pre-hash signing entry point to make the signatures")
        return
    round_trip_prehashes(v, keypair, tally, na, failures)


def round_trip_prehashes(v, keypair, tally, na, failures):
    """The preHashVerify round trips through v's sign_prehash and
    verify_prehash (VendorDSA, or the harness adapter), one per pre-hash
    function FIPS 204 approves, with NIST's key pair."""
    from .core import _SLHDSA_PREHASH as PREHASH
    stage, n = 'preHashVerify', len(PREHASH)
    if keypair is None:
        na[stage] = (n, _NO_KEY_PAIR)
        return
    pk, sk = keypair
    m, ctx, rnd = b"pq-verify", b"pq-verify pre-hash round trip", bytes(32)
    p = t = 0
    for name, (arc, h) in PREHASH.items():
        oid, ph = bytes.fromhex('06096086480165030402') + bytes([arc]), h(m)
        try:
            sig = v.sign_prehash(ph, oid, name, ctx, rnd, sk)
            ok = v.verify_prehash(ph, oid, name, ctx, sig, pk)
            why = None if ok else "rejected the signature it made"
        except NotApplicable as ex:
            c, _ = na.get(stage, (0, str(ex)))
            na[stage] = (c + 1, str(ex))
            continue
        except VendorError as ex:
            ok, why = False, f"{v.entry('sign_prehash')} refused to sign: {ex}"
        p, t = p + int(ok), t + 1
        if not ok and len(failures) < 50:
            failures.append({'stage': stage, 'case': f"pre-hash round trip with {name}",
                             'detail': why})
    if t:
        tally[stage] = (p, t)


ROUND_TRIPS = 25                # as many as NIST has key-generation cases per set


def round_trips(own, keypair, tally, na, failures, nists=False):
    """roundTrip (see the module docstring), through `own`: VendorDSA.drawing(),
    or the adapter of a harness that ignores the randomness it is given, or
    keeps its signing keys as seeds. For each signing interface own has with a
    verifier, 25 new key pairs (NIST's `keypair`, where own makes none), and
    with each a signature that own has to accept, and to refuse for a message
    with another last byte. The messages are of 0 to 13,824 bytes; the
    contexts, where own takes one, of 0 to 255. Returns the entry points whose
    results were checked.

    What own makes has to be as long as FIPS 204 says, or its signing key 32
    bytes if it is known to keep the seed (HarnessDSA.detect_key_form): a
    harness can hand back anything, where a C library fills a buffer. `nists`,
    for a harness: one signature more, with NIST's `keypair`. A library whose
    keys have a layout of its own agrees with itself."""
    stage, makes_keys = 'roundTrip', own.via('keygen')
    if not makes_keys and keypair is None:
        return []                           # no key to sign with: not run
    text, seen, p, t = bytes(range(256)) * 54, set(), 0, 0
    signers, unchecked = [], []
    pk_n, sk_n, sig_n = DSA_SIZES[own.param_set]
    if getattr(own, 'seed_sk', False):
        sk_n = 32

    def refused(i, mu):
        """What is wrong with what own made, or None."""
        def signed(sign, verify, m, *ctx):
            sig = sign(m, *ctx, bytes(32), sk)
            if len(sig) != sig_n:
                return f"a signature of {len(sig)} bytes, not {sig_n}"
            if not verify(m, *ctx, sig, pk):
                return "rejected its own signature"
            other = m[:-1] + bytes([m[-1] ^ 1]) if m else b'm'
            return "accepted its signature for another message" if (
                verify(other, *ctx, sig, pk)) else None
        try:
            if makes_keys and i < ROUND_TRIPS:
                pk, sk = own.keygen(bytes([i, mu]) * 16)
                if (len(pk), len(sk)) != (pk_n, sk_n):
                    return f"a key pair of {len(pk)} and {len(sk)} bytes, not {pk_n} and {sk_n}"
                if pk in seen:
                    return "a key pair it had returned before"
                seen.add(pk)
            else:
                pk, sk = keypair
            if mu:
                return signed(own.sign_mu, own.verify_mu, text[i:i + 64])
            m, pure = text[:i ** 3], (own.sign_pure, own.verify_pure)
            try:
                return signed(*pure, m, text[:min(11 * i, 255)])
            except NotApplicable:           # no context can be passed
                return signed(*pure, m, b'')
        except VendorError as ex:
            return f"refused: {ex}"
    for mu, sign, verify in ((0, 'sign_pure', 'verify_pure'), (1, 'sign_mu', 'verify_mu')):
        if not own.via(sign):
            continue
        if not own.via(verify):
            unchecked.append(own.entry(sign))
            continue
        signers.append(own.entry(sign))
        for i in range(ROUND_TRIPS + nists):
            why = refused(i, mu)
            p, t = p + (why is None), t + 1
            if why and len(failures) < 50:
                failures.append({'stage': stage, 'detail': why, 'case': (
                    f"key pair {i + 1}, " if i < ROUND_TRIPS else "NIST's key pair, ")
                    + ("an external mu" if mu else f"a {len(text[:i ** 3])}-byte message")})
    if not signers:
        na[stage] = (ROUND_TRIPS, "no signing entry point with a verifier to check it: "
                                  "what the library makes from its own randomness is not "
                                  "checked")
        return []
    tally[stage] = (p, t)
    if unchecked:
        na[stage] = (ROUND_TRIPS, f"no entry point verifies what {unchecked[0]} signs")
    return ([own.entry('keygen')] if makes_keys else []) + signers


def run_accumulated(v, param_set, n, tally, na):
    """CCTV's accumulated keygen + deterministic-signing cases through v
    (VendorDSA, or any object with its keygen / sign_pure / verify_pure).
    Records stage 'accumulated' in tally, or its reason in na."""
    if not n:
        return None
    from . import accumulated as _acc
    try:
        ok, why = _acc.run_dsa(v, param_set, n)
    except NotApplicable as exc:
        na['accumulated'] = (1, f"CCTV accumulated vectors: {exc}")
        return None
    except VendorError as exc:
        ok, why = False, f"refused a valid input: {exc}"
    tally['accumulated'] = (int(ok), 1)
    return {'cases': n, 'ok': ok, 'detail': why,
            'source': _acc.source(param_set, n)}


_OP_OF_STAGE = {
    'keyGen': 'keygen',
    'sigGenInternal': 'sign_internal', 'sigGenPure': 'sign_pure',
    'sigGenPreHash': 'sign_prehash', 'sigGenMu': 'sign_mu',
    'sigVerInternal': 'verify_internal', 'sigVerPure': 'verify_pure',
    'sigVerPreHash': 'verify_prehash', 'sigVerMu': 'verify_mu',
}


def pqverify_audit_dsa(so_path, param_set='ML-DSA-65', abi=None, symbols=None,
                       prompt_dir=None, vector_dir=None, live=False, verbose=True,
                       edge=True, accumulated=10_000, prefix=None, constant_time=False):
    """Audit a third-party ML-DSA library end to end; see the module docstring.

    Returns None when the library cannot be audited at all (an ambiguous
    symbol, or no entry point for any stage). Otherwise a dict with
    'detail' {stage: (p, t)}, 'not_applicable' {stage: (count, reason)},
    'via' {stage: symbol}, 'failures', 'rng' findings, 'edge', 'status' and,
    with constant_time, 'constant_time' (pq_verify/ct_dsa.py, CONSTANT-TIME.md).
    """
    v = VendorDSA(so_path, param_set, abi=abi, symbols=symbols, prefix=prefix)
    try:
        return _audit_dsa(v, param_set, prompt_dir, vector_dir, live, verbose, edge,
                          accumulated, constant_time)
    finally:
        v.close()


def _constant_time(v, param_set):
    """--constant-time: ({stage: (p, t)}, result). Key generation and signing
    under memcheck, judged by the library's own declassifications. A library
    that cannot be judged that way is CANNOT VERIFY, never a pass."""
    from . import ct_dsa
    from .ct_audit import Unavailable
    if not ct_dsa.hooked(v.path):
        why = ("the library does not carry pq-verify's constant-time shim: ML-DSA's "
               "rejection loop branches on secret-derived values by design, and only the "
               "library's own declarations of what is public, compiled in and hooked, "
               "tell those branches from a leak (CONSTANT-TIME.md, section 1)")
        return {'cannot-verify': (0, 1)}, {'cannot_verify': why}
    kp, sg = v.sym.get('keypair_seed'), v.sym.get('sign_internal')
    if v.abi != 'mldsa-native' or not (kp and sg):
        why = ("the declassification policy covers mldsa-native 2.x's internal API "
               "(keypair_internal, signature_internal) only (CONSTANT-TIME.md, section 3)")
        return {'cannot-verify': (0, 1)}, {'cannot_verify': why}
    import subprocess
    try:
        r = ct_dsa.run_dsa(v.path, param_set, kp, sg)
    except ct_dsa.NotHooked as exc:
        return {'cannot-verify': (0, 1)}, {'cannot_verify': str(exc)}
    except subprocess.TimeoutExpired as exc:
        # As --audit-fndsa does: a run that did not finish fails the stage,
        # saying why, and the NIST results stand. It used to raise.
        return ({'unavailable': (0, 1)},
                {'unavailable': f"the run under memcheck did not finish within "
                                f"{exc.timeout:g} s"})
    except (Unavailable, RuntimeError, OSError) as exc:
        # Asked for and not run is not a pass: a stage that fails, saying why.
        return {'unavailable': (0, 1)}, {'unavailable': str(exc)}
    return dict(r['stages']), r


def _print_constant_time(ct):
    if 'cannot_verify' in ct:
        print(f"  CANNOT VERIFY  constant time: {ct['cannot_verify']}")
        return
    if 'unavailable' in ct:
        print(f"  FAIL  constant time: could not run ({ct['unavailable']})")
        return
    c = ct['coverage']
    print(f"  constant time: {ct['policy']} site table; {c['native_calls']} signing calls "
          f"judged outside Valgrind, {c['memcheck_calls']} under memcheck "
          f"({c['memcheck_attempts']} attempts, hint-weight rejection "
          f"{'exercised' if c['hint_rejections'] else 'NOT exercised'})")
    for op, (p, t) in ct['stages'].items():
        print(f"  {'PASS' if p == t else 'FAIL'}  ct:{op:12s} {p}/{t}   no secret-dependent branch "
              f"or address beyond what the library declared public")
        for lk in ct['leaks'][op][:3]:
            print(f"        ✗ {lk['kind']} in {lk['function']} ({lk['count']} report(s))")
        for f in ct['findings'][op][:3]:
            print(f"        ✗ {f}")
        if len(ct['findings'][op]) > 3:
            print(f"        ... and {len(ct['findings'][op]) - 3} more; see the JSON report")
    from .ct_audit import division_note, reachability_note
    print(f"        {division_note(ct)}")
    _rn = reachability_note(ct)
    if _rn:
        print(f"        {_rn}")


def _audit_dsa(v, param_set, prompt_dir, vector_dir, live, verbose, edge, accumulated,
               constant_time=False):
    from .core import (DEGRADED, _load_vector_json, _pkg_dir, _vector_label,
                       _ACVP_BASE)
    import json as _j
    if v.ambiguous:
        from .symbols import ambiguity_message
        print(ambiguity_message(v.path, v.ambiguous, _ROLES, "--dsa-symbol ROLE=SYMBOL"))
        DEGRADED['skipped_checks'].append(f'DSA audit ({param_set})')
        return None
    if not any(v.via(op) for op in set(_OP_OF_STAGE.values())):
        print(f"  Cannot audit {v.path}: no ML-DSA entry point found for "
              f"{param_set}.")
        hint = [e for e in exported_symbols(v.path)
                if any(k in e.lower() for k in ('sign', 'keypair', 'verify'))][:8]
        if hint:
            print(f"    exported: {hint}")
        DEGRADED['skipped_checks'].append(f'DSA audit ({param_set})')
        return None

    _local = prompt_dir or vector_dir
    if not _local and not live:
        _local = _os.path.join(_pkg_dir(), "vectors")
    dirs = ('ML-DSA-keyGen-FIPS204', 'ML-DSA-sigGen-FIPS204', 'ML-DSA-sigVer-FIPS204')

    def load(d):
        if _local:
            base = _os.path.join(_local, d)
            return (_load_vector_json(_os.path.join(base, "prompt.json"), f"{d}/prompt.json"),
                    _load_vector_json(_os.path.join(base, "expectedResults.json"),
                                      f"{d}/expectedResults.json"))
        import urllib.request
        g = lambda f: _j.loads(urllib.request.urlopen(_ACVP_BASE + d + "/" + f,
                                                      timeout=60).read())
        return g("prompt.json"), g("expectedResults.json")

    via = {s: v.entry(op) for s, op in _OP_OF_STAGE.items()}
    if verbose:
        print("=" * 68)
        print(f"  THIRD-PARTY ML-DSA AUDIT — {param_set}")
        print(f"  library : {v.name}   (calling convention: {v.abi})")
        _rng = ("liboqs's OQS_randombytes_custom_algorithm hook: randomised APIs audited"
                if isinstance(v._rng, _OQSRNG) else
                "pqv_randombytes linked: randomised APIs audited" if v.has('rng') else
                "not linked: seed-taking APIs against NIST's answers, the rest by round trip"
                if v.unseeded() else "not linked: seed-taking APIs only")
        print(f"  harness : {_rng}")
        print(f"  vectors : {_vector_label(_local, *dirs)}")
        print("=" * 68)

    tally, na, failures = run_acvp(v, load)
    via['sigGenVerify'] = " / ".join(sorted({via[s.replace('Gen', 'Ver')]
                                             for s in _verified_too(v, na)}))
    keypair = nist_keypair(load, param_set)
    run_prehash_round_trips(v, keypair, tally, na, failures)
    if 'preHashVerify' in tally:
        via['preHashVerify'] = f"{v.entry('sign_prehash')} / {v.entry('verify_prehash')}"
    if v.unseeded():
        via['roundTrip'] = " / ".join(round_trips(v.drawing(), keypair, tally, na, failures))

    edge_res = None
    if edge:
        from .edge import run_dsa, sources as _edge_sources
        edge_res = run_dsa(v, param_set)
        edge_res['vectors'] = _edge_sources()
        for stage, (p, t) in edge_res['stages'].items():
            tally['edge:' + stage] = (p, t)

    acc_res = run_accumulated(v, param_set, accumulated, tally, na)

    ct_res = None
    if constant_time:
        ct_stages, ct_res = _constant_time(v, param_set)
        for op, st in ct_stages.items():
            tally['ct:' + op] = st

    bounds = outside_writes(*v._fn.values())
    if bounds['outside_total']:
        tally['bounds'] = (0, 1)
    # A stage the source's vectors did not reach was not checked
    # (pq_verify.coverage).
    from . import coverage
    require_stages(v, tally, na)
    p_all = sum(p for p, _ in tally.values())
    t_all = sum(t for _, t in tally.values())
    na_all = sum(c for c, _ in na.values()) + (edge_res or {}).get('not_applicable', 0)
    # Each stage's outcome, and the verdict from them alone (pq_verify.verdict),
    # with the randomness findings, which are outside the stages. The stages
    # this audit requires are named, so one that never ran is not run, not
    # absent: NIST's above, as not_run:<stage>; and, where they were asked
    # for, the edge cases, the accumulated vectors and constant time's
    # operations. An unhooked library is CANNOT VERIFY for constant time, as
    # is a run whose constant time could not start or whose vectors left a
    # stage unreached; when nothing else fails, that is the result, not
    # FINDINGS PRESENT.
    from . import verdict as V
    cannot = {'ct:cannot-verify', 'ct:unavailable'}
    required, no_case = [], set(na)
    if edge_res is not None:
        required += ['edge:' + s for s in EDGE_STAGES]
        no_case |= {'edge:' + s for s in edge_res.get('stages_not_applicable', ())}
    if accumulated:
        required.append('accumulated')
    if constant_time and not cannot & set(tally):
        from .ct_dsa import OPS
        required += ['ct:' + op for op in OPS]
    outcomes = V.stage_outcomes(tally, required=required, cannot=cannot,
                                not_applicable=no_case)
    status, verified = V.verdict(outcomes, findings=bool(v.rng_findings))
    if verbose:
        for s in STAGES:
            if coverage.NOT_RUN + s in tally:
                print(f"  FAIL  {s:15s} no NIST vector ran: not checked")
            if s in tally:
                p, t = tally[s]
                print(f"  {'PASS' if p == t else 'FAIL'}  {s:15s} {p}/{t}   via {via[s]}")
            if s in na:
                c, why = na[s]
                print(f"  n/a   {s:15s} {c} vector(s): {why}")
        if coverage.NOT_RUN + 'preHashVerify' in tally:
            print("  FAIL  preHashVerify   no NIST key pair to sign with: not checked")
        if 'preHashVerify' in tally:
            p, t = tally['preHashVerify']
            print(f"  {'PASS' if p == t else 'FAIL'}  preHashVerify   {p}/{t}   via "
                  f"{via['preHashVerify']}")
        if 'preHashVerify' in na:
            c, why = na['preHashVerify']
            print(f"  n/a   preHashVerify   {c} check(s): {why}")
        if coverage.NOT_RUN + 'roundTrip' in tally:
            print("  FAIL  roundTrip       no round trip ran: not checked")
        if 'roundTrip' in tally:
            p, t = tally['roundTrip']
            print(f"  {'PASS' if p == t else 'FAIL'}  roundTrip       {p}/{t}   via "
                  f"{via['roundTrip']}")
        if 'roundTrip' in na:
            c, why = na['roundTrip']
            print(f"  n/a   roundTrip       {c} check(s): {why}")
        if edge_res is not None:
            print(f"  edge cases: {edge_res['vectors']}")
            for s in EDGE_STAGES:
                if s in edge_res['stages']:
                    p, t = edge_res['stages'][s]
                    print(f"  {'PASS' if p == t else 'FAIL'}  edge:{s:10s} {p}/{t}")
            if edge_res.get('not_applicable'):
                print(f"  n/a   edge        {edge_res['not_applicable']} vector(s) the API "
                      f"cannot express (fixed-size or out-of-range arguments"
                      + (", or a seed or rnd it draws itself)" if v.unseeded() else ")"))
        if acc_res:
            print(f"  {'PASS' if acc_res['ok'] else 'FAIL'}  accumulated     "
                  f"{int(acc_res['ok'])}/1   {acc_res['detail']}")
        elif 'accumulated' in na:
            print(f"  n/a   accumulated     {na['accumulated'][1]}")
        for f in (failures + (edge_res or {}).get('failures', []))[:5]:
            print(f"        ✗ {f.get('stage')} {f.get('tcId') or f.get('case')}: "
                  f"{f.get('detail')}")
        for r in v.rng_findings[:3]:
            print(f"        ✗ randomness: {r}")
        if ct_res is not None:
            _print_constant_time(ct_res)
        V.print_never_ran(outcomes)
        print_bounds(bounds)
        print("=" * 68)
        print(f"  RESULT: {p_all}/{t_all} — {status}"
              + (f"   ({na_all} not applicable to this API)" if na_all else ""))
        print("  This audits the vendor's OWN keygen/sign/verify against NIST's")
        print("  vectors and Wycheproof's edge cases. " + (
            "Constant time: branches and addresses only, not timing, power or "
            "intermediate values." if constant_time else "It is not a side-channel review."))
        print("=" * 68)
    return {'verified': verified, 'status': status, 'outcomes': outcomes,
            'passed': p_all, 'total': t_all,
            'detail': tally, 'not_applicable': {k: list(x) for k, x in na.items()},
            'not_applicable_total': na_all, 'via': via, 'abi': v.abi,
            'harness': v.has('rng'), 'failures': failures,
            'rng': list(v.rng_findings), 'rng_keys': list(v.rng_keys),
            'edge': edge_res, 'library': v.path,
            'accumulated': acc_res, 'constant_time': ct_res, 'bounds': bounds,
            'vectors': _vector_label(_local, *dirs),
            'symbols': {k: s for k, s in v.sym.items() if s}}
