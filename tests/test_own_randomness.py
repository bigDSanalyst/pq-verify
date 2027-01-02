"""What an implementation makes from randomness of its own.

NIST's key-generation, encapsulation and signing vectors hand an
implementation its randomness and compare what it makes of it. One that draws
its own cannot be held to them. Through 2.24.0, --audit-harness, --audit-dsa,
--audit-slhdsa and --audit-contained called those checks not applicable and
looked no further: an ML-KEM harness whose shared secrets were all zero, and an
ML-DSA library whose signatures covered the first part of a message, were
VERIFIED.

Now the implementation's own Decaps or Verify, which NIST's vectors do score,
has to accept what it makes (stage roundTrip). And a check of NIST's is not
applicable only where two calls with the same seed gave two results: never
because of a refusal, and never in the contained worker, whose functions take
the seed as an argument.

tests/data/crucible_ref_harness.py draws its own randomness when told "own",
mlkem_ref.c when built with -DMUT_OWN_COINS, the two ML-DSA libraries when
built with -DPQVTEST_AS_SHIPPED, and slhdsa_oqs_shim.c, liboqs's SLH-DSA, when
built with -DPQVTEST_NO_HOOK.
"""
import contextlib
import hashlib
import io
import types

import pytest

from tests.test_pqverify import (_SLHDSA_OQS_128F, _audit_shim, _contained, _contained_lib,
                                 _dsa_shim, _failing, _ref_harness, _slhdsa_audit, _slhdsa_oracle)


# ----------------------------------------------------------------------
# --audit-harness
# ----------------------------------------------------------------------

def _harness_audit(ps, *argv, **kw):
    """The audit of the reference harness, run with `argv`."""
    pytest.importorskip("kyber_py")
    pytest.importorskip("dilithium_py")
    from pq_verify.harness_audit import pqverify_audit_harness
    for k, v in (("accumulated", 0), ("edge", False)):
        kw.setdefault(k, v)
    return pqverify_audit_harness(_ref_harness() + list(argv), ps, verbose=False, **kw)


# The round trips of a harness's audit: 25 of its own keys, and for ML-DSA one
# of NIST's as well.
_TRIPS = {"ML-KEM-512": 25, "ML-DSA-44": 26}


@pytest.mark.parametrize("ps, made", [
    ("ML-KEM-512", ("keyGen", "encaps")),
    ("ML-DSA-44", ("keyGen", "sigGenPure", "sigGenPreHash", "sigGenInternal"))],
    ids=["ML-KEM", "ML-DSA"])
def test_a_harness_that_draws_its_own_randomness_is_verified_by_round_trip(ps, made):
    """The control for the faults below. NIST's answers stay not applicable,
    because two calls gave two results, and the report says what was checked
    in their place. A harness held to NIST's answers has no such stage."""
    r = _harness_audit(ps, "none", "own", accumulated=100)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"]["roundTrip"] == (_TRIPS[ps],) * 2
    assert r["not_applicable"]["accumulated"][0] == 1       # a hash over 100 seeds' answers
    if ps == "ML-DSA-44":                                   # as a harness held to NIST's has
        assert r["detail"]["preHashVerify"] == (12, 12)
    for stage in made:
        assert stage not in r["detail"]
        assert "two calls, two" in r["not_applicable"][stage][1]
    assert len([n for n in r["harness_notes"] if "round trip instead (roundTrip)" in n]) == 2
    seeded = _harness_audit(ps, "none")
    assert seeded["status"] == "VERIFIED" and "roundTrip" not in seeded["detail"]


_K_DIFFERS = "Decaps(dk, c) is not the K that Encaps(ek) gave with c"


@pytest.mark.parametrize("ps, argv, why", [
    ("ML-KEM-512", "zero-K own", _K_DIFFERS),
    ("ML-KEM-512", "wrong-dk own", _K_DIFFERS),
    ("ML-KEM-512", "two-keys", "a key pair it had returned before"),
    ("ML-KEM-512", "bad-ek own", "refused its own key or ciphertext: ValueError: Validation of "
                                 "encapsulation key failed: e = ValueError('Modulus check "
                                 "failed, t_hat does not encode correctly')"),
    ("ML-DSA-44", "first-kib own", "rejected its own signature"),
    ("ML-DSA-44", "wrong-dk own", "rejected its own signature"),
    ("ML-DSA-44", "two-keys", "a key pair it had returned before"),
], ids=["ML-KEM: a zero secret", "ML-KEM: a wrong dk", "ML-KEM: two key pairs",
        "ML-KEM: an invalid key", "ML-DSA: signs the first KiB", "ML-DSA: a wrong sk", "ML-DSA: two key pairs"])
def test_a_fault_in_what_such_a_harness_makes_is_found(ps, argv, why):
    """Each was VERIFIED: every other stage passes."""
    r = _harness_audit(ps, *argv.split())
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"roundTrip"}
    assert r["detail"]["roundTrip"][1] == _TRIPS[ps]
    assert {f["detail"] for f in r["failures"]} == {why}


@pytest.mark.parametrize("ps, exact", [
    ("ML-KEM-512", ("encaps", "decaps")), ("ML-DSA-44", ("sigGenPure", "sigGenInternal"))],
    ids=["ML-KEM", "ML-DSA"])
def test_the_operations_that_take_their_randomness_stay_held_to_nists_answers(ps, exact):
    """Only KeyGen draws its own here."""
    r = _harness_audit(ps, "seedless")
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"]["roundTrip"] == (_TRIPS[ps],) * 2 and "keyGen" in r["not_applicable"]
    for stage in exact:
        assert r["detail"][stage][0] > 0 and stage not in r["not_applicable"]


def test_such_a_harness_still_has_to_refuse_an_invalid_key():
    """That takes no seed. The audit put none of Wycheproof's 1,408 edge cases
    to a harness with randomness of its own, and NIST's ten invalid keys miss
    this fault: the last coefficient of the key is not checked."""
    r = _harness_audit("ML-KEM-512", "lax-ek", "own", edge=True)
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"edgeEk"}
    assert "ignores" in r["not_applicable"]["edge"][1]


def test_each_edge_case_is_left_out_for_the_randomness_it_needs_and_no_other():
    """KeyGen alone draws its own, Encaps alone, both: the cases left out of
    the third are those of the first and those of the second."""
    left_out = []
    for argv in (["seedless"], ["own-m"], ["none", "own"]):
        r = _harness_audit("ML-KEM-512", *argv, edge=True)
        assert r["status"] == "VERIFIED", (argv, r["failures"][:3])
        left_out.append(r["not_applicable"]["edge"][0])
        assert left_out[-1] + sum(t for s, (_, t) in r["detail"].items()
                                  if s.startswith("edge")) == 1408
    assert min(left_out) > 0 and left_out[0] + left_out[1] == left_out[2] < 1408, left_out


@pytest.mark.parametrize("ps", ("ML-KEM-512", "ML-DSA-44"))
def test_a_refusal_does_not_excuse_a_harness_from_nists_answers(ps):
    """KeyGen refuses a seed it has been sent before. That is not a second
    result: ML-KEM's 25 seeds were not applicable, and the ML-DSA audit ended
    in a traceback, without a report."""
    r = _harness_audit(ps, "used-seed")
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"]["keyGen"] == (25, 25) and "roundTrip" not in r["detail"]


def test_the_message_format_is_the_verifiers_when_the_signer_draws_its_own_rnd():
    """Crucible's liboqs harness: M with an empty context, signed by
    OQS_SIG_sign(). The format was settled by comparing signatures with
    NIST's, which such a signer never returns, so a correct harness was
    FINDINGS PRESENT: NIST's valid signatures were sent in the wrong one."""
    r = _harness_audit("ML-DSA-44", "external", "own")
    assert r["deterministic"]["message"] == "M, empty context"
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"]["roundTrip"] == (26, 26) and r["detail"]["sigVerPure"][0] > 0
    assert _harness_audit("ML-DSA-44", "none", "own")["deterministic"]["message"] == "M'"


@pytest.mark.parametrize("takes, settled", [
    ({b"\0\0m"}, "M'"), ({b"m"}, "M, empty context"), ({b"\0\0m", b"m"}, "M'"), (set(), "M'")],
    ids=["M'", "M", "both", "neither"])
def test_only_a_valid_signature_without_a_context_settles_the_message_format(
        monkeypatch, takes, settled):
    """Wycheproof's other signatures are to be refused in either format. And
    it is only settled by a verifier that takes one format and not the other:
    the protocol's stays, and the vectors report what is wrong."""
    from pq_verify import edge
    from pq_verify.harness_audit import HarnessDSA
    monkeypatch.setattr(edge, "dsa_cases", lambda param_set: [
        ("sigVerify", "", (), "verify", (b"pk", b"m", b"invalid", b"", False), False),
        ("sigVerify", "", (), "verify", (b"pk", b"m", b"on a context", b"ctx", True), True),
        ("sigVerify", "", (), "verify", (b"pk", b"m", b"valid", b"", False), True)])
    harness, asked = HarnessDSA(types.SimpleNamespace(implementation="a stand-in"),
                                "ML-DSA-44"), set()
    harness.det_sign = False
    monkeypatch.setattr(harness, "_verify",
                        lambda pk, m, sig: asked.add(sig) or m in takes)
    assert harness.detect_convention(None) == settled and asked == {b"valid"}


def _hashed(n, *parts):
    return hashlib.shake_128(b"|".join(parts)).digest(n)


class _KEMOfHashes:
    """HarnessKEM's operations with ML-KEM-512's lengths, K a hash of what
    both sides have. For what the round trips ask and how they score it."""

    def __init__(self, ek=800, dk=1632, c=768, K=32, refuses=False, seed_dk=False):
        self.ek, self.dk, self.c, self.K = ek, dk, c, K
        self.refuses, self.seed_dk = refuses, seed_dk

    def keygen(self, d, z):
        ek = _hashed(self.ek, d, z)
        return ek, _hashed(self.dk, ek)

    def encaps(self, ek, m):
        from pq_verify.harness_audit import Refused
        if self.refuses:
            raise Refused("bad key")
        c = _hashed(self.c, ek, m)
        return c, self.decaps(_hashed(self.dk, ek), c)

    def decaps(self, dk, c):
        return _hashed(self.K, dk, c)


@pytest.mark.parametrize("fault, why", [
    ({}, None),
    ({"dk": 64, "seed_dk": True}, None),
    ({"refuses": True}, "refused its own key or ciphertext: bad key"),
    ({"ek": 801}, "ek is 801 bytes, not 800"),
    ({"dk": 1633}, "dk is 1633 bytes, not 1632"),
    ({"dk": 64}, "dk is 64 bytes, not 1632"),
    ({"dk": 1632, "seed_dk": True}, "dk is 1632 bytes, not 64"),
    ({"c": 767}, "c is 767 bytes, not 768"),
    ({"K": 31}, "K is 31 bytes, not 32"),
], ids=["none", "none, its keys are seeds", "refuses its own keys", "a public key a byte too long",
        "a secret key a byte too long", "a seed, which its Decaps does not take",
        "an expanded key, where it keeps seeds", "a ciphertext a byte too short",
        "a secret a byte too short"])
def test_what_a_round_trip_holds_ml_kem_to(fault, why):
    from pq_verify.harness_audit import _kem_round_trips
    seen = []
    _kem_round_trips(_KEMOfHashes(**fault), "ML-KEM-512", lambda *a: seen.append(a))
    assert seen == [("roundTrip", why is None, f"key pair and ciphertext {i}", why)
                    for i in range(1, 26)]


# ----------------------------------------------------------------------
# --audit-contained: the functions take the seed
# ----------------------------------------------------------------------

def test_a_library_whose_functions_take_the_seed_is_held_to_nists_answers(monkeypatch):
    """What the contained worker promises (Harness.derandomised), on any
    platform: two results for one seed are wrong there, not inapplicable, and
    so is a 64-byte decapsulation key, which a library in the worker could
    answer with to be excused NIST's."""
    from pq_verify.harness_audit import Harness
    monkeypatch.setattr(Harness, "derandomised", True, raising=False)
    r = _harness_audit("ML-KEM-512", "none", "own")
    assert r["status"] == "FINDINGS PRESENT" and r["not_applicable"] == {}
    assert (r["detail"]["keyGen"], r["detail"]["encaps"]) == ((0, 25), (0, 25))
    r = _harness_audit("ML-KEM-512", "seed-dk")
    assert r["status"] == "FINDINGS PRESENT" and r["not_applicable"] == {}
    assert r["detail"]["decaps"] == (0, 10)


def test_a_contained_library_that_ignores_its_seed_fails_as_in_process(tmp_path):
    """It was VERIFIED, 56/56, with 1,475 checks not applicable, where
    --audit-kem finds 476 wrong answers."""
    from pq_verify.core import pqverify_audit_kem
    pytest.importorskip("kyber_py")
    so = _contained_lib(tmp_path, defines=("MUT_OWN_COINS",))
    r = _contained(so, edge=True)
    with contextlib.redirect_stdout(io.StringIO()):
        in_process = pqverify_audit_kem(so, "ML-KEM-512", accumulated=0)
    assert r["status"] == in_process["status"] == "FINDINGS PRESENT"
    assert [n for n in r["harness_notes"] if "keyGen ignores the seed it is given" in n]
    assert (r["detail"]["keyGen"], r["detail"]["encaps"]) == ((0, 25), (0, 25))
    for stage in ("keyGen", "encaps", "decaps", "ekCheck", "dkCheck", "edgeValid", "edgeEk",
                  "edgeDk"):
        assert r["detail"][stage] == in_process["detail"][stage], stage
    assert set(r["not_applicable"]) == {"edge"}         # wrong-length inputs to a C function


# ----------------------------------------------------------------------
# --audit-dsa: a build as it ships
# ----------------------------------------------------------------------

_KEYPAIR = "PQCLEAN_MLDSA65_CLEAN_crypto_sign_keypair"
_SIGNATURE = "PQCLEAN_MLDSA65_CLEAN_crypto_sign_signature"


def _shipped(tmp_path, source="mldsa_pqclean_shim.c", hide=(), flags=(), **functions):
    """A library without its internal functions and without the harness: its
    key generation and signing draw from the system."""
    return _dsa_shim(tmp_path, source=source, harness=False, flags=(
        "-DPQVTEST_AS_SHIPPED", *flags,
        *(f"-D{s}=pqvtest_hidden{i}" for i, s in enumerate(hide))), **functions)


def test_a_build_that_draws_its_own_randomness_is_verified_by_round_trip(tmp_path):
    """And says so: its key generation and signing were "no keypair_internal"
    and "no pure signing entry point", beside the functions that do both."""
    from pq_verify.report import to_json_dsa
    so, keep = _shipped(tmp_path)
    r = _audit_shim(so, edge=False)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"]["roundTrip"] == (25, 25)
    assert r["via"]["roundTrip"] == f"{_KEYPAIR} / {_SIGNATURE}_ctx"
    why = ("{} draws its own randomness, and the library is not linked with pq-verify's "
           "randomness harness")
    assert r["not_applicable"]["keyGen"] == [25, why.format(_KEYPAIR)]
    assert r["not_applicable"]["sigGenPure"] == [30, why.format(_SIGNATURE + "_ctx")]
    assert r["not_applicable"]["sigGenMu"] == [30, "no external-mu signing entry point"]
    scope = to_json_dsa(r, param_set="ML-DSA-65")["scope"]
    assert scope["complete"] is False
    assert "no entry point of this build can be given them" in scope["statement"]


@pytest.mark.parametrize("source, route", [
    ("mldsa_shim.c", "keypair"), ("mldsa_native_shim.c", "keypair_seed")],
    ids=["through the harness", "through its internal functions"])
def test_a_library_that_can_be_handed_its_randomness_has_no_round_trips(tmp_path, source, route):
    """NIST's answers hold for all it makes: nothing is left to a round trip."""
    from pq_verify.dsa_audit import VendorDSA, _expected_stages
    lib = VendorDSA(_dsa_shim(tmp_path, source=source)[0], "ML-DSA-65")
    assert lib.via("keygen") == route and lib.unseeded() == []
    assert "keyGen" in _expected_stages(lib) and "roundTrip" not in _expected_stages(lib)


def _of_the_first_kib(sk, m, rnd):
    from dilithium_py.ml_dsa import ML_DSA_65
    return ML_DSA_65._sign_internal(sk, m[:1024], rnd)


def _not_its_secret_key(seed):
    from dilithium_py.ml_dsa import ML_DSA_65
    return ML_DSA_65.key_derive(seed)[0], ML_DSA_65.key_derive(bytes(32))[1]


def _always_the_same(seed):
    from dilithium_py.ml_dsa import ML_DSA_65
    return ML_DSA_65.key_derive(bytes(32))


@pytest.mark.parametrize("fault, why", [
    ({"sign": _of_the_first_kib}, "rejected its own signature"),
    ({"keypair": _not_its_secret_key}, "rejected its own signature"),
    ({"keypair": _always_the_same}, "a key pair it had returned before"),
], ids=["signs the first KiB", "a key pair that does not match", "one key pair"])
def test_a_fault_in_what_such_a_build_makes_is_found(tmp_path, fault, why):
    """Each was VERIFIED: NIST's vectors reached only the verifier."""
    from pq_verify.dsa_audit import pqverify_audit_dsa
    from pq_verify.report import to_json_dsa
    so, keep = _shipped(tmp_path, **fault)
    with contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_audit_dsa(so, "ML-DSA-65", edge=False, accumulated=0)
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"roundTrip"}
    assert "  FAIL  roundTrip  " in out.getvalue()
    assert {f["detail"] for f in r["failures"]} == {why}
    doc = to_json_dsa(r, param_set="ML-DSA-65")
    assert doc["finding_keys"] == ["stage:roundTrip"] and doc["finding_rules"] == ["PQV008"]
    assert "signatures from its own randomness verify; first: key pair " in doc["findings"][0]


def test_what_a_round_trip_does_not_show_is_in_limits_md(tmp_path, monkeypatch):
    """A library whose secret vectors are all zero, made from a counter: its
    signatures are valid, so it is VERIFIED. If this fails, LIMITS.md says too
    much."""
    import itertools
    import pathlib
    limits = (pathlib.Path(__file__).resolve().parents[1] / "LIMITS.md").read_text("utf-8")
    assert ("an ML-DSA library whose secret vectors are all zero passes, and so does one that "
            "counts where it should draw randomness") in " ".join(limits.split())
    ML_DSA_65 = pytest.importorskip("dilithium_py.ml_dsa").ML_DSA_65
    nothing = [ML_DSA_65.M.vector([ML_DSA_65.R([0] * 256)] * n) for n in (5, 6)]
    monkeypatch.setattr(ML_DSA_65, "_expand_vector_from_seed", lambda rho_prime: nothing)
    assert ML_DSA_65.key_derive(bytes(32))[0][32:] == bytes(1920)       # planted: t = 0
    drawn = itertools.count()
    so, keep = _shipped(tmp_path, keypair=lambda seed: ML_DSA_65.key_derive(
        next(drawn).to_bytes(32, "big")))
    r = _audit_shim(so, edge=False)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert next(drawn) == 25 and r["detail"]["roundTrip"] == (25, 25)


def test_a_build_with_half_of_them_is_checked_as_far_as_it_goes(tmp_path, monkeypatch):
    """A signer and no key generation signs with NIST's key pair, and without
    one the check was not run. Key generation and no signer cannot be checked,
    and the report says that."""
    from pq_verify import dsa_audit
    signer, keep = _shipped(tmp_path, hide=(_KEYPAIR,))
    r = _audit_shim(signer, edge=False)
    assert r["status"] == "VERIFIED" and r["detail"]["roundTrip"] == (25, 25)
    assert r["via"]["roundTrip"] == _SIGNATURE + "_ctx"
    assert r["not_applicable"]["keyGen"] == [25, "no key-generation entry point"]
    maker, keep2 = _shipped(tmp_path, hide=(_SIGNATURE, _SIGNATURE + "_ctx"))
    r = _audit_shim(maker, edge=False)
    assert "roundTrip" not in r["detail"] and r["via"]["roundTrip"] == ""
    count, why = r["not_applicable"]["roundTrip"]
    assert count == 25 and "what the library makes from its own randomness is not checked" in why
    monkeypatch.setattr(dsa_audit, "nist_keypair", lambda *a: None)
    r = _audit_shim(signer, edge=False)
    assert (r["status"], r["outcomes"]["not_run:roundTrip"]) == ("CANNOT VERIFY", "not_run")


def test_a_signer_with_no_verifier_is_not_said_to_be_checked(tmp_path):
    """mldsa-native's signature_extmu() without its verify_extmu(): the round
    trips are signature()'s alone, and the report names only what they hold."""
    native = "PQVTEST_MLDSA_NATIVE_MLDSA65_"
    so, keep = _shipped(tmp_path, source="mldsa_native_shim.c", hide=(native + "verify_extmu",))
    r = _audit_shim(so, edge=False)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"]["roundTrip"] == (25, 25)
    assert r["via"]["roundTrip"] == f"{native}keypair / {native}signature"
    assert r["not_applicable"]["roundTrip"] == [
        25, f"no entry point verifies what {native}signature_extmu signs"]


def _round_trips(tmp_path, sign=lambda m: m, verify=lambda m: m, **shim):
    """round_trips() over a library whose signatures are hashes of what it is
    handed: (the stage's result, its failures, each message signed). `sign`
    and `verify` say what of a message the signer and the verifier cover."""
    from pq_verify import dsa_audit
    signed = []

    def signature(sk, m, rnd):
        signed.append(m)
        return _hashed(3309, sk[:1952], sign(m))
    so, keep = _shipped(
        tmp_path, keypair=lambda seed: (_hashed(1952, seed), _hashed(1952, seed) + bytes(2080)),
        sign=signature, verify=lambda pk, m, sig: sig == _hashed(3309, pk, verify(m)), **shim)
    tally, na, failures = {}, {}, []
    dsa_audit.round_trips(dsa_audit.VendorDSA(so, "ML-DSA-65").drawing(), None, tally, na,
                          failures)
    assert na == {}
    return tally["roundTrip"], failures, signed


def test_each_signing_interface_is_asked_over_messages_and_contexts_of_all_sizes(tmp_path):
    """mldsa-native's public API: signature() and signature_extmu(), 25 each."""
    from pq_verify.dsa_audit import NotApplicable, VendorDSA
    native = {"source": "mldsa_native_shim.c"}
    lib = VendorDSA(_shipped(tmp_path, **native)[0], "ML-DSA-65")
    assert lib.unseeded() == ["keygen", "sign_pure", "sign_mu"]
    with pytest.raises(NotApplicable, match="_signature_extmu draws its own randomness"):
        lib.sign_mu(bytes(64), bytes(32), bytes(4032))
    result, failures, signed = _round_trips(tmp_path, **native)
    assert (result, failures, len(signed)) == ((50, 50), [], 50)
    pure, mu = signed[:25], signed[25:]
    assert {m[0] for m in pure} == {0} and {len(m[2:]) for m in mu} == {64}
    assert all(m[2:] == bytes(range(m[2], m[2] + 64)) for m in mu)      # and no byte after it
    contexts = [m[1] for m in pure]
    assert (min(contexts), max(contexts)) == (0, 255)
    sizes = [len(m) - 2 - m[1] for m in pure]
    assert (min(sizes), max(sizes)) == (0, 13824)
    assert len(set(pure)) == len(set(mu)) == 25
    # a fault in one interface is found there, and the other passes
    for sign, where in ((lambda m: m[:-1] if m[:2] == b"mu" else m, "an external mu"),
                        (lambda m: m if m[:2] == b"mu" else m[1:], None)):
        result, failures, _ = _round_trips(tmp_path, sign, **native)
        assert result == (25, 50) and len(failures) == 25
        assert {"an external mu" in f["case"] for f in failures} == {where is not None}


def test_a_signer_that_takes_no_context_is_asked_without_one(tmp_path):
    """PQClean's plain signature() and verify(), its *_ctx forms left out."""
    result, failures, signed = _round_trips(tmp_path, flags=("-DPQVTEST_NO_CTX",))
    assert (result, failures) == ((25, 25), [])
    assert {m[:2] for m in signed} == {bytes(2)} and len({len(m) for m in signed}) == 25
    result, failures, _ = _round_trips(tmp_path, lambda m: m[1:], flags=("-DPQVTEST_NO_CTX",))
    assert result == (0, 25) and {f["detail"] for f in failures} == {"rejected its own signature"}


def test_a_refusal_in_a_round_trip_is_a_failure(monkeypatch, tmp_path):
    from pq_verify import dsa_audit

    def refuse(self, *a):
        raise dsa_audit.VendorError("signing returned -1")
    monkeypatch.setattr(dsa_audit.VendorDSA, "sign_pure", refuse)
    result, failures, _ = _round_trips(tmp_path)
    assert result == (0, 25) and {f["detail"] for f in failures} == {
        "refused: signing returned -1"}


# ----------------------------------------------------------------------
# --audit-slhdsa: a liboqs that does not export its hook
# ----------------------------------------------------------------------

def _no_hook(tmp_path, *flags):
    """liboqs's API from a library that keeps OQS_randombytes_custom_algorithm
    to itself, as one that was linked with an export list may: it draws from
    the system, and NIST's seeds cannot be given to it."""
    return _slhdsa_oracle(tmp_path, shim="slhdsa_oqs_shim.c", flags=(
        "-DPQVTEST_NO_HOOK", *(f"-DPQVTEST_{f}" for f in flags)))


_UNSEEDED = ("keyGenRBG", "sigGenPure", "sigGenPreHash")
_WRONG_ALIKE = "signed something other than FIPS 205's M'"


def test_a_liboqs_without_its_hook_is_verified_by_round_trip(tmp_path):
    """It was VERIFIED before too, without a look at any key pair or signature
    that its public API makes. What needs no seed is checked as in a liboqs
    with its hook, and that one has no round trips: NIST's answers hold for
    all it makes."""
    from pq_verify.report import to_json_slhdsa_audit
    r = _slhdsa_audit(_no_hook(tmp_path))
    assert r["abi"] == "oqs" and r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"] == dict({s: n for s, n in _SLHDSA_OQS_128F.items() if s not in _UNSEEDED},
                               roundTrip=(37, 37))          # 25, and the 12 pre-hash algorithms
    assert r["via"]["roundTrip"] == ("OQS_SIG_slh_dsa_pure_sha2_128f_{keypair,sign,verify}, and "
                                     "OQS_SIG_slh_dsa_<hash>_prehash_sha2_128f_{keypair,sign,verify}")
    for stage in _UNSEEDED:
        assert r["not_applicable"][stage] == [_SLHDSA_OQS_128F[stage][1], (
            "liboqs draws its own randomness: it exports no OQS_randombytes_custom_algorithm "
            "hook to serve NIST's")]
    assert r["not_applicable"]["rbgFailure"][1].startswith("liboqs's random-bytes function returns")
    assert "rng" not in r["symbols"]
    doc = to_json_slhdsa_audit(r, param_set="SLH-DSA-SHA2-128f")
    assert doc["verified"] and doc["scope"]["complete"] is False
    assert doc["stages"]["roundTrip"] == {"passed": 37, "total": 37, "via": r["via"]["roundTrip"]}
    hooked = _slhdsa_audit(_slhdsa_oracle(tmp_path, shim="slhdsa_oqs_shim.c"))
    assert hooked["detail"] == _SLHDSA_OQS_128F and hooked["via"]["roundTrip"] is None


@pytest.mark.parametrize("faults, passed, why", [
    ("FIRST_KIB", {"roundTrip": 23}, "rejected the signature it made"),
    ("WRONG_SK", {"roundTrip": 0}, "rejected the signature it made"),
    ("NO_KEYPAIR_RNG", {"roundTrip": 1}, "a key pair it had returned before"),
    ("KEYPAIR_FAILS", {"roundTrip": 0}, "key generation returned -1"),
    ("REFUSES_CTX", {"roundTrip": 25}, "refused to sign"),
    # The pure algorithm's two signing entry points: the one that takes a
    # context ignores it, and the one that takes none signs under one.
    ("DROP_CTX", {"roundTrip": 25, "contextLength": 6}, "rejected the signature it made"),
    ("PLAIN_CTX", {"roundTrip": 24, "contextLength": 5}, "rejected the signature it made"),
    # Its verifier makes the same mistake, and accepts the signature.
    ("PLAIN_CTX VERIFY_PLAIN_CTX", {"roundTrip": 24}, _WRONG_ALIKE),
    ("WRONG_SHA3_512", {"roundTrip": 36, "preHashVerify": 11}, _WRONG_ALIKE),
], ids=["signs the first KiB", "a key pair that does not match", "one key pair",
        "makes no key pair", "refuses a context", "ignores the context",
        "signs under a context of its own", "and verifies under it",
        "signs and verifies with a wrong hash"])
def test_a_fault_in_what_such_a_liboqs_makes_is_found(tmp_path, faults, passed, why):
    """Each was VERIFIED, 97/97: NIST's vectors reached the verifiers and the
    internal functions only."""
    from pq_verify.report import to_json_slhdsa_audit
    r = _slhdsa_audit(_no_hook(tmp_path, *faults.split()))
    assert r["status"] == "FINDINGS PRESENT"
    assert {s: p for s, (p, t) in r["detail"].items() if p != t} == passed
    assert r["detail"]["roundTrip"][1] == 37
    assert {f["detail"] for f in r["failures"]
            if f["stage"] in ("roundTrip", "preHashVerify")} == {why}
    doc = to_json_slhdsa_audit(r, param_set="SLH-DSA-SHA2-128f")
    assert set(doc["finding_keys"]) == {f"stage:{s}" for s in passed}
    assert set(doc["finding_rules"]) == {"PQV016"}


@pytest.mark.parametrize("faults", ("", "WRONG_SHA3_512", "PLAIN_CTX VERIFY_PLAIN_CTX"),
                         ids=["correct", "a pre-hash function", "an empty context"])
def test_such_a_liboqs_without_its_internal_verifier_is_held_to_its_own_word(tmp_path, faults):
    """Then nothing but NIST's vectors says which message the verifiers hash,
    and they hold few valid signatures: what signer and verifier get wrong
    alike is VERIFIED. If this fails, LIMITS.md says too much."""
    import pathlib
    limits = (pathlib.Path(__file__).resolve().parents[1] / "LIMITS.md").read_text("utf-8")
    assert ("a pre-hash function or an empty context that signer and verifier get wrong alike "
            "goes unseen") in " ".join(limits.split())
    r = _slhdsa_audit(_no_hook(tmp_path, "NO_INTERNAL", *faults.split()))
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"]["roundTrip"] == (37, 37) and r["detail"]["preHashVerify"] == (12, 12)
    assert {"sigGenInternal", "sigVerInternal"} <= set(r["not_applicable"])


def test_its_round_trips_ask_for_messages_and_contexts_of_all_sizes(tmp_path, monkeypatch):
    """Through the entry point for a context and the one without, each time
    with a new key pair of the algorithm that signs."""
    from pq_verify import slhdsa_audit as S
    lib = S.VendorSLHDSAOQS(_no_hook(tmp_path), "SLH-DSA-SHA2-128f").drawing()
    asked, made, sign, keypair = [], [], lib._sign, lib.keypair_rbg
    monkeypatch.setattr(lib, "_sign", lambda ph, m, ctx, sk, rnd: (
        asked.append((ph, len(m), len(ctx), sk)) or sign(ph, m, ctx, sk, rnd)))
    monkeypatch.setattr(lib, "keypair_rbg", lambda draw, ph: made.append(ph) or keypair(draw, ph))
    tally = S._Tally()
    S._round_trips(tally, lib)
    assert tally.detail == {"roundTrip": (37, 37)} and tally.na == {}
    assert made == [ph for ph, *_ in asked] == [None] * 25 + list(S.PREHASHES)
    pure = asked[:25]
    assert [m for _, m, _, _ in pure] == [i ** 3 for i in range(25)]        # 0 to 13,824
    contexts = [ctx for _, _, ctx, _ in pure]
    assert contexts[::2] == [0] * 13 and contexts[1::2] == sorted(set(contexts[1::2]))
    assert (contexts[1], contexts[-2]) == (12, 255)
    assert len({sk for *_, sk in asked}) == 37


def test_a_library_that_can_be_handed_its_randomness_is_held_to_nists_answers(
        tmp_path, monkeypatch):
    """slhdsa-c's API, and a liboqs with its hook: no round trips. NIST's
    signing vectors say which message is signed, with each pre-hash function."""
    from pq_verify import slhdsa_audit as S
    monkeypatch.setattr(S, "_round_trips", lambda *a: pytest.fail("round trips"))
    for shim, kind in (("slhdsa_shim.c", S.VendorSLHDSA), ("slhdsa_oqs_shim.c", S.VendorSLHDSAOQS)):
        so = _slhdsa_oracle(tmp_path, shim=shim)
        lib = S.open_library(so, "SLH-DSA-SHA2-128f")
        assert type(lib) is kind and not lib.unseeded() and not lib.draws
        assert _slhdsa_audit(so)["status"] == "VERIFIED"
    r = _slhdsa_audit(_slhdsa_oracle(tmp_path, shim="slhdsa_oqs_shim.c",
                                     flags=("-DPQVTEST_WRONG_SHA3_512",)))
    assert {s: (p, t) for s, (p, t) in r["detail"].items() if p != t} == {
        "sigGenPreHash": (22, 24)}
