"""ML-KEM libraries that keep a decapsulation key as its seed d || z.

FIPS 203 allows it (section 7.1), and Go's crypto/mlkem does it. NIST's
decapsulation vectors carry the expanded key alone, which such a library
refuses. Through 2.24.0 --audit-harness knew one only by KeyGen handing back
the seed it was sent, and looked no further:

  - a correct library that draws its own randomness, as Go's public API does,
    was FINDINGS PRESENT: it was sent NIST's keys, and its refusals counted as
    failures;
  - one that takes its seeds was VERIFIED whatever its Decaps returned, if the
    audit was called from Python without the edge cases and the accumulated
    vectors: nothing else scores it;
  - with them, its Decaps was never given a seed of the wrong length, and one
    that takes expanded keys too was not asked NIST's.

One whose own keys are neither seeds nor expanded keys was VERIFIED as well, if
it draws its own randomness and its Decaps takes them besides NIST's.

Now the library is asked. NIST's keys are not applicable only if its own are
64 bytes, its Decaps takes a published seed, and it refuses every one of
NIST's. Its Decaps then has to give the answers Wycheproof publishes for seeds
(stage decapsSeed), whatever else is left out.

Excusing it from NIST's keys without that would have turned the false alarm
into a false pass: round trips show that a library agrees with itself, and one
written to FIPS 203's draft, or to Kyber, does.
"""
import functools
import hashlib
import os

import pytest

from tests.test_pqverify import _failing
from tests.test_own_randomness import _harness_audit

_SEEDS = {"ML-KEM-512": 160, "ML-KEM-768": 161, "ML-KEM-1024": 162}
_either_way = pytest.mark.parametrize("own", (True, False),
                                      ids=["its own randomness", "takes its seeds"])


@functools.lru_cache(maxsize=None)
def _mlkem(ps, draft):
    """kyber-py's ML-KEM. `draft`: as in FIPS 203's draft of 2023, and in
    Kyber, KeyGen expands d without the parameter set."""
    from kyber_py.ml_kem.ml_kem import ML_KEM
    from kyber_py import ml_kem

    class Draft(ML_KEM):
        def _k_pke_keygen(self, d):
            G = self._G
            self._G = lambda x: G(x[:32])
            try:
                return super()._k_pke_keygen(d)
            finally:
                del self._G
    final = getattr(ml_kem, ps.replace("-", "_"))
    if draft:
        k = Draft.__new__(Draft)
        k.__dict__.update(final.__dict__)
        return k
    return final


@functools.lru_cache(maxsize=None)
def _expanded(ps, draft, seed):
    return _mlkem(ps, draft)._keygen_internal(seed[:32], seed[32:])


@functools.lru_cache(maxsize=None)
def _decapsulated(ps, dk, c):
    return _mlkem(ps, False)._decaps_internal(dk, c)


# Forms that FIPS 203 does not have: what each makes of a seed and its dk.
_MALFORMED = {"a seed and a byte": lambda seed, dk: seed + b"\0",
              "a byte and a seed": lambda seed, dk: b"\0" + seed,
              "an expanded key and a byte": lambda seed, dk: dk + b"\0",
              "a seed and its expanded key": lambda seed, dk: seed + dk}


class _Library:
    """An ML-KEM library behind the harness protocol: it takes and returns
    what the protocol names, and a ValueError is its refusal. It is correct,
    keeps its keys as seeds and takes no other, but for what it is told:

      own        it draws its own randomness, and ignores what it is sent
      draft      it expands a seed as FIPS 203's draft did
      kyber      its shared secret is derived as Kyber's was
      rejects    what Decaps does with a modified ciphertext: "zeros" returns
                 an all-zero secret, "error" refuses it
      zeros      Decaps returns an all-zero secret
      refuses    Decaps refuses every key
      lax        Decaps cuts or pads a seed of up to 200 bytes to 64
      expanded   Decaps takes expanded keys too: "checked", or "unchecked",
                 without FIPS 203's hash check
      keeps      what its own keys are: "swapped", z || d; "expanded"; or in a
                 form that Decaps takes besides: "name", 64 bytes by which it
                 looks the key up, or one that _MALFORMED has
      seeds      False: Decaps takes no seeds
    """

    def __init__(self, ps, own=False, draft=False, kyber=False, rejects=None, zeros=False,
                 refuses=False, lax=False, expanded=None, keeps="seed", seeds=True):
        self.ps, self.own, self.draft, self.kyber, self.rejects = ps, own, draft, kyber, rejects
        self.zeros, self.refuses, self.lax, self.expanded = zeros, refuses, lax, expanded
        self.keeps, self.seeds, self.known = keeps, seeds, {}

    def _secret(self, K, c, z=None):
        """What it returns for FIPS 203's shared secret K."""
        if z is not None and K == hashlib.shake_256(z + c).digest(32):
            if self.rejects == "error":
                raise ValueError("decapsulation failed")
            if self.rejects == "zeros":
                return bytes(32)
            K = z if self.kyber else K
        return hashlib.shake_256(K + hashlib.sha3_256(c).digest()).digest(32) if self.kyber else K

    def ML_KEM_KeyGen(self, randomness):
        seed = os.urandom(64) if self.own else randomness
        if len(seed) != 64:
            raise ValueError("a seed is 64 bytes")
        ek, dk = _expanded(self.ps, self.draft, seed)
        own = {"seed": seed, "swapped": seed[32:] + seed[:32], "expanded": dk}.get(self.keeps)
        if own is None:
            own = (hashlib.sha3_512(ek).digest() if self.keeps == "name"
                   else _MALFORMED[self.keeps](seed, dk))
            self.known[own] = dk
        return {"ek": ek, "dk": own}

    def ML_KEM_Encaps(self, ek, randomness):
        m = os.urandom(32) if self.own else randomness
        K, c = _mlkem(self.ps, False)._encaps_internal(ek, m)
        return {"c": c, "K": self._secret(K, c)}

    def ML_KEM_Decaps(self, c, dk):
        if self.refuses or len(dk) == 64 and not self.seeds and dk not in self.known:
            raise ValueError("no such key")
        if dk in self.known:
            dk = self.known[dk]
        elif len(dk) == 64 or self.lax and len(dk) <= 200:
            dk = _expanded(self.ps, self.draft, dk[:64].ljust(64, b"\0"))[1]
        elif not self.expanded:
            raise ValueError("a decapsulation key is 64 bytes")
        elif self.expanded == "unchecked":
            dk = dk[:-64] + hashlib.sha3_256(dk[len(dk) // 2 - 48:-64]).digest() + dk[-32:]
        K = self._secret(_decapsulated(self.ps, dk, c), c, dk[-32:])
        return {"K": bytes(32) if self.zeros else K}


def _audit(ps="ML-KEM-512", edge=False, accumulated=0, **library):
    """--audit-harness's result for that library, in this process."""
    pytest.importorskip("kyber_py")
    from pq_verify import harness_audit

    class Here(harness_audit.Harness):
        def __init__(self, argv, timeout=None):
            self.implementation, self.calls = "a library in this process", 0
            self.library = _Library(ps, **library)
            self.functions = [f for f in dir(self.library) if f.startswith("ML_KEM_")]

        def call(self, function, inputs=None, params=None):
            self.calls += 1
            try:
                return getattr(self.library, function)(**inputs)
            except ValueError as exc:
                raise harness_audit.Refused(str(exc)) from None

        def close(self):
            pass
    return harness_audit.pqverify_audit_harness(
        ["in this process"], ps, verbose=False, edge=edge, accumulated=accumulated, start=Here)


@_either_way
@pytest.mark.parametrize("ps", _SEEDS)
def test_a_correct_library_that_keeps_seeds_is_verified(ps, own):
    """The false alarm, for each parameter set. What stands in for NIST's 10
    decapsulation vectors and 10 key checks is in the report."""
    r = _audit(ps, own=own)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    made = {"roundTrip": (25, 25)} if own else {"keyGen": (25, 25), "encaps": (25, 25)}
    assert r["detail"] == dict(made, ekCheck=(10, 10), decapsSeed=(_SEEDS[ps],) * 2)
    for stage in ("decaps", "dkCheck"):
        count, why = r["not_applicable"][stage]
        assert count == 10 and "refused all of NIST's" in why and "(decapsSeed)" in why
    assert r["deterministic"]["seed_form_dk"] is True


@_either_way
@pytest.mark.parametrize("fault, drawn, given", [
    (dict(draft=True), "decapsSeed", "keyGen decapsSeed"),
    (dict(kyber=True), "decapsSeed", "encaps decapsSeed"),
    (dict(rejects="zeros"), "decapsSeed", "decapsSeed"),
    (dict(rejects="error"), "decapsSeed", "decapsSeed"),
    (dict(zeros=True), "roundTrip decapsSeed", "decapsSeed"),
    (dict(refuses=True), "decaps dkCheck roundTrip", "decapsSeed"),
], ids=["expands seeds as FIPS 203's draft", "Kyber's shared secret",
        "zeros for implicit rejection", "an error for implicit rejection", "a zero secret",
        "refuses every key"])
def test_its_decaps_is_held_to_published_answers(fault, drawn, given, own):
    """Where it draws its own randomness, the first four faults pass every
    round trip. Where it takes its seeds, the last four were VERIFIED, 60/60:
    nothing looked at its Decaps. One that refuses every key is not known to
    take a seed, unless KeyGen gave back the one it was sent."""
    r = _audit(own=own, **fault)
    assert r["status"] == "FINDINGS PRESENT"
    assert _failing(r) == set((drawn if own else given).split()), r["detail"]


def test_its_own_keys_have_to_be_the_seeds_of_its_public_keys():
    """Decaps is right, and the keys it is given are not."""
    r = _audit(own=True, keeps="swapped")
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"roundTrip"}
    assert r["detail"]["roundTrip"] == (0, 25) and r["detail"]["decapsSeed"] == (160, 160)
    r = _audit(keeps="swapped")
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"keyGen", "decapsSeed"}
    assert r["detail"]["keyGen"] == (0, 25) and "dk is not d || z" in r["failures"][0]["detail"]


@_either_way
def test_its_decaps_has_to_refuse_a_seed_of_the_wrong_length(own):
    """Where it takes its seeds it was asked through KeyGen alone, which
    refuses first: a Decaps without a length check was VERIFIED."""
    r = _audit(edge=True, own=own, lax=True)
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"edgeLength"}
    assert {f["detail"] for f in r["failures"]} == {"wrong-length input accepted"}
    r = _audit(edge=True, own=own)
    assert r["status"] == "VERIFIED" and r["detail"]["edgeLength"] == (60, 60)


@_either_way
def test_one_that_takes_expanded_keys_too_is_asked_nists(own):
    """Its keys are seeds, and NIST's vectors apply to it all the same. Where
    it takes its seeds it was not asked them: VERIFIED, without FIPS 203's
    hash check of an expanded key."""
    r = _audit(edge=True, own=own, expanded="unchecked")
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"dkCheck", "edgeDk"}
    r = _audit(edge=True, own=own, expanded="checked")
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"]["decaps"] == r["detail"]["dkCheck"] == (10, 10)
    assert r["detail"]["edgeDk"] == (2, 2) and r["detail"]["decapsSeed"] == (160, 160)


@_either_way
def test_one_whose_own_keys_are_expanded_is_held_to_nists_alone(own):
    """A Decaps that also takes a seed does not make its keys seeds: KeyGen
    still has to give back FIPS 203's expanded one."""
    r = _audit(own=own, keeps="expanded", expanded="checked")
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"]["decaps"] == r["detail"]["dkCheck"] == (10, 10)
    assert "decapsSeed" not in r["detail"] and not r["deterministic"]["seed_form_dk"]


@_either_way
@pytest.mark.parametrize("keeps", _MALFORMED)
def test_its_own_keys_have_to_be_seeds_or_expanded(keeps, own):
    """A Decaps that takes the published keys may take its own in any form
    besides. Where the library draws its own randomness it was VERIFIED."""
    r = _audit(own=own, keeps=keeps, expanded="checked")
    assert r["status"] == "FINDINGS PRESENT"
    assert _failing(r) == {"roundTrip" if own else "keyGen"}, r["detail"]
    assert r["detail"]["decaps"] == r["detail"]["dkCheck"] == (10, 10)
    if own:
        n = len(_MALFORMED[keeps](bytes(64), bytes(1632)))
        assert r["detail"]["roundTrip"] == (0, 25)
        assert {f["detail"] for f in r["failures"]} == {f"dk is {n} bytes, not 1632"}


def test_64_byte_keys_that_are_no_seeds_excuse_it_from_nothing():
    """A library whose keys are names it looks up, as a device's may be. If
    its Decaps also takes an expanded key it is asked NIST's, and its own are
    wrong; if it takes nothing published, no answer of its Decaps could be
    checked."""
    r = _audit(own=True, keeps="name", seeds=False, expanded="checked")
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"roundTrip"}
    assert r["failures"][0]["detail"] == "dk is 64 bytes, not 1632"
    assert r["detail"]["decaps"] == (10, 10) and "decapsSeed" not in r["detail"]
    assert r["deterministic"]["seed_form_dk"] is False
    r = _audit(own=True, keeps="name", seeds=False)
    assert r["status"] == "FINDINGS PRESENT" and r["detail"]["decaps"] == (0, 10)


@pytest.mark.parametrize("expanded", (None, "checked"), ids=["", "expanded keys too"])
def test_a_name_that_decaps_takes_besides_seeds_is_known_only_by_keygens_answer(expanded):
    """What LIMITS.md says is not found. Where KeyGen takes the seed it is
    sent, it has to give that seed back."""
    r = _audit(own=True, keeps="name", expanded=expanded)
    assert r["status"] == "VERIFIED" and r["detail"]["decapsSeed"] == (160, 160)
    r = _audit(keeps="name", expanded=expanded)
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"keyGen"}


@_either_way
def test_a_library_in_the_contained_worker_keeps_no_seeds(monkeypatch, own):
    """The worker calls functions that take the expanded key. A 64-byte key
    there is wrong, and excuses it from nothing."""
    from pq_verify.harness_audit import Harness
    monkeypatch.setattr(Harness, "derandomised", True, raising=False)
    r = _audit(own=own)
    assert r["status"] == "FINDINGS PRESENT" and r["not_applicable"] == {}
    assert r["detail"]["decaps"] == (0, 10) and "decapsSeed" not in r["detail"]


@_either_way
def test_without_the_published_seeds_it_is_not_verified(monkeypatch, own):
    """Every other edge case passes, and says nothing of Decaps. One that
    draws its own randomness is not even known to take a seed."""
    from pq_verify import edge
    every = edge.kem_cases
    monkeypatch.setattr(edge, "kem_cases", lambda ps: [
        case for case in every(ps) if case[3] != "decaps_seed"])
    r = _audit(edge=True, own=own)
    assert "decapsSeed" not in r["detail"]
    if own:
        assert r["status"] == "FINDINGS PRESENT" and r["detail"]["decaps"] == (0, 10)
    else:
        assert r["status"] == "CANNOT VERIFY" and not _failing(r)
        assert [s for s, o in r["outcomes"].items() if o == "not_run"] == ["decapsSeed"]


def test_every_edge_case_is_asked_or_said_not_to_apply():
    """Through the pipe, as a harness runs: the 1,408 cases of ML-KEM-512."""
    for own, left_out in (((), 11), (("own",), 305)):
        r = _harness_audit("ML-KEM-512", "seed-dk", *own, edge=True)
        assert r["status"] == "VERIFIED", r["failures"][:3]
        asked = sum(t for s, (_, t) in r["detail"].items() if s.startswith(("edge", "decapsSeed")))
        count, why = r["not_applicable"]["edge"]
        assert count == left_out and asked + left_out == 1408
        assert r["detail"]["decapsSeed"] == (160, 160) and r["detail"]["edgeLength"] == (60, 60)
        assert "refused all of NIST's" in why and ("ignores" in why) is bool(own)


def test_what_the_published_seeds_check_is_as_limits_md_says():
    """How many there are, and how many take implicit rejection: K is then
    SHAKE256(z || c), which needs no key to compute."""
    import pathlib
    import re
    from pq_verify.edge import kem_cases, kem_seeds
    rejected = []
    for ps, count in _SEEDS.items():
        cases = [(a, K) for _, _, _, kind, a, K in kem_cases(ps) if kind == "decaps_seed"]
        assert len(cases) == len(kem_seeds(ps)) == count
        rejected.append(sum(hashlib.shake_256(z + c).digest(32) == K for (_, z, c), K in cases))
    limits = re.sub(r"\s+", " ", (pathlib.Path(__file__).parent.parent / "LIMITS.md").read_text())
    assert (f"{min(_SEEDS.values())} to {max(_SEEDS.values())} shared secrets per parameter set, "
            f"{min(rejected)} to {max(rejected)} of them by implicit rejection") in limits
