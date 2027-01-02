"""ML-DSA libraries that keep a signing key as the 32-byte seed.

KeyGen expands 32 random bytes into the key pair, and a library may keep those
in place of the 2,560 to 4,896 bytes they expand to. Go's crypto/mldsa and
pyca/cryptography do, and take nothing else for a signing key. NIST's signing
vectors carry expanded keys alone, which such a library refuses. Through
2.24.0 --audit-harness did not know one:

  - a correct library was FINDINGS PRESENT: the seed it gave back was not
    NIST's expanded key, and its refusals of NIST's keys counted as failures;
  - one that draws all its own randomness, as both do through their public
    APIs, is never handed NIST's keys. Once those no longer counted against
    it, nothing but its own Verify scored its keys and its Sign. That agrees
    with them if they are wrong in the same way: keys of 33 bytes, or seeds
    expanded as FIPS 204's draft did.

Now the library is asked, as an ML-KEM library is (test_seed_form_keys.py).
Its keys are seeds if they are 32 bytes long and either it gives back the seed
it is sent or its Sign takes a published one. Its Sign then has to make the
signatures that Wycheproof publishes for seeds (stage sigGenSeed), whatever
else is left out. NIST's keys are not applicable only if it refuses every one.
And no library is known by its own keys alone: what it makes has to be of
FIPS 204's lengths, and its Sign has to work with a key of NIST's as well.

Wycheproof's messages are of 64 bytes at most, and it has no pre-hash case. So
what such a library signs is also verified, for messages of up to 13,824 bytes
(stage roundTrip), and its Verify has to accept NIST's own signatures
(sigGenVerify, test_nists_signatures.py).
"""
import functools
import hashlib

import pytest

from pq_verify.dsa_audit import DSA_SIZES
from tests.test_nists_signatures import (HASHES, LONG, MODES, Library, audit, keys, misnames,
                                         mldsa, modes)
from tests.test_pqverify import _failing

# The signatures published for a seed, and those that need no context.
_SEEDS = {"ML-DSA-44": (74, 71), "ML-DSA-65": (84, 81), "ML-DSA-87": (75, 72)}
_LENGTH = {ps: sk_n for ps, (_, sk_n, _) in DSA_SIZES.items()}          # of an expanded key


@functools.lru_cache(maxsize=None)
def _draft(ps):
    """ML-DSA as in FIPS 204's draft of 2023, where KeyGen expands the seed
    without the parameter set."""
    from dilithium_py.ml_dsa.ml_dsa import ML_DSA

    class Draft(ML_DSA):
        def _keygen_internal(self, zeta):
            h = self._h
            self._h = lambda x, n: h(x[:32] if len(x) == 34 else x, n)
            try:
                return super()._keygen_internal(zeta)
            finally:
                del self._h
    d = Draft.__new__(Draft)
    d.__dict__.update(mldsa(ps).__dict__)
    return functools.lru_cache(maxsize=None)(d._keygen_internal)


# A form of signing key: what KeyGen makes of the seed z and its expanded key
# sk, how long that is (n: the expanded key's length), and the expanded key
# that Sign makes of it again (x expands a seed). "another seed" is a seed, and
# not the public key's; those below it are malformed.
_FORMS = {
    "seed": (lambda z, sk: z, lambda n: 32, lambda k, x: x(k)),
    "expanded": (lambda z, sk: sk, lambda n: n, lambda k, x: k),
    "another seed": (lambda z, sk: bytes([z[0] ^ 1]) + z[1:], lambda n: 32, lambda k, x: x(k)),
    "no bytes": (lambda z, sk: b"", lambda n: 0, lambda k, x: x(bytes(32))),
    "31 bytes": (lambda z, sk: z[:31], lambda n: 31, lambda k, x: x(k + b"\0")),
    "33 bytes": (lambda z, sk: z + b"\0", lambda n: 33, lambda k, x: x(k[:32])),
    "64 bytes": (lambda z, sk: z + bytes(32), lambda n: 64, lambda k, x: x(k[:32])),
    "reversed": (lambda z, sk: z[::-1], lambda n: 32, lambda k, x: x(k[::-1])),
    "cut short": (lambda z, sk: sk[:-1], lambda n: n - 1, lambda k, x: k + b"\0"),
    "seed and expanded": (lambda z, sk: z + sk, lambda n: n + 32, lambda k, x: k[32:]),
    "another order": (lambda z, sk: sk[32:64] + sk[:32] + sk[64:], lambda n: n,
                      lambda k, x: k[32:64] + k[:32] + k[64:]),
}


class _Library(Library):
    """A library that keeps its signing keys as seeds and takes no other. It
    is correct, but for what it is told, which may be Library's own, or:

      draft    it expands a seed as FIPS 204's draft did
      keeps    the form of its own signing keys (_FORMS), or "name", 32 bytes
               by which Sign looks up the key
      late     how many of its keys are right before one is not
      takes    the forms of key that Sign takes, if not that one
      lax      Sign cuts or pads a key of any other length to a seed
      refuses  the expanded keys that Sign refuses, of those it would take
      forges   Sign signs with another key than the expanded one it is given
      fixed    Sign ignores the rnd it is sent, and signs with the same one
               every time, if it does not draw its own
      prefix   "pk" or "signature": its own have a byte more, in front, and
               its Verify takes them with it and without
    """

    def __init__(self, ps, own="", form="M'", draft=False, keeps="seed", late=0, takes=None,
                 lax=False, refuses=(), forges=False, fixed=False, prefix=None, **told):
        super().__init__(ps, own, form, **told)
        self.draft, self.keeps, self.late, self.lax = draft, keeps, late, lax
        self.takes = (keeps,) if takes is None else takes
        self.refuses, self.forges, self.fixed, self.prefix = refuses, forges, fixed, prefix
        self.names = {}

    def _pair(self, seed):
        """What it expands a seed to."""
        return _draft(self.ps)(seed) if self.draft else keys(self.ps, seed)

    def _out(self, what, value):
        return b"\4" + value if self.prefix == what else value

    def _in(self, what, value, length):
        return value[1:] if self.prefix == what and len(value) == length + 1 else value

    def ML_DSA_KeyGen(self, seed):
        seed = self.seed(seed)
        if len(seed) != 32:
            raise ValueError("a seed is 32 bytes")
        pk, sk = self._pair(seed)
        if self.made <= self.late:
            return {"pk": pk, "sk": seed}
        if self.keeps == "name":
            name = hashlib.sha3_256(pk).digest()
            self.names[name], sk = sk, name
        else:
            sk = _FORMS[self.keeps][0](seed, sk)
        return {"pk": self._out("pk", pk), "sk": sk}

    def key(self, sk):
        def expand(seed):
            return self._pair(seed)[1]
        if sk in self.names:
            return self.names[sk]
        for form in self.takes:
            if form != "name" and len(sk) == _FORMS[form][1](_LENGTH[self.ps]) and (
                    sk not in self.refuses):
                return expand(bytes(32)) if form == "expanded" and self.forges else (
                    _FORMS[form][2](sk, expand))
        if self.lax and len(sk) != 32:
            return expand(sk[:32].ljust(32, b"\0"))
        raise ValueError(f"not a signing key: {len(sk)} bytes")

    def ML_DSA_Sign(self, sk, message, rnd):
        made = super().ML_DSA_Sign(sk, message, b"\1" * 32 if self.fixed else rnd)
        return {"signature": self._out("signature", made["signature"])}

    def ML_DSA_Verify(self, pk, message, signature, sigma):
        pk_n, _, sig_n = DSA_SIZES[self.ps]
        return super().ML_DSA_Verify(self._in("pk", pk, pk_n), message,
                                     self._in("signature", signature, sig_n), sigma)


_audit = functools.partial(audit, library=_Library)
_BOTH = ("seed", "expanded")
# what an audit without the edge cases has of every ML-DSA library
_VERIFIES = {"sigVerPure": (15, 15), "sigVerPreHash": (15, 15), "sigVerInternal": (15, 15)}


def _published(ps, own, form):
    """The stages of a correct library that keeps seeds, with their counts."""
    made = dict({"keyGen": (25, 25)} if "k" not in own else {}, roundTrip=(26, 26))
    if form == "M":                 # only a message with an empty context
        return dict(made, sigGenVerify=(2, 2), sigGenSeed=(_SEEDS[ps][1],) * 2)
    return dict(made, **_VERIFIES, preHashVerify=(12, 12), sigGenVerify=(90, 90),
                sigGenSeed=(_SEEDS[ps][0],) * 2)


@pytest.mark.parametrize("ps, own, form", [("ML-DSA-44", *mode) for mode in MODES] + [
    ("ML-DSA-65", "", "M'"), ("ML-DSA-87", "ks", "M")])
def test_a_correct_library_that_keeps_seeds_is_verified(ps, own, form):
    """The false alarm. Go's crypto/mldsa and pyca/cryptography are the last
    mode, through the APIs that they publish. What stands in for NIST's 90
    signatures is in the report."""
    r = _audit(ps, own=own, form=form)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert {s: n for s, n in r["detail"].items() if form == "M'" or s not in _VERIFIES} == (
        _published(ps, own, form))
    assert not any(s.startswith("edge:") for s in r["outcomes"])        # not asked for
    for stage in ("sigGenPure", "sigGenPreHash", "sigGenInternal"):
        count, why = r["not_applicable"][stage]
        assert count == 30 and "refused all of NIST's" in why
        assert "(sigGenSeed)" in why and "(roundTrip)" in why
    assert r["deterministic"] == {"keyGen": "k" not in own, "sign": "s" not in own,
                                  "message": form.replace("M", "M, empty context")
                                  if form == "M" else form, "seed_form_sk": True}
    assert any("signing keys in seed form" in note for note in r["harness_notes"])


@modes
@pytest.mark.parametrize("keeps", _BOTH)
def test_one_that_takes_expanded_keys_too_is_asked_nists(keeps, own, form):
    """Whatever its own keys are. A Sign that also takes seeds does not make
    its keys seeds: KeyGen still has to give back FIPS 204's expanded one."""
    r = _audit(keeps=keeps, takes=_BOTH, own=own, form=form)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["deterministic"]["seed_form_sk"] is ("sigGenSeed" in r["detail"]) is (keeps == "seed")
    assert any("in seed form" in note for note in r["harness_notes"]) is (keeps == "seed")
    assert not any(s.startswith("edge:") for s in r["detail"])          # not asked for
    assert r["detail"].get("roundTrip") == ((26, 26) if own or keeps == "seed" else None)
    if "s" not in own:
        assert r["detail"]["sigGenPure"][0] == (30 if form == "M'" else 2)


# Each fault, and the stage that finds it where KeyGen draws its own seed.
_WRONG = {
    # a seed, and not the one its public key was made from
    "the wrong seed, from its third key on": (dict(keeps="another seed", late=2), "roundTrip"),
    "the seed reversed, from its third key on": (
        dict(keeps="reversed", takes=("seed",), late=2), "roundTrip"),
    "the seed reversed, and Sign reverses it back": (dict(keeps="reversed"), "sigGenSeed"),
    "the seed expanded as FIPS 204's draft did": (dict(draft=True), "sigGenSeed"),
    "the same, and takes expanded keys": (dict(draft=True, takes=_BOTH), "sigGenSeed"),
    # 32 bytes that are no seed
    "a name": (dict(keeps="name"), "roundTrip"),
    "a name, and takes expanded keys": (dict(keeps="name", takes=("name", "expanded")),
                                        "roundTrip"),
    # neither a seed nor an expanded key
    "33 bytes": (dict(keeps="33 bytes"), "roundTrip"),
    "33 bytes, and takes expanded keys": (
        dict(keeps="33 bytes", takes=("33 bytes", "expanded")), "roundTrip"),
    "33 bytes, from its third key on": (
        dict(keeps="33 bytes", takes=("33 bytes", "seed"), late=2), "roundTrip"),
    "64 bytes": (dict(keeps="64 bytes"), "roundTrip"),
    "seed and expanded key": (
        dict(keeps="seed and expanded", takes=("seed and expanded", *_BOTH)), "roundTrip"),
    "an expanded key in another order": (dict(keeps="another order"), "roundTrip"),
}


@modes
@pytest.mark.parametrize("fault", _WRONG)
def test_a_wrong_seed_or_a_malformed_key_is_found(fault, own, form):
    """Its Sign takes the key all the same, and its Verify the signature.
    Where KeyGen takes the seed it is sent, NIST's answers show the fault."""
    told, drawn = _WRONG[fault]
    r = _audit(own=own, form=form, **told)
    assert r["status"] == "FINDINGS PRESENT"
    assert (drawn if "k" in own else "keyGen") in _failing(r), r["detail"]


@modes
def test_its_keys_have_one_form(own, form):
    """The report says that it keeps seeds: after two of them, it does not."""
    r = _audit(own=own, form=form, keeps="expanded", takes=_BOTH, late=2)
    assert r["status"] == "FINDINGS PRESENT" and r["deterministic"]["seed_form_sk"] is True
    assert ("roundTrip" if "k" in own else "keyGen") in _failing(r), r["detail"]


@modes
@pytest.mark.parametrize("told", [
    dict(keeps="another seed"), dict(keeps="31 bytes"), dict(keeps="no bytes"), dict(takes=())],
    ids=["the wrong seed", "31 bytes", "no bytes", "a Sign that refuses every key"])
def test_a_library_that_cannot_sign_with_its_own_key_is_not_verified(told, own, form):
    """Nothing it signs or refuses would mean anything."""
    r = _audit(own=own, form=form, **told)
    assert r["status"] == "CANNOT VERIFY" and r["detail"] == {}, r["reason"]


@modes
@pytest.mark.parametrize("fault", LONG)
def test_a_fault_on_long_messages_is_found(fault, own, form):
    """In Sign, in Verify, or in both alike. The published signatures for
    seeds do not show it, if it starts at a KiB."""
    r = _audit(own=own, form=form, **LONG[fault])
    assert r["status"] == "FINDINGS PRESENT" and "roundTrip" in _failing(r)
    assert ("sigGenVerify" in _failing(r)) is ("verify" in LONG[fault])
    assert "sigGenSeed" not in _failing(r) or "KiB" not in fault


@modes
def test_a_fault_on_long_messages_that_only_a_seed_shows_is_found(own, form):
    """Its Sign takes expanded keys too, and is right with those: with NIST's
    it is given messages of up to 8,192 bytes."""
    class Cuts(_Library):
        def ML_DSA_Sign(self, sk, message, rnd):
            return super().ML_DSA_Sign(sk, message[:1024] if len(sk) == 32 else message, rnd)
    r = audit(library=Cuts, own=own, form=form, takes=_BOTH)
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"roundTrip"}


@pytest.mark.parametrize("own", ("", "s", "k", "ks"))
@pytest.mark.parametrize("name", HASHES)
@pytest.mark.parametrize("who", ("Sign", "Sign and Verify"))
def test_a_hash_function_with_another_ones_identifier_is_found(who, name, own):
    """NIST's pre-hash signing cases are not for it, and Wycheproof has none."""
    wrong = misnames(name)
    r = _audit(own=own, **{f.lower(): wrong for f in who.split(" and ")})
    assert r["status"] == "FINDINGS PRESENT"
    assert ("preHashVerify" if who == "Sign" else "sigGenVerify") in _failing(r)


@modes
@pytest.mark.parametrize("what", ("pk", "signature"))
def test_a_public_key_or_a_signature_in_another_encoding_is_found(what, own, form):
    """A byte in front, as an elliptic-curve point has, which its own Verify
    takes as well as none: FIPS 204's have one length each. Wherever it drew
    its own randomness for it, such a library was VERIFIED."""
    drawn = ("k" if what == "pk" else "s") in own
    r = _audit(own=own, form=form, prefix=what)
    assert r["status"] == "FINDINGS PRESENT"
    assert ("roundTrip" if drawn else {"pk": "keyGen", "signature": "sigGenSeed"}[what]
            ) in _failing(r), r["detail"]


@pytest.mark.parametrize("own", ("", "k"))
def test_its_signatures_have_to_be_the_published_ones(own):
    """Valid signatures, made without the rnd it is sent: always with the same
    other one. Nothing else it is asked shows that."""
    r = _audit(own=own, fixed=True)
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"sigGenSeed"}
    assert {f["detail"] for f in r["failures"]} == {"signature differs"}


@pytest.mark.parametrize("told", [dict(keeps="another seed"), dict(prefix="pk")],
                         ids=["another seed", "another public key"])
def test_its_keys_have_to_be_those_of_the_published_seeds(told):
    """KeyGen is wrong only after the 52 key pairs of every other check, and
    its Sign is right: it is asked for those of the published seeds as well."""
    r = _audit(late=52, **told)
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"sigGenSeed"}
    assert r["detail"]["sigGenSeed"][0] == 0
    assert all(f["detail"].startswith("KeyGen gives another public key") for f in r["failures"])


@modes
def test_its_sign_has_to_refuse_a_seed_of_the_wrong_length(own, form):
    """Three cases of Wycheproof's. They were sent through KeyGen, which
    refuses first or, if it draws its own, is not asked: one that takes
    expanded keys too was VERIFIED."""
    for lax in (True, False):
        r = _audit(edge=True, own=own, form=form, takes=_BOTH, lax=lax)
        assert r["status"] == ("FINDINGS PRESENT" if lax else "VERIFIED"), r["failures"][:3]
        assert r["detail"]["edge:edgeLength"] == (7 if lax else 10, 10)
        assert _failing(r) == ({"edge:edgeLength"} if lax else set())


@modes
def test_a_sign_that_takes_expanded_keys_has_to_sign_with_them(own, form):
    """It signs with another key than the one it is given. Where it draws its
    own rnd, NIST's signatures say nothing of it. Of NIST's keys it is handed
    one: for the pre-hash functions, which a harness that signs M has no way
    to ask for, and now in the last round trip as well."""
    r = _audit(own=own, form=form, takes=_BOTH, forges=True)
    assert r["status"] == "FINDINGS PRESENT" and r["detail"]["roundTrip"] == (25, 26)
    if "s" in own:
        assert _failing(r) == {"roundTrip"} | ({"preHashVerify"} if form == "M'" else set())
        assert [f["case"] for f in r["failures"] if f["stage"] == "roundTrip"] == [
            "NIST's key pair, a 13824-byte message"]
    else:
        assert "sigGenPure" in _failing(r)


@pytest.mark.parametrize("takes", ("all but the first", "the last alone"))
def test_it_is_excused_from_nists_keys_only_if_it_refuses_every_one(takes):
    """A Sign that takes some of them is at fault for each that it refuses."""
    import os
    from pq_verify.core import _load_vector_json, _pkg_dir
    name = "ML-DSA-sigGen-FIPS204/prompt.json"
    groups = _load_vector_json(os.path.join(_pkg_dir(), "vectors", name), name)["testGroups"]
    nists = [bytes.fromhex(t["sk"]) for g in groups if g["parameterSet"] == "ML-DSA-44"
             for t in g["tests"]]
    refused = nists[:1] if takes == "all but the first" else nists[:-1]
    r = _audit(takes=_BOTH, refuses=refused)
    assert r["status"] == "FINDINGS PRESENT" and "sigGenSeed" not in _failing(r)
    counts = [r["detail"][stage] for stage in ("sigGenPure", "sigGenPreHash", "sigGenInternal")]
    assert sum(asked for _, asked in counts) == 90
    assert sum(right for right, _ in counts) == (89 if takes == "all but the first" else 1)


def test_one_whose_32_bytes_are_no_seed_is_held_to_nists_keys():
    """It gives out names for its keys, and its Sign takes nothing else.
    Nothing shows that it keeps seeds, so its refusals of NIST's keys count."""
    r = _audit(keeps="name")
    assert r["deterministic"]["seed_form_sk"] is False and "sigGenSeed" not in r["detail"]
    assert {"keyGen", "sigGenPure", "sigGenPreHash", "sigGenInternal"} <= _failing(r)


def test_a_round_trip_that_fails_names_its_key_and_its_message():
    r = _audit(own="ks", keeps="33 bytes")
    cases = [f["case"] for f in r["failures"] if f["stage"] == "roundTrip"]
    assert len(cases) == 26 and cases[:3] == [
        f"key pair {i}, a {n}-byte message" for i, n in ((1, 0), (2, 1), (3, 8))]
    assert cases[-2:] == [f"{key}, a 13824-byte message" for key in (
        "key pair 25", "NIST's key pair")]


@pytest.mark.parametrize("keeps, why", [
    ("seed", "pk differs from NIST, or sk is not the seed"),
    ("expanded", "pk or sk differs from NIST")])
def test_a_wrong_key_pair_says_what_it_was_held_to(keeps, why):
    r = _audit(keeps=keeps, takes=_BOTH, draft=True)
    assert {f["detail"] for f in r["failures"] if f["stage"] == "keyGen"} == {why}


@modes
@pytest.mark.parametrize("left", ("none", "those with an external mu"))
def test_without_published_signatures_for_seeds_it_is_not_verified(monkeypatch, left, own, form):
    """Every other check passes, and says nothing of its Sign's answers. A
    library that draws its own seeds is not even known to keep them if none
    is published. The protocol carries no mu, and cases that cannot be sent do
    not make the stage one that a library has nothing for."""
    from pq_verify import edge
    every = edge.dsa_cases
    monkeypatch.setattr(edge, "dsa_cases", lambda ps: [
        case for case in every(ps) if case[3] != "sign" or (left != "none" and case[4][2] is None)])
    r = _audit(edge=True, own=own, form=form)
    assert "sigGenSeed" not in r["detail"]
    if "k" in own and left == "none":
        assert r["status"] == "FINDINGS PRESENT" and "roundTrip" in _failing(r)
    else:
        assert r["status"] == "CANNOT VERIFY" and not _failing(r)
        assert [s for s, o in r["outcomes"].items() if o == "not_run"] == ["sigGenSeed"]


@modes
def test_every_edge_case_is_asked_or_said_not_to_apply(own, form):
    """Wycheproof's 258 for ML-DSA-44. Without a context and an external mu,
    what is left of its signing cases is the stage sigGenSeed."""
    from pq_verify.edge import dsa_cases
    r = _audit(edge=True, own=own, form=form)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    asked = sum(t for s, (_, t) in r["detail"].items() if s.startswith(("edge:", "sigGenSeed")))
    assert asked + r["not_applicable"]["edge"][0] == len(dsa_cases("ML-DSA-44"))
    assert r["detail"]["edge:edgeLength"] == (10, 10)
    assert r["detail"]["sigGenSeed"] == (_SEEDS["ML-DSA-44"][form == "M"],) * 2
    assert r["outcomes"]["edge:sigGen"] == "not_applicable"


@modes
def test_a_name_that_sign_takes_besides_seeds_is_known_only_by_keygens_answer(own, form):
    """What is not found, as LIMITS.md says: where KeyGen draws its own seed,
    32 bytes by which Sign looks the key up pass for it."""
    r = _audit(own=own, form=form, keeps="name", takes=("name", "seed"))
    if "k" in own:
        assert r["status"] == "VERIFIED"
    else:
        assert r["status"] == "FINDINGS PRESENT" and "keyGen" in _failing(r)


def test_what_the_published_seeds_check_is_as_the_documents_say():
    """How many signatures there are for seeds, how many need no context, and
    how long their messages are."""
    import pathlib
    import re
    from pq_verify.edge import dsa_cases, dsa_seeds
    for ps, (every, plain) in _SEEDS.items():
        cases = [a for _, _, _, kind, a, sig in dsa_cases(ps) if kind == "sign" and sig and a[2]
                 is not None]
        assert len(cases) == every and len([a for a in cases if not a[4]]) == plain
        assert {a[0] for a in cases} <= set(dsa_seeds(ps)) and len(dsa_seeds(ps)) > 20
        assert {len(seed) for seed in dsa_seeds(ps)} == {32}        # and no other key
        assert max(len(a[2]) // 2 for a in cases) == 64
    counts = [n for both in _SEEDS.values() for n in both]
    root = pathlib.Path(__file__).parent.parent
    for name in ("LIMITS.md", "AUDITS.md", "EVIDENCE.md"):
        text = re.sub(r"\s+", " ", (root / name).read_text())
        assert f"{min(counts)} to {max(counts)} signatures" in text, name
