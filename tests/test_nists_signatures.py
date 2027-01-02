"""NIST's signatures, for the verifier (stage sigGenVerify).

NIST's ML-DSA verification vectors hold few valid signatures: three for each
interface. None of the pure ones has an empty context, and the pre-hash ones
name three of the twelve hash functions. NIST's signing vectors hold the rest,
and a library's Sign is asked for those. But a Sign that draws its own rnd
cannot be, and a library that takes no context is asked for two of them, and
has no valid signature on more than 16 bytes to verify. What Sign and Verify
then get wrong alike, they agree on, so the round trips do not show it either.
Through 2.24.0 --audit-harness and --audit-dsa said VERIFIED of

  - a Verify that looks at the first KiB of a message, or refuses longer ones,
    where it takes no context;
  - a Sign and a Verify that encode nine of the twelve hash functions wrongly,
    where Sign draws its own rnd.

Now Verify has to accept NIST's signatures too, wherever the library could not
be given all of NIST's vectors. Those leave the public key out, and pq-verify
computes it from the signing key. And a round trip's signature has to be
refused for another message.
"""
import functools
import hashlib

import pytest

from pq_verify.dsa_audit import DSA_SIZES
from tests.test_pqverify import _audit_shim, _dsa_shim, _failing
from tests.test_own_randomness import _shipped

# What a library draws for itself, and what its harness's "message" is.
MODES = [(own, form) for own in ("", "s", "k", "ks") for form in ("M'", "M")]
modes = pytest.mark.parametrize("own, form", MODES, ids=[
    f"{own}, {form}" for own in ("draws nothing", "draws rnd", "draws its seeds", "draws both")
    for form in ("M'", "M")])


def mldsa(ps):
    return getattr(pytest.importorskip("dilithium_py.ml_dsa"), ps.replace("-", "_"))


@functools.lru_cache(maxsize=None)
def keys(ps, seed):
    return mldsa(ps)._keygen_internal(seed)


@functools.lru_cache(maxsize=None)
def signed(ps, sk, m, rnd):
    return mldsa(ps)._sign_internal(sk, m, rnd)


@functools.lru_cache(maxsize=None)
def verified(ps, pk, m, sig):
    return mldsa(ps)._verify_internal(pk, m, sig)


class Library:
    """An ML-DSA library behind the harness protocol: it takes and returns
    what the protocol names, and a ValueError is its refusal. It is correct,
    but for what it is told:

      own      what it draws for itself, whatever it is sent: "k", KeyGen's
               seed, "s", Sign's rnd
      form     what "message" is: "M'", or "M", signed with an empty context
      sign     what Sign makes of the message it is sent, before it signs it
      verify   the same for Verify, which refuses a message of which that
               makes None
    """

    def __init__(self, ps, own="", form="M'", sign=lambda m: m, verify=lambda m: m):
        self.ps, self.own, self.pre = ps, own, b"\0\0" if form == "M" else b""
        self.sign, self.verify = sign, verify
        self.made, self.signed = 0, {}

    def seed(self, seed):
        """The seed that KeyGen expands, where it is sent this one."""
        self.made += 1          # another each time, and the same ones in each test
        return hashlib.sha3_256(b"seed %d" % self.made).digest() if "k" in self.own else seed

    def ML_DSA_KeyGen(self, seed):
        return dict(zip(("pk", "sk"), keys(self.ps, self.seed(seed))))

    def key(self, sk):
        """The expanded key that Sign signs with, where it is given this one."""
        if len(sk) != DSA_SIZES[self.ps][1]:
            raise ValueError("not a signing key")
        return sk

    def ML_DSA_Sign(self, sk, message, rnd):
        if len(rnd) != 32:
            raise ValueError("rnd is 32 bytes")
        sk, m = self.key(sk), self.pre + self.sign(message)
        if "s" in self.own:
            n = self.signed[sk, m] = self.signed.get((sk, m), 0) + 1
            rnd = hashlib.sha3_256(b"rnd %d" % n).digest()
        return {"signature": signed(self.ps, sk, m, rnd)}

    def ML_DSA_Verify(self, pk, message, signature, sigma):
        m = self.verify(message)
        return {"valid": bytes([m is not None and verified(self.ps, pk, self.pre + m,
                                                           signature)])}


def audit(ps="ML-DSA-44", edge=False, accumulated=0, library=Library, **told):
    """--audit-harness's result for that library, in this process."""
    mldsa(ps)
    from pq_verify import harness_audit

    class Here(harness_audit.Harness):
        def __init__(self, argv, timeout=None):
            self.implementation, self.calls = "a library in this process", 0
            self.library = library(ps, **told)
            self.functions = [f for f in dir(self.library) if f.startswith("ML_DSA_")]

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


@pytest.mark.parametrize("ps, own, form", [("ML-DSA-44", *mode) for mode in MODES] + [
    ("ML-DSA-65", "s", "M'"), ("ML-DSA-65", "", "M"), ("ML-DSA-87", "ks", "M'"),
    ("ML-DSA-87", "s", "M")])
def test_a_correct_library_is_verified_and_given_what_its_signer_is_not(ps, own, form):
    """All 90 of NIST's signatures where Sign draws its own rnd. The two with
    no context where the harness can carry none, Crucible's CIRCL harness for
    one. Otherwise NIST's vectors reach both functions, and nothing changes."""
    r = audit(ps, own=own, form=form)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    asked = 2 if form == "M" else 90 if "s" in own else None
    assert r["detail"].get("sigGenVerify") == (asked and (asked, asked))
    assert ("sigGenVerify" in r["outcomes"]) is bool(asked)
    assert "sigGenVerify" not in r["not_applicable"]


def first(n):
    return lambda m: m[:n]


def up_to(n):
    return lambda m: m if len(m) <= n else None


LONG = {
    "Verify looks at the first KiB": dict(verify=first(1024)),
    "Verify refuses a message over a KiB": dict(verify=up_to(1024)),
    "Verify refuses a message over 64 bytes": dict(verify=up_to(64)),
    "Sign and Verify look at the first KiB": dict(sign=first(1024), verify=first(1024)),
    "Sign looks at the first KiB": dict(sign=first(1024)),
}


@modes
@pytest.mark.parametrize("fault", LONG)
def test_a_fault_on_long_messages_is_found(fault, own, form):
    """Where the harness signs M, the first three were VERIFIED if the library
    draws nothing, and the fourth wherever Sign draws its own rnd."""
    r = audit(own=own, form=form, **LONG[fault])
    assert r["status"] == "FINDINGS PRESENT"
    if "verify" in LONG[fault] and r["deterministic"]["message"] == "M, empty context":
        assert r["detail"]["sigGenVerify"] == (0, 2)


HASHES = ("SHA2-256", "SHA2-384", "SHA2-512", "SHA2-224", "SHA2-512/224", "SHA2-512/256",
           "SHA3-224", "SHA3-256", "SHA3-384", "SHA3-512", "SHAKE-128", "SHAKE-256")


def misnames(name):
    """What a library makes of M' whose table has another hash function's
    identifier for this one."""
    oid = bytes.fromhex("06096086480165030402") + bytes([HASHES.index(name) + 1])

    def encoded(m):
        at = 2 + m[1] if m[:1] == b"\1" and len(m) > 1 else len(m)
        return m[:at] + oid[:-1] + b"\x63" + m[at + 11:] if m[at:at + 11] == oid else m
    return encoded


@pytest.mark.parametrize("own", ("", "s", "k", "ks"))
@pytest.mark.parametrize("name", HASHES)
def test_a_hash_function_that_signer_and_verifier_misname_is_found(name, own):
    """NIST's sigVer vectors have a valid signature for three of the twelve.
    The other nine were VERIFIED where Sign draws its own rnd."""
    wrong = misnames(name)
    r = audit(own=own, sign=wrong, verify=wrong)
    assert r["status"] == "FINDINGS PRESENT"
    shown = {"sigGenVerify"} if "s" in own else {"sigGenPreHash"}
    assert _failing(r) == shown | ({"sigVerPreHash"} if name in (
        "SHA2-512", "SHA3-224", "SHAKE-256") else set())
    passed, total = r["detail"][shown.pop()]
    assert 2 <= total - passed <= 3


@pytest.mark.parametrize("own, form", [(own, form) for own, form in MODES if own])
def test_a_round_trips_signature_has_to_be_refused_for_another_message(own, form):
    """What signer and verifier both leave out. NIST's messages are of 8,192
    bytes at most, the round trips' of 13,824."""
    r = audit(own=own, form=form, sign=first(9000), verify=first(9000))
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"roundTrip"}
    assert r["detail"]["roundTrip"] == (21, 26)
    assert {f["detail"] for f in r["failures"]} == {"accepted its signature for another message"}


@pytest.mark.parametrize("own", ("s", "k", "ks"))
def test_every_byte_of_a_round_trips_message_counts(own):
    """Signer and verifier both leave out the last one. The first message has
    none."""
    r = audit(own=own, sign=lambda m: m[:-1], verify=lambda m: m[:-1])
    assert r["detail"]["roundTrip"] == (1, 26)


def test_an_external_mu_is_signed_and_verified_whole(tmp_path):
    """The same for the other interface: 32 bytes of a mu of 64."""
    from tests.test_own_randomness import _round_trips
    half = lambda m: m[:34] if m[:2] == b"mu" else m
    result, failures, _ = _round_trips(tmp_path, half, half, source="mldsa_native_shim.c")
    assert result == (25, 50)
    assert {f["detail"] for f in failures} == {"accepted its signature for another message"}
    assert all("an external mu" in f["case"] for f in failures)


_PQCLEAN = "PQCLEAN_MLDSA65_CLEAN_crypto_sign_"


def _in_process(tmp_path, shipped, signs_contexts=False, **faults):
    """--audit-dsa of PQClean's API without the *_ctx forms, which are its only
    functions that take a context, and the JSON report: the library as it
    ships, or linked with pq-verify's randomness harness. `signs_contexts`:
    without the verifier's only."""
    from pq_verify.report import to_json_dsa
    D = mldsa("ML-DSA-65")

    def makes(f, of):
        real = getattr(D, f"_{f}_internal")
        return lambda key, m, other: of(m) is not None and real(key, of(m), other)
    told = {f: makes(f, of) for f, of in faults.items()}
    plain = [f"-D{_PQCLEAN}{f}_internal=pqvtest_hidden_{f}" for f in ("signature", "verify")]
    plain.append(f"-D{_PQCLEAN}verify_ctx=pqvtest_hidden" if signs_contexts else
                 "-DPQVTEST_NO_CTX")
    so, keep = (_shipped(tmp_path, flags=plain, **told) if shipped else
                _dsa_shim(tmp_path, source="mldsa_pqclean_shim.c", flags=plain, **told))
    r = _audit_shim(so, edge=False)
    return r, to_json_dsa(r, param_set="ML-DSA-65")


@pytest.mark.parametrize("shipped", (False, True), ids=["NIST's rnd", "its own rnd"])
def test_a_plain_verify_in_process_is_given_them_too(tmp_path, shipped):
    """PQClean's verify(), which takes no context. NIST's sigVer vectors have
    one case for it, and that is to be refused."""
    r, doc = _in_process(tmp_path, shipped)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"]["sigGenVerify"] == (2, 2) and r["detail"]["sigVerPure"] == (1, 1)
    assert r["detail"][("roundTrip" if shipped else "sigGenPure")] == (
        (25, 25) if shipped else (2, 2))
    assert r["via"]["sigGenVerify"] == r["via"]["sigVerPure"] == _PQCLEAN + "verify"
    assert doc["stages"]["sigGenVerify"] == {"passed": 2, "total": 2, "via": _PQCLEAN + "verify"}


@pytest.mark.parametrize("shipped, fault, where", [
    (False, "Verify looks at the first KiB", {"sigGenVerify"}),
    (False, "Verify refuses a message over 64 bytes", {"sigGenVerify"}),
    (True, "Sign and Verify look at the first KiB", {"sigGenVerify", "roundTrip"})])
def test_a_fault_on_long_messages_is_found_in_process(tmp_path, shipped, fault, where):
    """Each was VERIFIED."""
    r, doc = _in_process(tmp_path, shipped, **LONG[fault])
    assert r["status"] == "FINDINGS PRESENT" and r["detail"]["sigGenVerify"] == (0, 2)
    assert _failing(r) == where and set(doc["finding_keys"]) == {f"stage:{s}" for s in where}
    assert ("ML-DSA: stage sigGenVerify: 0/2 signatures of NIST's verify; first: NIST tcId 45: "
            "rejected a signature NIST marks valid") in doc["findings"]


@pytest.mark.parametrize("told", ({}, LONG["Verify refuses a message over 64 bytes"]),
                         ids=["correct", "refuses a message over 64 bytes"])
def test_a_verify_that_takes_less_than_sign_is_given_them(tmp_path, told):
    """NIST's 30 signing cases reach Sign, which takes a context, and one of
    the 15 verification cases reaches Verify, which does not."""
    r, doc = _in_process(tmp_path, False, signs_contexts=True, **told)
    assert r["detail"]["sigGenPure"] == (30, 30) and r["detail"]["sigVerPure"] == (1, 1)
    assert r["status"] == ("FINDINGS PRESENT" if told else "VERIFIED")
    assert r["detail"]["sigGenVerify"] == (0 if told else 2, 2)


def test_a_library_that_only_verifies_is_given_them(tmp_path):
    """Nothing else has NIST's valid signatures for it but the sigVer vectors'
    three."""
    so, keep = _shipped(tmp_path, hide=[_PQCLEAN + f for f in (
        "keypair", "signature", "signature_ctx")])
    r = _audit_shim(so, edge=False)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"] == {"sigVerPure": (15, 15), "sigGenVerify": (30, 30)}
    assert r["via"]["sigGenVerify"] == _PQCLEAN + "verify_ctx"


def test_each_of_its_verifiers_is_given_its_own(tmp_path):
    """mldsa-native's verify() and verify_extmu(), 30 each, and the report
    names both. This one's signature_extmu() and verify_extmu() take the mu
    for a message: they agree with each other, and not with FIPS 204."""
    from pq_verify.report import to_json_dsa
    so, keep = _shipped(tmp_path, source="mldsa_native_shim.c")
    doc = to_json_dsa(_audit_shim(so, edge=False), param_set="ML-DSA-65")
    both = " / ".join("PQVTEST_MLDSA_NATIVE_MLDSA65_" + f for f in ("verify", "verify_extmu"))
    assert doc["stages"]["sigGenVerify"] == {"passed": 30, "total": 60, "via": both}
    assert doc["stages"]["roundTrip"]["passed"] == doc["stages"]["roundTrip"]["total"] == 50
    assert [f.split("; first: ")[0] for f in doc["findings"]] == [
        "ML-DSA: stage sigVerMu: 12/15 verdicts match NIST",
        "ML-DSA: stage sigGenVerify: 30/60 signatures of NIST's verify"]


def test_without_a_signature_to_give_it_the_verifier_is_not_verified(monkeypatch):
    """Vectors without the two that need no context: the stage was not run.
    Every other check passes."""
    from pq_verify import core
    real = core._load_vector_json

    def load(path, name):
        doc = real(path, name)
        if name != "ML-DSA-sigGen-FIPS204/prompt.json":
            return doc
        return dict(doc, testGroups=[dict(g, tests=[
            t for t in g["tests"] if t.get("context", "-")]) for g in doc["testGroups"]])
    monkeypatch.setattr(core, "_load_vector_json", load)
    r = audit(own="s", form="M")
    assert r["status"] == "CANNOT VERIFY" and _failing(r) == {"not_run:sigGenVerify"}


def _nists_key_pairs():
    import os
    from pq_verify.core import _load_vector_json, _pkg_dir
    name = "ML-DSA-keyGen-FIPS204/expectedResults.json"
    doc = _load_vector_json(os.path.join(_pkg_dir(), "vectors", name), name)
    sets = {2560: "ML-DSA-44", 4032: "ML-DSA-65", 4896: "ML-DSA-87"}
    for g in doc["testGroups"]:
        for t in g["tests"]:
            sk = bytes.fromhex(t["sk"])
            yield sets[len(sk)], bytes.fromhex(t["pk"]), sk


def test_the_public_key_of_a_signing_key():
    """What NIST's signing vectors leave out, computed for the 75 key pairs
    that NIST publishes whole. An expanded signing key holds the hash of its
    public key: one that does not fit, or is cut short, is not taken."""
    from pq_verify.ct_dsa import public_key
    pairs = list(_nists_key_pairs())
    assert len(pairs) == 75 and all(public_key(ps, sk) == pk for ps, pk, sk in pairs)
    ps, _, sk = pairs[0]
    for at in (0, 64, 128):                     # rho, the hash, s1
        with pytest.raises(ValueError, match="does not hold the hash of its public key"):
            public_key(ps, sk[:at] + bytes([sk[at] ^ 1]) + sk[at + 1:])
    for other in (sk[:-1], sk + b"\0", sk[:32]):
        with pytest.raises(ValueError, match="not an expanded ML-DSA-44 signing key"):
            public_key(ps, other)
