"""A Crucible-protocol harness over kyber-py and dilithium-py, for tests.

    python crucible_ref_harness.py [FAULT [own]]

With "own", KeyGen, Encaps and Sign draw their own randomness and ignore what
they are sent, as a harness must over a library with no seeded API. FAULT
plants one defect so pq-verify's harness audit can be shown to catch it (or
to refuse to score it):
  none           no defect, for "own" alone
  no-ek-check    Encaps accepts an encapsulation key with a coefficient >= q
  seedless       KeyGen ignores its seed (as some real harnesses do)
  own-m          ML_KEM_Encaps ignores the randomness it is sent
  external       ML_DSA_Sign and ML_DSA_Verify both treat "message" as M with
                 an empty context (FIPS 204 external), as Crucible's CIRCL and
                 liboqs harnesses do, instead of the protocol's M'
  external-sign  only ML_DSA_Sign does: sign and verify disagree
  sigma-only     ML_DSA_Verify reads the signature from "sigma" only, as
                 Crucible's battery sends it and its CIRCL harness reads it
  seed-dk        keeps decapsulation keys as the seed d || z, as Go's
                 crypto/mlkem does (correct; FIPS 203 §7.1 allows it)
  seed-sk        keeps signing keys as the 32-byte seed that KeyGen expands, as
                 Go's crypto/mldsa does (correct), and refuses expanded ones
  rare-encaps    a wrong shared key on about 1 ciphertext in 8192 (c[0] == 0
                 and c[1] < 8): a bug only random coverage reaches
  crash-after=N  exits after N requests
  hang-after=N   stops answering after N requests
  lie-unsupported  answers "unsupported" for Decaps, which it advertises
  repeated-hint  ML_DSA_Verify decodes hints as dilithium-py 1.4.0 did,
                 taking a repeated index (FIPS 204 Algorithm 21 requires
                 strictly increasing ones)
  prehash-oid    ML_DSA_Verify reads a HashML-DSA M' naming SHA3-512 as if it
                 named SHA2-512 (both 64-byte digests); signing is right
  zero-K         Encaps returns an all-zero shared secret
  lax-ek         Encaps checks every coefficient of an encapsulation key but
                 the last
  first-kib      ML_DSA_Sign signs the first 1,024 bytes of a longer message
  wrong-dk       every fourth key pair KeyGen returns has another's secret key
  two-keys       KeyGen returns the same two key pairs, in turn
  used-seed      KeyGen refuses a seed it has been sent before
  bad-ek         ML_KEM_KeyGen returns an encapsulation key that Encaps has to
                 refuse: its last coefficient is not below q
"""
import json
import os
import sys
import time

from kyber_py.ml_kem import ML_KEM_512, ML_KEM_768, ML_KEM_1024
from dilithium_py.ml_dsa import ML_DSA_44, ML_DSA_65, ML_DSA_87

FAULT = sys.argv[1] if len(sys.argv) > 1 else ""
OWN = sys.argv[2:] == ["own"]
SEEDS = []                                          # those KeyGen has been sent
KEM = {512: ML_KEM_512, 768: ML_KEM_768, 1024: ML_KEM_1024}
DSA = {44: ML_DSA_44, 65: ML_DSA_65, 87: ML_DSA_87}
HASH_OID = bytes.fromhex("06096086480165030402")    # DER prefix of NIST's hash OIDs
KEM_BY_EK = {384 * k + 32: v for k, v in ((2, ML_KEM_512), (3, ML_KEM_768),
                                          (4, ML_KEM_1024))}
KEM_BY_DK = {768 * k + 96: v for k, v in ((2, ML_KEM_512), (3, ML_KEM_768),
                                          (4, ML_KEM_1024))}
DSA_BY_PK = {1312: ML_DSA_44, 1952: ML_DSA_65, 2592: ML_DSA_87}
DSA_BY_SK = {2560: ML_DSA_44, 4032: ML_DSA_65, 4896: ML_DSA_87}
HINTS = {1312: (4, 80), 1952: (6, 55), 2592: (8, 75)}       # pk length: (k, omega)


def lenient_hints(pk, sig):
    """dilithium-py 1.4.0's HintBitUnpack (FIPS 204 Algorithm 21) took a
    repeated index, `<=` where `<` is required, and set the same hint bit
    twice. Re-encode such a hint list without the repeats: the hint 1.4.0
    decoded. Any other malformed list is left as it is, to be refused."""
    k, w = HINTS[len(pk)]
    y, start, runs = sig[-(w + k):], 0, []
    for i in range(k):
        end = y[w + i]
        if end < start or end > w:
            return sig
        run = list(y[start:end])
        if any(a > b for a, b in zip(run, run[1:])):
            return sig
        runs.append(sorted(set(run)))
        start = end
    if any(y[start:w]):
        return sig
    packed, n = bytearray(w + k), 0
    for i, run in enumerate(runs):
        packed[n:n + len(run)] = bytes(run)
        n += len(run)
        packed[w + i] = n
    return sig[:-(w + k)] + bytes(packed)


def out(obj):
    sys.stdout.write(json.dumps(obj) + "\n")
    sys.stdout.flush()


def handle(req):
    fn, i, p = req["function"], {k: bytes.fromhex(v) for k, v in req["inputs"].items()}, \
        req.get("params", {})
    sent = {k: v for k, v in i.items() if k in ("randomness", "seed", "rnd")}
    if fn.endswith("KeyGen"):
        if FAULT == "used-seed" and sent in SEEDS:
            raise ValueError("this seed has been used")
        SEEDS.append(sent)
    if OWN:
        i.update({k: os.urandom(len(v)) for k, v in sent.items()})
    if FAULT == "two-keys" and fn.endswith("KeyGen"):
        i.update({k: bytes([len(SEEDS) % 2]) * len(v) for k, v in sent.items()})
    other = FAULT == "wrong-dk" and len(SEEDS) % 4 == 0
    if fn == "ML_KEM_KeyGen":
        r = os.urandom(64) if FAULT == "seedless" else i["randomness"]
        ek, dk = KEM[p["param_set"]]._keygen_internal(r[:32], r[32:])
        if other:
            dk = KEM[p["param_set"]]._keygen_internal(bytes(32), bytes(32))[1]
        if FAULT == "bad-ek":
            ek = ek[:-33] + b"\xff" + ek[-32:]
        return {"ek": ek, "dk": r if FAULT == "seed-dk" else dk}
    if fn == "ML_KEM_Encaps":
        kem = KEM_BY_EK.get(len(i["ek"]))
        if kem is None:
            raise ValueError("bad ek length")
        if FAULT == "own-m":
            i["randomness"] = os.urandom(32)
        if FAULT == "no-ek-check":
            # A lax decoder: reduce every 12-bit coefficient mod q and go on,
            # as a library without FIPS 203's modulus check does.
            ek, t = i["ek"], int.from_bytes(i["ek"][:-32], "little")
            n = (len(ek) - 32) * 8 // 12
            red = sum(((t >> (12 * j)) & 0xFFF) % 3329 << (12 * j) for j in range(n))
            reduced = red.to_bytes(len(ek) - 32, "little") + ek[-32:]
            K, r = kem._G(i["randomness"] + kem._H(ek))
            c = kem._k_pke_encrypt(reduced, i["randomness"], r)
        else:
            ek, n = i["ek"], len(i["ek"]) - 32
            if FAULT == "lax-ek" and ek[n - 2] >> 4 | ek[n - 1] << 4 >= 3329:
                ek = ek[:n - 2] + bytes([ek[n - 2] & 15, 0]) + ek[n:]
            K, c = kem._encaps_internal(ek, i["randomness"])
        if FAULT == "rare-encaps" and c[0] == 0 and c[1] < 8:
            K = bytes([K[0] ^ 1]) + K[1:]
        return {"c": c, "K": bytes(32) if FAULT == "zero-K" else K}
    if fn == "ML_KEM_Decaps":
        if FAULT == "lie-unsupported":
            return None
        dk = i["dk"]
        if FAULT == "seed-dk":
            if len(dk) != 64:
                raise ValueError("dk must be the 64-byte seed")
            kem = {1088: ML_KEM_768, 768: ML_KEM_512, 1568: ML_KEM_1024}[len(i["c"])]
            dk = kem._keygen_internal(dk[:32], dk[32:])[1]
        kem = KEM_BY_DK.get(len(dk))
        if kem is None:
            raise ValueError("bad dk length")
        return {"K": kem._decaps_internal(dk, i["c"])}
    if fn == "ML_DSA_KeyGen":
        seed = os.urandom(32) if FAULT == "seedless" else i["seed"]
        pk, sk = DSA[p["param_set"]]._keygen_internal(seed)
        if other:
            sk = DSA[p["param_set"]]._keygen_internal(bytes(32))[1]
        return {"pk": pk, "sk": seed if FAULT == "seed-sk" else sk}
    if fn == "ML_DSA_Sign":
        dsa = DSA_BY_SK.get(len(i["sk"]))
        if FAULT == "seed-sk":                      # its length names no parameter set
            dsa = DSA[p["param_set"]] if len(i["sk"]) == 32 else None
            i["sk"] = dsa._keygen_internal(i["sk"])[1] if dsa else b""
        if dsa is None:
            raise ValueError("bad sk length")
        m = (b"\x00\x00" + i["message"]) if FAULT in ("external", "external-sign") \
            else i["message"]
        m = m[:1024] if FAULT == "first-kib" else m
        return {"signature": dsa._sign_internal(i["sk"], m, i["rnd"])}
    if fn == "ML_DSA_Verify":
        dsa = DSA_BY_PK.get(len(i["pk"]))
        if dsa is None:
            raise ValueError("bad pk length")
        sig = i["sigma"] if FAULT == "sigma-only" else i["signature"]
        if FAULT == "repeated-hint":
            sig = lenient_hints(i["pk"], sig)
        m = (b"\x00\x00" + i["message"]) if FAULT == "external" else i["message"]
        if FAULT == "prehash-oid" and m[:1] == b"\x01" and len(m) > 1:
            at = 2 + m[1]                        # 1 || |ctx| || ctx || OID || PH
            if m[at:at + 11] == HASH_OID + b"\x0a":
                m = m[:at] + HASH_OID + b"\x03" + m[at + 11:]
        ok = dsa._verify_internal(i["pk"], m, sig)
        return {"valid": b"\x01" if ok else b"\x00"}
    return None


def main():
    out({"implementation": f"pq-verify reference harness{' (' + FAULT + ')' if FAULT else ''}",
         "functions": ["ML_KEM_KeyGen", "ML_KEM_Encaps", "ML_KEM_Decaps",
                       "ML_DSA_KeyGen", "ML_DSA_Sign", "ML_DSA_Verify"]})
    n = 0
    for line in sys.stdin:
        if not line.strip():
            break
        n += 1
        if FAULT.startswith("crash-after=") and n > int(FAULT.split("=")[1]):
            os._exit(3)
        if FAULT.startswith("hang-after=") and n > int(FAULT.split("=")[1]):
            time.sleep(3600)
        try:
            res = handle(json.loads(line))
        except Exception as exc:              # a refusal, as the protocol says
            out({"error": f"{type(exc).__name__}: {exc}"})
            continue
        if res is None:
            out({"unsupported": True})
        else:
            out({"outputs": {k: v.hex() for k, v in res.items()}})


if __name__ == "__main__":
    main()
