"""
pq-verify command-line interface.

    pq-verify                      run the 160-check self-suite
    pq-verify --quick              fast subset of the self-suite
    pq-verify --acvp               full NIST ACVP (all 12 ML-KEM groups)
    pq-verify --acvp-all           ML-KEM + ML-DSA + SLH-DSA + LMS (1566 vectors)
    pq-verify --lms-xmss           LMS/HSS + XMSS/XMSS^MT, every SP 800-208 family
    pq-verify --fndsa              FN-DSA (Falcon) verification, FIPS 206 draft track
    pq-verify --mceliece           Classic McEliece reference vs the KATs (not FIPS)
    pq-verify --hqc                HQC code layer vs the submitters' code (not final)
    pq-verify --slhdsa-siggen      SLH-DSA sigGen, 624 signatures (~30 min)
    pq-verify --params SET         parameter security (e.g. ML-KEM-1024)
    pq-verify --kem K              native full-KEM at module rank K (2/3/4)
    pq-verify --leakage            per-layer algebraic protection allocation
    pq-verify --audit-so PATH SYM  audit an NTT in a compiled .so
    pq-verify --audit-dsa PATH SET audit an ML-DSA library (keygen/sign/verify)
    pq-verify --audit-hbs PATH     audit an LMS/XMSS library (pqv_hbs adapter)
    pq-verify --audit-slhdsa PATH SET audit an SLH-DSA library (FIPS 205)
    pq-verify --audit-fndsa PATH SET  audit an FN-DSA library (FIPS 206 draft track)
    pq-verify --audit-mceliece PATH SET  audit a Classic McEliece library (not FIPS)
    pq-verify --audit-hqc PATH SET       audit an HQC decoder (code layer)
    pq-verify --audit-source DIR   prove ML-KEM or ML-DSA C arithmetic UB-free (CBMC)
    pq-verify --audit-harness CMD SET  audit through a Crucible-protocol harness
    pq-verify --check-no-harness PATH   fail if PATH is an audit/test build
    pq-verify --emit-prompt SET    write the ACVP questions for SET
                                   (--fresh-key K: fresh, unpublished ones)
    pq-verify --verify-response F  check a response against the pinned answers
    pq-verify --emit-hybrid-prompt G   write what to supply for hybrid group G
    pq-verify --verify-hybrid F    check a hybrid transcript against RFC 10024
    pq-verify --version

Exit status: 0 verified, 1 a task found problems or could not verify,
2 bad input. Pass --no-fail to report without gating.
"""
import argparse
import sys

from . import __version__
from .display import guarded_output, shown
from .core import (
    main as run_selftest,
    pqverify_acvp,
    pqverify_mldsa_acvp,
    pqverify_acvp_all,
    pqverify_slhdsa_acvp,
    pqverify_params,
    pqverify_kem,
    pqverify_leakage,
    pqverify_load_so,
    pqverify_scan,
    pqverify_audit_kem,
)


def _audit_so_task(path, sym):
    """--audit-so, as one call so it can run in the isolated child: build the
    engines, load the symbol, scan it. An input error comes back as
    ('input', message) rather than an exception."""
    from .core import compile_all, bind_all, integrity_report
    # Compile the engines first. Without them pqverify_scan silently omits
    # the Freivalds check and reports 2/2 instead of 3/3 -- a skip that looks
    # like a pass, which is the failure mode this tool exists to prevent in
    # other people's code.
    eng = compile_all()
    bind_all(eng)
    try:
        ntt = pqverify_load_so(path, sym)
    except (OSError, ValueError) as exc:
        return ("input", str(exc))
    results = pqverify_scan(ntt, ns={"engines": eng})
    full, gaps = integrity_report(verbose=False)
    return ("ok", results, full, gaps)


# Symbols only pq-verify's audit harnesses define. A shipped binary carrying
# either is a test build: pqv_rng_* replaces randombytes() with a queue of
# caller-chosen bytes (every key and nonce predictable), and a pqv_hbs adapter
# signs at whatever leaf index it is handed, with no one-time-use state.
_RNG_HARNESS = ("deterministic randombytes() harness (pq_verify/harness/"
                "pqv_randombytes.c): every key and nonce comes from the caller")
_HBS_ADAPTER = ("pqv_hbs audit adapter: signs at a caller-chosen leaf index, "
                "bypassing one-time-signature state")
_HARNESS_MARKERS = {b"pqv_rng_set": _RNG_HARNESS, b"pqv_rng_overrun": _RNG_HARNESS,
                    b"pqv_hbs_abi": _HBS_ADAPTER, b"pqv_hbs_sign": _HBS_ADAPTER}


def check_no_harness(path):
    """(clean, [what was found]). Scans the file's bytes, so it works on a
    static archive or a stripped object as well as a shared library."""
    with open(path, "rb") as fh:
        blob = fh.read()
    found = sorted({why for sym, why in _HARNESS_MARKERS.items()
                    if sym + b"\0" in blob})
    return not found, found


def _isolated(args, module, func, *a, **kw):
    """Run an audit through pq_verify.isolate; (result, loaded, failure)."""
    from .isolate import run, IsolatedFailure
    timeout = args.audit_timeout
    if timeout is None:
        timeout = 6 * 3600 if getattr(args, "audit_hbs_full", False) else 3600
    try:
        res, loaded = run(module, func, a, kw, timeout=timeout or None)
        return res, loaded, None
    except IsolatedFailure as exc:
        return None, None, str(exc)


def _unloaded(exc):
    """Why an audit stopped on an OSError. The dynamic linker's refusal is a
    plain OSError with no errno: ctypes raises it with dlerror()'s text
    alone. Any other -- a full disk, a file that is gone, NIST's server
    unreachable under --live (URLError) -- is the operating system's, and
    blaming the linker for it sends the reader the wrong way. raised_as is
    the class the audit process raised (pq_verify.isolate)."""
    if (getattr(exc, "raised_as", type(exc).__name__) == "OSError"
            and getattr(exc, "errno", None) is None):
        return f"the dynamic linker could not load it ({exc})"
    return ("the audit stopped on an operating-system error, not a finding about "
            f"the library ({exc})")


# What each route that reads NIST's ACVP vectors reads from a --vector-dir,
# as (suite directory, file); a file may also be there gzipped. A directory
# without one of them is an input error, said before anything runs.
_MLDSA_FILES = tuple((f"ML-DSA-{m}-FIPS204", f) for m in ("keyGen", "sigGen", "sigVer")
                     for f in ("prompt.json", "expectedResults.json"))
_SLHDSA_FILES = {m: tuple((f"SLH-DSA-{m}-FIPS205", f)
                          for f in ("prompt.json", "expectedResults.json"))
                 for m in ("keyGen", "sigGen", "sigVer")}
_LMS_FILES = tuple((d, f) for d in ("LMS-keyGen-1.0", "LMS-sigGen-1.0", "LMS-sigGen-SP800-208",
                                    "LMS-sigVer-1.0", "LMS-sigVer-SP800-208")
                   for f in ("prompt.json", "expectedResults.json"))
_KEM_SUITE_FILES = (("ML-KEM-keyGen-FIPS203", "prompt.json"),
                    ("ML-KEM-keyGen-FIPS203", "expectedResults.json"),
                    ("ML-KEM-encapDecap-FIPS203", "internalProjection.json"))
_KEM_AUDIT_FILES = (("ML-KEM-keyGen-FIPS203", "internalProjection.json"),
                    ("ML-KEM-encapDecap-FIPS203", "internalProjection.json"))


def _vector_dir_problem(args):
    """Why --vector-dir cannot serve the routes this run asked for, or None."""
    import os
    vd = args.vector_dir
    if not os.path.isdir(vd):
        return f"--vector-dir {vd}: no such directory"
    siggen = getattr(args, "slhdsa_siggen", False)
    slh_suite = (_SLHDSA_FILES["keyGen"] + _SLHDSA_FILES["sigVer"]
                 + (_SLHDSA_FILES["sigGen"] if siggen else ()))
    needs = []
    if args.acvp or args.acvp_all:
        needs.append(("--acvp", _KEM_SUITE_FILES))
    if args.mldsa_acvp or args.acvp_all:
        needs.append(("--mldsa-acvp", _MLDSA_FILES))
    if args.slhdsa_acvp or siggen or args.acvp_all:
        needs.append(("--slhdsa-acvp", slh_suite))
    if args.lms_acvp or args.acvp_all:
        needs.append(("--lms-acvp", _LMS_FILES))
    if args.audit_kem:
        needs.append(("--audit-kem", _KEM_AUDIT_FILES))
    if args.audit_dsa:
        needs.append(("--audit-dsa", _MLDSA_FILES))
    if args.audit_slhdsa:
        needs.append(("--audit-slhdsa", sum(_SLHDSA_FILES.values(), ())))
    _ps = args.emit_prompt
    if _ps and _ps.lower() not in ("list", "?") and not args.fresh_key:
        # the suites of the set's scheme, as pq_verify.response reads them
        from .response import _SUITES
        needs.append(("--emit-prompt", tuple(
            (suite, f) for suite, alg, _m, _r in _SUITES
            if _ps.startswith((alg + "-", alg + "_"))
            for f in ("prompt.json", "expectedResults.json"))))
    for route, files in needs:
        for suite, name in files:
            path = os.path.join(vd, suite, name)
            if not (os.path.isfile(path) or os.path.isfile(path + ".gz")):
                return f"--vector-dir {vd} has no {suite}/{name} (or .gz), which {route} reads"
    return None


def _bind_loaded(artifact, loaded):
    """Add what the audit actually mapped to the artifact binding. Returns a
    reason string if the audited file is not the file that was hashed.

    The file is hashed again by the path the audit was given, whatever its
    name and whether or not the platform lists it among the mapped objects:
    that list used to be the only check, and a library it missed (one named
    without ".so", or in a directory with a space in its name) could change
    between the hash and the load and still be bound to the old hash."""
    from .isolate import environment, in_process, _sha256
    artifact["isolation"] = ("in-process (PQV_IN_PROCESS=1)" if in_process()
                             else "child process")
    env = environment()
    if env:
        artifact["loader_environment"] = env
    if loaded is not None:
        artifact["loaded_objects"] = loaded
    after = _sha256(artifact["path"])
    if after is None:
        return ("the library file was removed or became unreadable while it was "
                "being audited")
    if after != artifact["sha256"]:
        return ("the library file changed while it was being audited (sha256 "
                f"{after} after, {artifact['sha256']} before)")
    return None


def build_parser():
    p = argparse.ArgumentParser(
        prog="pq-verify",
        description="Independent verification for post-quantum cryptography implementations.",
    )
    p.add_argument("--version", action="version",
                   version=f"pq-verify {__version__}")
    p.add_argument("--quick", action="store_true",
                   help="run a fast subset of the self-suite")
    p.add_argument("--acvp", action="store_true",
                   help="full NIST ACVP end-to-end ML-KEM (all groups)")
    p.add_argument("--mldsa-acvp", action="store_true",
                   help="full NIST ACVP end-to-end ML-DSA (FIPS 204, 615 vectors)")
    p.add_argument("--acvp-all", action="store_true",
                   help="every ACVP suite: ML-KEM + ML-DSA + SLH-DSA keyGen and "
                        "sigVer + LMS (1566 pinned NIST vectors, about a minute)")
    p.add_argument("--lms-acvp", action="store_true",
                   help="NIST ACVP LMS (SP 800-208) alone: keyGen, sigGen, sigVer "
                        "(87 vectors)")
    p.add_argument("--lms-xmss", action="store_true",
                   help="LMS/HSS and XMSS/XMSS^MT against every pinned non-NIST "
                        "source (every SP 800-208 family, RFC 8554's test cases, "
                        "XMSS^MT); key generation and signing within a hash budget")
    p.add_argument("--lms-xmss-full", action="store_true",
                   help="--lms-xmss with every tree of height 10 or less built and "
                        "signed byte-exactly (about ten minutes)")
    p.add_argument("--fndsa", action="store_true",
                   help="FN-DSA (Falcon) verification, DRAFT TRACK ahead of FIPS 206: "
                        "PQClean's Falcon-512/1024 vectors (pinned to its published "
                        "sha256), the encodings a verifier must reject, and the NTT "
                        "mod 12289 on the native Z_q engine. Not part of any FIPS "
                        "203/204/205 result")
    p.add_argument("--mceliece", action="store_true",
                   help="Classic McEliece (round 4; NOT a FIPS standard): pq-verify's "
                        "reference regenerates each pinned KAT's public key from its "
                        "private key, and the rebuilt KAT must hash to the value "
                        "PQClean publishes; all ten parameter sets")
    p.add_argument("--hqc", action="store_true",
                   help="HQC's error-correcting code (HQC's standard is not final; "
                        "never part of a FIPS verdict): pq-verify's Reed-Solomon / "
                        "Reed-Muller reference against the submitters' published "
                        "generator polynomials and their own decoders' answers on "
                        "built vectors, both code profiles, every parameter set")
    p.add_argument("--slhdsa-acvp", action="store_true",
                   help="NIST ACVP SLH-DSA (FIPS 205) alone: keyGen and sigVer, "
                        "all 12 parameter sets (624 vectors)")
    p.add_argument("--slhdsa-siggen", action="store_true",
                   help="add SLH-DSA sigGen: 624 byte-exact signatures, "
                        "deterministic and randomised, about 30 min. Extends "
                        "--acvp-all, or runs the SLH-DSA suite on its own")
    p.add_argument("--edge-cases", nargs="?", const="all", metavar="SET",
                   help="pinned Wycheproof/CCTV edge-case vectors against pq-verify's "
                        "own references (kyber-py, dilithium-py); SET limits it to "
                        "one parameter set, e.g. ML-DSA-65")
    p.add_argument("--proofs", action="store_true",
                   help="check the shipped Coq proofs (pq_verify/coq): reductions "
                        "and the NTT, proved for every input; needs coqc, ~2 min")
    p.add_argument("--live", action="store_true",
                   help="with an ACVP suite, --emit-prompt or --verify-response "
                        "(without --fresh-key, whose questions are derived, not read), "
                        "--audit-kem, --audit-dsa or --audit-slhdsa: fetch NIST's CURRENT "
                        "vectors instead of the pinned bundle (needs network; results may "
                        "change between runs). An audit stage they do not reach fails")
    p.add_argument("--vector-dir", metavar="DIR",
                   help="with the same tasks: read ACVP vectors from DIR, in NIST's "
                        "layout (SUITE/prompt.json, expectedResults.json, "
                        "internalProjection.json), instead of the pinned bundle. An audit "
                        "stage DIR does not reach fails; a response to a prompt missing a "
                        "group of the pinned bundle is INCOMPLETE; an ACVP suite lists "
                        "what DIR lacks")
    p.add_argument("--params", metavar="SET",
                   help="parameter security check (e.g. ML-KEM-512/768/1024)")
    p.add_argument("--kem", metavar="K", type=int, choices=(2, 3, 4),
                   help="native full-KEM verification at module rank K")
    p.add_argument("--leakage", action="store_true",
                   help="per-layer algebraic protection allocation: which NTT "
                        "layers are worth masking, computed from the "
                        "transform's structure. Nothing is measured")
    p.add_argument("--audit-so", nargs=2, metavar=("PATH", "SYM"),
                   help="audit an NTT symbol SYM inside compiled library PATH")
    p.add_argument("--audit-kem", nargs=2, metavar=("PATH", "PARAM_SET"),
                   help="audit a full ML-KEM implementation (keygen/encaps/decaps) "
                        "in PATH against NIST vectors, e.g. "
                        "--audit-kem lib.so ML-KEM-768. Includes NIST's invalid "
                        "keys, which the library must refuse")
    p.add_argument("--audit-dsa", nargs=2, metavar=("PATH", "PARAM_SET"),
                   help="audit a full ML-DSA implementation (keygen/sign/verify) in "
                        "PATH against every NIST ACVP vector and Wycheproof's edge "
                        "cases, e.g. --audit-dsa lib.so ML-DSA-65. Each interface "
                        "(internal, pure, pre-hash, external mu) goes through the "
                        "library's own entry point for it")
    p.add_argument("--audit-hbs", metavar="PATH",
                   help="audit an LMS/HSS or XMSS/XMSS^MT library built with a pqv_hbs "
                        "adapter (pq_verify/harness/hbs): every pinned verification "
                        "vector, byte-exact key generation and signing, signatures "
                        "malformed in one field, and -- where the adapter has the "
                        "optional state functions -- the library's own key state: "
                        "no leaf issued twice, state durable before a signature "
                        "leaves, refusal once the key is exhausted")
    p.add_argument("--audit-slhdsa", nargs=2, metavar=("PATH", "PARAM_SET"),
                   help="audit an SLH-DSA (FIPS 205) library in PATH through its own "
                        "entry points (slhdsa-c's API, or liboqs's OQS_SIG_slh_dsa_*), "
                        "e.g. --audit-slhdsa libslhdsa.so "
                        "SLH-DSA-SHA2-128f: every pinned NIST ACVP keyGen, sigGen and "
                        "sigVer vector byte-exact over the internal, pure and pre-hash "
                        "interfaces, key generation through its own random-bit "
                        "callback, and the inputs FIPS 205 says to refuse")
    p.add_argument("--audit-fndsa", nargs=2, metavar=("PATH", "PARAM_SET"),
                   help="DRAFT TRACK, ahead of FIPS 206: audit an FN-DSA (Falcon) "
                        "library in PATH through its own entry points, e.g. "
                        "--audit-fndsa lib.so FN-DSA-512. Pinned signatures verify, "
                        "malformed ones are refused, its keys are canonical and "
                        "match their secret keys, its signatures verify under "
                        "pq-verify's verifier and never reuse a nonce. Where it exports "
                        "Falcon's emulated floating point (fpr_*, as clean builds do), "
                        "each function is checked against exact rounding and "
                        "ApproxExp is checked bit for bit")
    p.add_argument("--audit-mceliece", nargs=2, metavar=("PATH", "PARAM_SET"),
                   help="NOT A FIPS STANDARD: audit a Classic McEliece library in PATH "
                        "through its own entry points, e.g. --audit-mceliece lib.so "
                        "mceliece348864. Its keys regenerated from their own seed, its "
                        "ciphertexts decoded, ciphertexts built against its key "
                        "(weight t, t-1, t+1, random, another key's) decapsulated to "
                        "the exact expected key, padding refused")
    p.add_argument("--audit-hqc", nargs=2, metavar=("PATH", "PARAM_SET"),
                   help="audit an HQC decoder in PATH through its own encoder and "
                        "decoder functions (reed_solomon_*, reed_muller_*, code_*), "
                        "e.g. --audit-hqc libhqc.so HQC-1: every codeword, blocks "
                        "between two codewords up to the radius, ties, Hankel-built "
                        "error patterns, whole received words -- each answer exact. "
                        "The code layer only, not the KEM")
    p.add_argument("--audit-source", metavar="DIR",
                   help="from an ML-KEM or ML-DSA library's C source: prove with "
                        "CBMC that its NTT, NTT-domain multiplication and reductions "
                        "have no undefined behaviour or overflow on any input FIPS 203 "
                        "or 204 allows, each output within its bound, and test what "
                        "can be enumerated on every input: the reductions, the zeta "
                        "table and, for ML-DSA, the rounding against FIPS 204. DIR is "
                        "the reference code's layout (PQClean's crypto_kem/ml-kem-*/"
                        "clean or crypto_sign/ml-dsa-*/clean); nothing in it is "
                        "annotated. Needs cbmc and a C compiler, and for ML-DSA z3 "
                        "and kissat (SOURCE-AUDIT.md)")
    p.add_argument("--source-include", action="append", default=[], metavar="DIR",
                   help="with --audit-source: another include directory the "
                        "library's headers need")
    p.add_argument("--source-symbol", action="append", default=[], metavar="ROLE=NAME",
                   help="with --audit-source: the library's name for a role it does not "
                        "call PREFIX+ROLE, e.g. --source-symbol ntt=my_kyber_ntt. Each "
                        "scheme's roles are in SOURCE-AUDIT.md")
    p.add_argument("--audit-harness", nargs=2, metavar=("COMMAND", "PARAM_SET"),
                   help="audit an ML-KEM or ML-DSA implementation in any language "
                        "through a harness speaking Crucible's JSON-line protocol "
                        "(github.com/symbolicsoft/crucible): NIST's vectors, its "
                        "invalid keys and the Wycheproof/CCTV edge cases, e.g. "
                        "--audit-harness './harness-circl' ML-KEM-768. COMMAND is "
                        "split like a shell command line")
    p.add_argument("--audit-contained", nargs=2, metavar=("PATH", "PARAM_SET"),
                   help="audit an ML-KEM shared library through pq-verify's contained "
                        "worker: the library runs from a sealed in-memory copy, in a "
                        "process of its own under a seccomp filter, and is scored in "
                        "pq-verify's own process (the --audit-harness path), on NIST's "
                        "vectors, the edge cases and fresh questions drawn for the run. "
                        "A library that corrupts memory cannot change its verdict this "
                        "way; the worker is not a sandbox (SECURITY.md). Linux on "
                        "x86-64, needs a C compiler. Derandomised entry points, as "
                        "--audit-kem")
    p.add_argument("--fresh-seed", metavar="HEX",
                   help="with --audit-contained or --audit-fndsa: derive the fresh "
                        "questions (--audit-contained) or the emulated-arithmetic "
                        "inputs (--audit-fndsa) from this 64-digit seed, the one an "
                        "earlier report recorded, instead of drawing a new one, to "
                        "reproduce a result. The report says the seed was supplied")
    p.add_argument("--constant-time", action="store_true",
                   help="with --audit-kem or --audit-mceliece: run Encaps and Decaps "
                        "under Valgrind memcheck with the secret inputs marked, and fail "
                        "on any branch or memory access that depends on them. With "
                        "--audit-dsa: key generation and signing, judged against the "
                        "library's own declarations of what is public; a library built "
                        "without them and pq-verify's shim is CANNOT VERIFY "
                        "(CONSTANT-TIME.md). With --audit-fndsa: signing, with the "
                        "signer's by-design branches matched by function and source "
                        "line, so the library needs debug information (-g) and its "
                        "source in place. Linux, needs valgrind. Not a measurement "
                        "of timing, power or EM")
    p.add_argument("--accumulated", type=int, metavar="N",
                   help="with --audit-kem / --audit-dsa / --audit-harness: run N of C2SP "
                        "CCTV's accumulated cases (seeded random keygen/encaps/decaps or "
                        "keygen/sign, hashed and compared with CCTV's published digest). "
                        "Default 10000; 100 for a quick ML-DSA run; 0 to skip")
    p.add_argument("--mceliece-symbol", action="append", default=[], metavar="ROLE=SYM",
                   help="with --audit-mceliece: bind ROLE (keypair, enc, dec) to SYM; "
                        "repeatable")
    p.add_argument("--hqc-symbol", action="append", default=[], metavar="ROLE=SYM",
                   help="with --audit-hqc: bind ROLE (rs_encode, rs_decode, rm_encode, "
                        "rm_decode, code_encode, code_decode) to SYM; repeatable")
    p.add_argument("--hqc-profile", choices=("v5", "next"),
                   help="with --audit-hqc: the code the library implements -- v5 "
                        "(HQC v5.0.0 and the 2023 round-4 submission; the default) or "
                        "next (the submitters' unreleased next-release branch)")
    p.add_argument("--hqc-seed", metavar="SEED",
                   help="with --audit-hqc: build the vectors from SEED instead of fresh "
                        "randomness, to replay a reported finding")
    p.add_argument("--fndsa-symbol", action="append", default=[], metavar="ROLE=SYM",
                   help="with --audit-fndsa: bind ROLE (keypair, sign, verify, open) "
                        "to SYM; repeatable")
    p.add_argument("--fndsa-signatures", type=int, metavar="N",
                   help="with --audit-fndsa: how many signatures the sampler stage "
                        "asks for under one key (default 1000, at least 100; 0 skips "
                        "the stage, reported as not applicable). Fewer signatures "
                        "resolve less bias")
    p.add_argument("--fndsa-alpha", type=float, metavar="ALPHA",
                   help="with --audit-fndsa: hold the sampler stage's statistical "
                        "checks to a family-wise false-alarm rate ALPHA (for example "
                        "0.001), a third of it to the five checks of the signatures' "
                        "moments, covariance and shape, a third to the log-ratio, a "
                        "third to SAGA's chi-square, instead of 6 standard deviations "
                        "each (the default: a correct library fails about 4 audits in "
                        "10^8). At 0.001 it fails at most 1 in 1,000, about 1 in 1,250 "
                        "in simulation")
    p.add_argument("--slhdsa-symbol", action="append", default=[], metavar="ROLE=SYM",
                   help="with --audit-slhdsa: bind ROLE (keypair_seed, keypair, "
                        "sign_internal, verify_internal, sign, verify, sign_prehash, "
                        "verify_prehash, pk_size, sk_size, sig_size, or param for the "
                        "parameter-set object) to SYM; repeatable")
    p.add_argument("--audit-hbs-full", action="store_true",
                   help="with --audit-hbs: every key generation and signing case up to "
                        "height 16, not a sample")
    p.add_argument("--check-no-harness", metavar="PATH",
                   help="release gate: exit 1 if PATH contains pq-verify's "
                        "deterministic randombytes() harness or a pqv_hbs adapter "
                        "-- test scaffolding that must never ship")
    p.add_argument("--audit-timeout", metavar="SECONDS", type=int,
                   help="with --audit-*: give up on the library after SECONDS "
                        "(default 3600; 6 h with --audit-hbs-full; 0 = never); with "
                        "--audit-harness or --audit-contained, on any one answer "
                        "(default 60). Each "
                        "audit of a library runs in a child process, so a hang or "
                        "a crash is reported instead of taking pq-verify down with "
                        "it. The child is not a sandbox (SECURITY.md)")
    p.add_argument("--symbol-prefix", metavar="PREFIX",
                   help="with --audit-kem, --audit-dsa, --audit-slhdsa, --audit-fndsa, "
                        "--audit-mceliece or --audit-hqc: consider only "
                        "symbols starting with PREFIX, for a library that exports "
                        "more than one implementation (liboqs: OQS_KEM_ml_kem_768_ "
                        "for its public API, PQCP_MLKEM_NATIVE_MLKEM768_X86_64_ for "
                        "one backend). An ambiguity within it is still refused")
    p.add_argument("--dsa-abi", choices=("pqcrystals", "mldsa-native", "mldsa-native-v1", "oqs"),
                   help="with --audit-dsa: the calling convention, when "
                        "auto-detection from the symbol names is wrong")
    p.add_argument("--dsa-symbol", action="append", default=[], metavar="ROLE=SYM",
                   help="with --audit-dsa: bind ROLE (keypair, keypair_seed, "
                        "sign_internal, verify_internal, sign_ctx, verify_ctx, sign, "
                        "verify, sign_mu, verify_mu, sign_prehash, verify_prehash) "
                        "to SYM; repeatable")
    for _role, _ex in (("keypair", "keypair_derand"), ("encaps", "enc_derand"),
                       ("decaps", "dec")):
        p.add_argument(f"--kem-{_role}", metavar="SYM",
                       help=f"with --audit-kem: the {_role} symbol, when "
                            f"auto-detection of *_{_ex} finds none or several")
    p.add_argument("--emit-prompt", metavar="PARAM_SET",
                   help="write the ACVP question set for PARAM_SET (e.g. "
                        "ML-DSA-65) to a file, for implementations that cannot "
                        "be dlopen'd \u2014 HSMs, sealed vendor binaries. No "
                        "answers are included. Pass 'list' for the available "
                        "parameter sets")
    p.add_argument("--fresh-key", metavar="FILE",
                   help="with --emit-prompt: pose FRESH questions, derived from a "
                        "new random seed written to FILE (kept by the auditor, "
                        "never sent). Their answers are published nowhere, so a "
                        "correct response had to be computed. With "
                        "--verify-response: the key to recompute the answers from")
    p.add_argument("--fresh-count", metavar="N", type=int,
                   help="with --emit-prompt --fresh-key: tests per group "
                        "(default 8 ML-KEM, 4 ML-DSA, 1 SLH-DSA, 2 LMS; "
                        "LMS sigGen and sigVer get four times that). With "
                        "--audit-contained: fresh tests in each of the five ML-KEM "
                        "groups (default 8)")
    p.add_argument("--prompt-out", metavar="FILE",
                   help="where --emit-prompt writes (default "
                        "pq-verify-prompt-<PARAM_SET>.json; .gz is honoured)")
    p.add_argument("--verify-response", metavar="FILE",
                   help="check a response file against the pinned expected "
                        "answers, byte-exact and per test case. The result is "
                        "NOT bound to any artifact and says so")
    p.add_argument("--emit-hybrid-prompt", metavar="GROUP",
                   help="write the fields needed to check a hybrid key "
                        "agreement for GROUP (e.g. X25519MLKEM768) against "
                        "RFC 10024. Pass 'list' for the known groups")
    p.add_argument("--verify-hybrid", metavar="FILE",
                   help="check a hybrid transcript against RFC 10024: "
                        "component order, lengths, the FIPS 203 \u00a77.2 "
                        "encapsulation key check, ECDHE point validity, and "
                        "the recomputed ECDHE shared secret")
    p.add_argument("--json", metavar="FILE",
                   help="write results to FILE in pq-verify's native schema")
    p.add_argument("--sarif", metavar="FILE",
                   help="write SARIF 2.1.0 to FILE, for GitHub Code Scanning "
                        "or DefectDojo (AWS Security Hub needs it converted to ASFF)")
    p.add_argument("--require-full-coverage", action="store_true",
                   help="exit non-zero if any engine or dependency was missing "
                        "(prevents a degraded run from reporting green in CI)")
    p.add_argument("--fail-on-finding", action="store_true",
                   help="exit 1 if any task did not verify. This is the default "
                        "since 2.10.0; the flag is kept so existing pipelines "
                        "keep working")
    p.add_argument("--no-fail", action="store_true",
                   help="report only: exit 0 even when a task found problems or "
                        "could not verify (input errors still exit 2)")
    return p


def main(argv=None):
    """The command line. Its output passes through display.guarded_output:
    text a vendor wrote (a response, a transcript, a harness's replies) is
    escaped before it reaches a terminal or a CI log, wherever it is printed."""
    with guarded_output():
        return _main(argv)


_VECTOR_ROUTES = ("--acvp, --mldsa-acvp, --slhdsa-acvp, --slhdsa-siggen, --lms-acvp, "
                  "--acvp-all, --emit-prompt or --verify-response without --fresh-key, "
                  "--audit-kem, --audit-dsa or --audit-slhdsa")


def _main(argv=None):
    args = build_parser().parse_args(argv)

    # A modifier without the task it modifies used to be ignored, so a typo'd
    # pipeline ran something other than what it asked for and said nothing.
    # Fresh questions (--fresh-key) are derived from a seed, not read.
    _reads_vectors = (args.acvp or args.mldsa_acvp or args.slhdsa_acvp
                      or args.slhdsa_siggen or args.acvp_all or args.lms_acvp
                      or ((args.emit_prompt or args.verify_response)
                          and not args.fresh_key)
                      or args.audit_kem or args.audit_dsa or args.audit_slhdsa)
    for _flag, _set, _needs in (
            ("--vector-dir", args.vector_dir, _reads_vectors),
            ("--live", args.live, _reads_vectors),
            ("--audit-hbs-full", args.audit_hbs_full, args.audit_hbs),
            ("--dsa-abi", args.dsa_abi, args.audit_dsa),
            ("--symbol-prefix", args.symbol_prefix,
             args.audit_kem or args.audit_dsa or args.audit_slhdsa or args.audit_fndsa
             or args.audit_mceliece or args.audit_hqc or args.audit_contained),
            ("--mceliece-symbol", args.mceliece_symbol, args.audit_mceliece),
            ("--hqc-symbol", args.hqc_symbol, args.audit_hqc),
            ("--hqc-profile", args.hqc_profile, args.audit_hqc),
            ("--hqc-seed", args.hqc_seed, args.audit_hqc),
            ("--dsa-symbol", args.dsa_symbol, args.audit_dsa),
            ("--fndsa-symbol", args.fndsa_symbol, args.audit_fndsa),
            ("--fndsa-signatures", args.fndsa_signatures is not None, args.audit_fndsa),
            ("--fndsa-alpha", args.fndsa_alpha is not None, args.audit_fndsa),
            ("--slhdsa-symbol", args.slhdsa_symbol, args.audit_slhdsa),
            ("--constant-time", args.constant_time,
             args.audit_kem or args.audit_dsa or args.audit_mceliece or args.audit_fndsa),
            ("--accumulated", args.accumulated is not None,
             args.audit_kem or args.audit_dsa or args.audit_harness
             or args.audit_contained),
            ("--kem-keypair", args.kem_keypair, args.audit_kem or args.audit_contained),
            ("--kem-encaps", args.kem_encaps, args.audit_kem or args.audit_contained),
            ("--kem-decaps", args.kem_decaps, args.audit_kem or args.audit_contained),
            ("--fresh-key", args.fresh_key,
             args.emit_prompt or args.verify_response),
            ("--fresh-count", args.fresh_count, args.fresh_key or args.audit_contained),
            ("--fresh-seed", args.fresh_seed, args.audit_contained or args.audit_fndsa),
            ("--source-include", args.source_include, args.audit_source),
            ("--source-symbol", args.source_symbol, args.audit_source),
            ("--audit-timeout", args.audit_timeout is not None,
             args.audit_kem or args.audit_dsa or args.audit_hbs or args.audit_so
             or args.audit_slhdsa or args.audit_fndsa or args.audit_mceliece
             or args.audit_hqc
             or args.audit_harness or args.audit_source or args.audit_contained)):
        if _set and not _needs:
            _parent = {"--audit-hbs-full": "--audit-hbs",
                       "--fndsa-symbol": "--audit-fndsa",
                       "--fndsa-signatures": "--audit-fndsa",
                       "--fndsa-alpha": "--audit-fndsa",
                       "--slhdsa-symbol": "--audit-slhdsa",
                       "--symbol-prefix": "--audit-kem, --audit-dsa, --audit-slhdsa, "
                                          "--audit-fndsa, --audit-mceliece, --audit-hqc "
                                          "or --audit-contained",
                       "--mceliece-symbol": "--audit-mceliece",
                       "--hqc-symbol": "--audit-hqc",
                       "--hqc-profile": "--audit-hqc",
                       "--hqc-seed": "--audit-hqc",
                       "--accumulated": "--audit-kem, --audit-dsa, --audit-harness or "
                                        "--audit-contained",
                       "--constant-time": "--audit-kem, --audit-dsa, --audit-fndsa or "
                                          "--audit-mceliece",
                       "--fresh-key": "--emit-prompt or --verify-response",
                       "--fresh-count": "--fresh-key or --audit-contained",
                       "--fresh-seed": "--audit-contained or --audit-fndsa",
                       "--kem-keypair": "--audit-kem or --audit-contained",
                       "--kem-encaps": "--audit-kem or --audit-contained",
                       "--kem-decaps": "--audit-kem or --audit-contained",
                       "--vector-dir": _VECTOR_ROUTES,
                       "--live": _VECTOR_ROUTES,
                       "--source-include": "--audit-source",
                       "--source-symbol": "--audit-source",
                       "--audit-timeout": "an --audit-* task"}.get(
                _flag, "--audit-dsa" if _flag.startswith("--dsa") else "--audit-kem")
            print(f"  {_flag} does nothing without {_parent}")
            return 2
    if args.live and args.vector_dir:
        print("  --live and --vector-dir name two vector sources; give one")
        return 2
    if args.vector_dir:
        _why = _vector_dir_problem(args)
        if _why:
            print(f"  {_why}")
            return 2
    # --accumulated N must be a count CCTV publishes a digest for, for every
    # parameter set this run audits: an unpublished count checks nothing.
    from .accumulated import counts as _acc_counts, DEFAULT as _ACC_DEFAULT

    def _acc_n(ps):
        return _ACC_DEFAULT if args.accumulated is None else args.accumulated
    for _ps_req in [x[1] for x in (args.audit_kem, args.audit_dsa, args.audit_harness,
                                   args.audit_contained) if x]:
        _n = _acc_n(_ps_req)
        if _n and _acc_counts(_ps_req) and _n not in _acc_counts(_ps_req):
            print(f"  --accumulated {_n}: CCTV publishes no {_n}-case digest for "
                  f"{_ps_req}; available: {', '.join(map(str, _acc_counts(_ps_req))) or 'none'}"
                  f" (0 to skip)")
            return 2
    if args.no_fail and args.fail_on_finding:
        print("  --no-fail and --fail-on-finding contradict each other")
        return 2

    # If a specific task is requested, run just that task.
    ran_task = False
    acvp_results = {}
    _vsrc = dict(live=getattr(args, "live", False),
                 vector_dir=getattr(args, "vector_dir", None))
    if args.acvp:
        acvp_results["ML-KEM (FIPS 203)"] = pqverify_acvp(**_vsrc)
        ran_task = True
    if getattr(args, "mldsa_acvp", False):
        acvp_results["ML-DSA (FIPS 204)"] = pqverify_mldsa_acvp(**_vsrc)
        ran_task = True
    _siggen = getattr(args, "slhdsa_siggen", False)
    if getattr(args, "acvp_all", False):
        _all = pqverify_acvp_all(slhdsa_siggen=_siggen, **_vsrc)
        acvp_results["ML-KEM (FIPS 203)"] = _all.get("ml_kem")
        acvp_results["ML-DSA (FIPS 204)"] = _all.get("ml_dsa")
        # Listed even when it could not run: a requested suite that is absent
        # from the report reads as one that was never asked for.
        acvp_results["SLH-DSA (FIPS 205)"] = _all.get("slh_dsa")
        acvp_results["LMS (SP 800-208)"] = _all.get("lms")
        ran_task = True
    elif getattr(args, "slhdsa_acvp", False) or _siggen:
        acvp_results["SLH-DSA (FIPS 205)"] = pqverify_slhdsa_acvp(siggen=_siggen,
                                                                   **_vsrc)
        ran_task = True
    if getattr(args, "lms_acvp", False) and not getattr(args, "acvp_all", False):
        from .hbs_suite import pqverify_lms_acvp
        acvp_results["LMS (SP 800-208)"] = pqverify_lms_acvp(**_vsrc)
        ran_task = True
    if getattr(args, "check_no_harness", None):
        try:
            clean, found = check_no_harness(args.check_no_harness)
        except OSError as exc:
            print(f"  cannot check {args.check_no_harness}: {exc}")
            return 2
        if clean:
            print(f"  OK: {args.check_no_harness} carries no pq-verify audit harness")
        else:
            for f in found:
                print(f"  HARNESS PRESENT in {args.check_no_harness}: {f}")
            print("  FAILING: this is a test build; never ship it")
            return 0 if args.no_fail else 1
        if not any(getattr(args, a, None) for a in (
                "acvp", "mldsa_acvp", "acvp_all", "slhdsa_acvp", "slhdsa_siggen",
                "lms_acvp", "lms_xmss", "lms_xmss_full", "fndsa", "mceliece", "proofs",
                "edge_cases", "audit_mceliece", "hqc", "audit_hqc",
                "params", "kem", "leakage", "emit_prompt", "verify_response",
                "emit_hybrid_prompt", "verify_hybrid", "audit_kem", "audit_dsa", "audit_fndsa",
                "audit_slhdsa",
                "audit_harness", "audit_source", "audit_contained",
                "audit_hbs", "audit_so")):
            return 0
    hbs_result = None
    if getattr(args, "lms_xmss", False) or getattr(args, "lms_xmss_full", False):
        from .hbs_suite import pqverify_hbs
        hbs_result = pqverify_hbs(full=getattr(args, "lms_xmss_full", False))
        ran_task = True
    fndsa_result = None
    if getattr(args, "fndsa", False):
        from .fndsa import pqverify_fndsa
        fndsa_result = pqverify_fndsa()
        ran_task = True
    mce_result = None
    if getattr(args, "mceliece", False):
        from .mceliece import pqverify_mceliece
        mce_result = pqverify_mceliece()
        ran_task = True
    hqc_result = None
    if getattr(args, "hqc", False):
        from .hqc import pqverify_hqc
        hqc_result = pqverify_hqc()
        ran_task = True
    proofs_result = None
    if getattr(args, "proofs", False):
        from .proofs import pqverify_proofs
        print("\n  PROOFS (pq_verify/coq): every theorem must be closed -- no axioms, "
              "no Admitted")
        proofs_result = pqverify_proofs()
        ran_task = True
    source_result = None
    if getattr(args, "audit_source", None):
        from .source_audit import pqverify_audit_source, ROLES
        _symbols = {}
        for _pair in args.source_symbol:
            _role, _sep, _name = _pair.partition("=")
            if not (_sep and _name and _role in ROLES):
                print(f"  --source-symbol {_pair}: want ROLE=NAME with ROLE one of "
                      f"{', '.join(ROLES)}")
                return 2
            _symbols[_role] = _name
        print("\n  SOURCE AUDIT (CBMC and exhaustive): no undefined behaviour or "
              "overflow on any input FIPS 203 or 204 allows")
        _limit = 3600 if args.audit_timeout is None else args.audit_timeout
        source_result = pqverify_audit_source(args.audit_source,
                                              includes=args.source_include,
                                              symbols=_symbols, timeout=_limit or None)
        ran_task = True
    edge_result = None
    if getattr(args, "edge_cases", None):
        from .edge import pqverify_edge, KEM_SETS, DSA_SETS
        _sets = None if args.edge_cases == "all" else [args.edge_cases]
        if _sets and _sets[0] not in KEM_SETS + DSA_SETS:
            print(f"  unknown parameter set {_sets[0]!r}; choose from "
                  f"{', '.join(KEM_SETS + DSA_SETS)}")
            return 2
        edge_result = pqverify_edge(_sets)
        if edge_result is None:
            edge_result = {"status": "CANNOT VERIFY", "verified": False,
                           "passed": 0, "total": 0, "sets": {}}
        ran_task = True
    if args.params:
        pqverify_params(args.params); ran_task = True
    if args.kem:
        pqverify_kem(k=args.kem); ran_task = True
    if args.leakage:
        pqverify_leakage(); ran_task = True
    response_result = None
    if getattr(args, "emit_prompt", None):
        from .response import emit_prompt, available_parameter_sets
        ran_task = True
        if args.emit_prompt.lower() in ("list", "?"):
            sets = available_parameter_sets(**_vsrc)
            print("  parameter sets available from "
                  + ("the vectors read:" if args.vector_dir or args.live
                     else "the pinned bundle:"))
            for s_ in sets:
                print(f"    {s_}")
            return 0
        try:
            emit_prompt(args.emit_prompt, out_path=args.prompt_out,
                        fresh_key=args.fresh_key, fresh_count=args.fresh_count,
                        **_vsrc)
        except ValueError as exc:
            print(f"  {exc}")
            return 2
    if getattr(args, "verify_response", None):
        from .response import verify_response
        response_result = verify_response(args.verify_response,
                                          fresh_key=args.fresh_key, **_vsrc)
        ran_task = True
    hybrid_result = None
    if getattr(args, "emit_hybrid_prompt", None):
        from .hybrid import emit_hybrid_prompt, GROUPS as _HG
        ran_task = True
        if args.emit_hybrid_prompt.lower() in ("list", "?"):
            print("  hybrid groups known to this build (RFC 10024):")
            for name in sorted(_HG, key=lambda k: _HG[k]["codepoint"]):
                g = _HG[name]
                print(f"    0x{g['codepoint']:04X}  {name:20s} "
                      f"{g['kem']} + {g['ecdh']}")
            return 0
        try:
            emit_hybrid_prompt(args.emit_hybrid_prompt,
                               out_path=args.prompt_out)
        except ValueError as exc:
            print(f"  {exc}")
            return 2
    if getattr(args, "verify_hybrid", None):
        from .hybrid import verify_hybrid
        hybrid_result = verify_hybrid(args.verify_hybrid)
        ran_task = True

    from .report import artifact_bound

    scan_results = None
    kem_result = kem_ran = kem_reason = None
    kem_artifact = scan_artifact = None
    if getattr(args, "audit_kem", None):
        from .core import pqverify_audit_kem
        _p, _ps = args.audit_kem
        from .core import _KEM_SIZES
        if _ps not in _KEM_SIZES:
            # A typo is an input error, not a finding: exit 2 like every other
            # bad argument, never 1 (which CI reads as "the library is faulty").
            print(f"  unknown parameter set {_ps!r} for --audit-kem — known: "
                  f"{', '.join(sorted(_KEM_SIZES))}")
            return 2
        kem_ran = _ps
        ran_task = True
        # Bind first: the hash is of the file we were pointed at, and it holds
        # whether or not the audit can run. Binding and verdict are separate
        # facts, so a library that cannot be audited is still bound to.
        try:
            kem_artifact = artifact_bound(_p)
        except OSError as exc:
            print(f"  cannot audit {_p}: {exc}")
            return 2
        print(f"  artifact: {kem_artifact['summary']}")
        try:
            kem_result, _loaded, kem_reason = _isolated(
                args, "pq_verify.core", "pqverify_audit_kem", _p, _ps,
                keypair=args.kem_keypair, encaps=args.kem_encaps,
                decaps=args.kem_decaps, accumulated=_acc_n(_ps),
                constant_time=args.constant_time, prefix=args.symbol_prefix, **_vsrc)
            _bound = _bind_loaded(kem_artifact, _loaded)
            kem_reason = kem_reason or _bound
            if kem_reason:
                kem_result = None
                print(f"  cannot verify: {kem_reason}")
        except OSError as exc:
            # Not loadable by the dynamic linker: cannot verify, not a failure.
            kem_result = None
            kem_reason = _unloaded(exc)
            print(f"  cannot audit: {kem_reason}")
    dsa_result = dsa_ran = dsa_reason = dsa_artifact = None
    if getattr(args, "audit_dsa", None):
        from .dsa_audit import pqverify_audit_dsa, DSA_SIZES, _ROLES
        _p, _ps = args.audit_dsa
        if _ps not in DSA_SIZES:
            print(f"  unknown parameter set {_ps!r} for --audit-dsa — known: "
                  f"{', '.join(sorted(DSA_SIZES))}")
            return 2
        _syms = {}
        for item in args.dsa_symbol:
            role, _, sym = item.partition("=")
            if role not in _ROLES or not sym:
                print(f"  bad --dsa-symbol {item!r}: use ROLE=SYMBOL with ROLE one "
                      f"of {', '.join(_ROLES)}")
                return 2
            _syms[role] = sym
        dsa_ran = _ps
        ran_task = True
        try:
            dsa_artifact = artifact_bound(_p)
        except OSError as exc:
            print(f"  cannot audit {_p}: {exc}")
            return 2
        print(f"  artifact: {dsa_artifact['summary']}")
        try:
            dsa_result, _loaded, dsa_reason = _isolated(
                args, "pq_verify.dsa_audit", "pqverify_audit_dsa", _p, _ps,
                abi=args.dsa_abi, symbols=_syms, accumulated=_acc_n(_ps),
                prefix=args.symbol_prefix, constant_time=args.constant_time, **_vsrc)
            _bound = _bind_loaded(dsa_artifact, _loaded)
            dsa_reason = dsa_reason or _bound
            if dsa_reason:
                dsa_result = None
                print(f"  cannot verify: {dsa_reason}")
        except OSError as exc:
            dsa_reason = _unloaded(exc)
            print(f"  cannot audit: {dsa_reason}")
    fna_result = fna_ran = fna_reason = fna_artifact = None
    if getattr(args, "audit_fndsa", None):
        from .fndsa_audit import SETS as _FN_SETS, _ROLES as _FN_ROLES
        _p, _ps = args.audit_fndsa
        if _ps not in _FN_SETS:
            print(f"  unknown parameter set {_ps!r} for --audit-fndsa — known: "
                  f"{', '.join(sorted(_FN_SETS))}")
            return 2
        _syms = {}
        for item in args.fndsa_symbol:
            role, _, sym = item.partition("=")
            if role not in _FN_ROLES or not sym:
                print(f"  bad --fndsa-symbol {item!r}: use ROLE=SYMBOL with ROLE one "
                      f"of {', '.join(_FN_ROLES)}")
                return 2
            _syms[role] = sym
        if args.fndsa_signatures is not None and not (
                args.fndsa_signatures == 0 or 100 <= args.fndsa_signatures <= 100000):
            print("  --fndsa-signatures must be 0 (skip the sampler stage) or between "
                  "100 and 100000")
            return 2
        if args.fndsa_alpha is not None and not 0 < args.fndsa_alpha < 1:
            print("  --fndsa-alpha must lie strictly between 0 and 1: the family-wise "
                  "false-alarm rate, for example 0.001")
            return 2
        _fpr_seed = None
        if args.fresh_seed:
            try:
                _fpr_seed = bytes.fromhex(args.fresh_seed)
            except ValueError:
                _fpr_seed = b""
            if len(_fpr_seed) != 32:
                print("  --fresh-seed takes 64 hexadecimal digits, the seed an earlier "
                      "report recorded")
                return 2
        fna_ran = _ps
        ran_task = True
        try:
            fna_artifact = artifact_bound(_p)
        except OSError as exc:
            print(f"  cannot audit {_p}: {exc}")
            return 2
        print(f"  artifact: {fna_artifact['summary']}")
        try:
            fna_result, _loaded, fna_reason = _isolated(
                args, "pq_verify.fndsa_audit", "pqverify_audit_fndsa", _p, _ps,
                symbols=_syms, prefix=args.symbol_prefix, fpr_seed=_fpr_seed,
                signatures=args.fndsa_signatures, constant_time=args.constant_time,
                sampler_alpha=args.fndsa_alpha)
            _bound = _bind_loaded(fna_artifact, _loaded)
            fna_reason = fna_reason or _bound
            if fna_reason:
                fna_result = None
                print(f"  cannot verify: {fna_reason}")
        except OSError as exc:
            fna_reason = _unloaded(exc)
            print(f"  cannot audit: {fna_reason}")
    sla_result = sla_ran = sla_reason = sla_artifact = None
    if getattr(args, "audit_slhdsa", None):
        from .slhdsa_audit import SETS as _SL_SETS, _ROLES as _SL_ROLES
        _p, _ps = args.audit_slhdsa
        if _ps not in _SL_SETS:
            print(f"  unknown parameter set {_ps!r} for --audit-slhdsa — known: "
                  f"{', '.join(_SL_SETS)}")
            return 2
        _syms = {}
        for item in args.slhdsa_symbol:
            role, _, sym = item.partition("=")
            if role not in (*_SL_ROLES, "param") or not sym:
                print(f"  bad --slhdsa-symbol {item!r}: use ROLE=SYMBOL with ROLE one "
                      f"of {', '.join((*_SL_ROLES, 'param'))}")
                return 2
            _syms[role] = sym
        sla_ran = _ps
        ran_task = True
        try:
            sla_artifact = artifact_bound(_p)
        except OSError as exc:
            print(f"  cannot audit {_p}: {exc}")
            return 2
        print(f"  artifact: {sla_artifact['summary']}")
        try:
            sla_result, _loaded, sla_reason = _isolated(
                args, "pq_verify.slhdsa_audit", "pqverify_audit_slhdsa", _p, _ps,
                symbols=_syms, prefix=args.symbol_prefix, **_vsrc)
            _bound = _bind_loaded(sla_artifact, _loaded)
            sla_reason = sla_reason or _bound
            if sla_reason:
                sla_result = None
                print(f"  cannot verify: {sla_reason}")
        except OSError as exc:
            sla_reason = _unloaded(exc)
            print(f"  cannot audit: {sla_reason}")
    mca_result = mca_ran = mca_reason = mca_artifact = None
    if getattr(args, "audit_mceliece", None):
        from .mceliece import SETS as _MC_SETS
        from .mceliece_audit import _ROLES as _MC_ROLES
        _p, _ps = args.audit_mceliece
        if _ps not in _MC_SETS:
            print(f"  unknown parameter set {_ps!r} for --audit-mceliece — known: "
                  f"{', '.join(_MC_SETS)}")
            return 2
        _syms = {}
        for item in args.mceliece_symbol:
            role, _, sym = item.partition("=")
            if role not in _MC_ROLES or not sym:
                print(f"  bad --mceliece-symbol {item!r}: use ROLE=SYMBOL with ROLE one "
                      f"of {', '.join(_MC_ROLES)}")
                return 2
            _syms[role] = sym
        mca_ran = _ps
        ran_task = True
        try:
            mca_artifact = artifact_bound(_p)
        except OSError as exc:
            print(f"  cannot audit {_p}: {exc}")
            return 2
        print(f"  artifact: {mca_artifact['summary']}")
        try:
            mca_result, _loaded, mca_reason = _isolated(
                args, "pq_verify.mceliece_audit", "pqverify_audit_mceliece", _p, _ps,
                symbols=_syms, prefix=args.symbol_prefix,
                constant_time_check=args.constant_time)
            _bound = _bind_loaded(mca_artifact, _loaded)
            mca_reason = mca_reason or _bound
            if mca_reason:
                mca_result = None
                print(f"  cannot verify: {mca_reason}")
        except OSError as exc:
            mca_reason = _unloaded(exc)
            print(f"  cannot audit: {mca_reason}")
    hqa_result = hqa_ran = hqa_reason = hqa_artifact = None
    if getattr(args, "audit_hqc", None):
        from .hqc import set_name as _hqc_set
        from .hqc_audit import _ROLES as _HQ_ROLES
        _p, _ps = args.audit_hqc
        try:
            _ps = _hqc_set(_ps)
        except ValueError as exc:
            print(f"  {exc}")
            return 2
        _syms = {}
        for item in args.hqc_symbol:
            role, _, sym = item.partition("=")
            if role not in _HQ_ROLES or not sym:
                print(f"  bad --hqc-symbol {item!r}: use ROLE=SYMBOL with ROLE one "
                      f"of {', '.join(_HQ_ROLES)}")
                return 2
            _syms[role] = sym
        hqa_ran = _ps
        ran_task = True
        try:
            hqa_artifact = artifact_bound(_p)
        except OSError as exc:
            print(f"  cannot audit {_p}: {exc}")
            return 2
        print(f"  artifact: {hqa_artifact['summary']}")
        try:
            hqa_result, _loaded, hqa_reason = _isolated(
                args, "pq_verify.hqc_audit", "pqverify_audit_hqc", _p, _ps,
                symbols=_syms, prefix=args.symbol_prefix,
                profile=args.hqc_profile or "v5", seed=args.hqc_seed)
            _bound = _bind_loaded(hqa_artifact, _loaded)
            hqa_reason = hqa_reason or _bound
            if hqa_reason:
                hqa_result = None
                print(f"  cannot verify: {hqa_reason}")
        except OSError as exc:
            hqa_reason = _unloaded(exc)
            print(f"  cannot audit: {hqa_reason}")
    har_result = har_artifact = None
    if getattr(args, "audit_harness", None):
        import shlex as _shlex
        from .harness_audit import (KEM_SETS as _HK, DSA_SETS as _HD,
                                    harness_executable, pqverify_audit_harness)
        from .report import artifact_harness
        _cmd, _ps = args.audit_harness
        if _ps not in _HK + _HD:
            print(f"  unknown parameter set {_ps!r} for --audit-harness — known: "
                  f"{', '.join(_HK + _HD)}")
            return 2
        try:
            _argv = _shlex.split(_cmd)
        except ValueError as exc:
            print(f"  cannot parse the harness command: {exc}")
            return 2
        if not _argv:
            print("  --audit-harness needs a command")
            return 2
        ran_task = True
        har_artifact = artifact_harness(harness_executable(_argv), _argv)
        print(f"  artifact: {har_artifact['summary']}  (the harness)")
        _t = args.audit_timeout
        har_result = pqverify_audit_harness(
            _argv, _ps, timeout=60 if _t is None else (_t or None),
            accumulated=_acc_n(_ps))
    con_result = None
    if getattr(args, "audit_contained", None):
        from .core import _KEM_SIZES as _CK
        from .contained import FRESH_DEFAULT, pqverify_audit_contained
        _p, _ps = args.audit_contained
        if _ps not in _CK:
            print(f"  unknown parameter set {_ps!r} for --audit-contained — known: "
                  f"{', '.join(sorted(_CK))}. The contained worker serves ML-KEM; for "
                  f"ML-DSA use --audit-dsa, or --audit-harness with a harness of your own")
            return 2
        import os as _os_c
        if not _os_c.path.isfile(_p):
            print(f"  cannot audit {_p}: no such file")
            return 2
        _seed = None
        if args.fresh_seed:
            try:
                _seed = bytes.fromhex(args.fresh_seed)
            except ValueError:
                _seed = b""
            if len(_seed) != 32:
                print("  --fresh-seed takes 64 hexadecimal digits, the seed a contained "
                      "audit's report recorded")
                return 2
        if args.fresh_count is not None and not 1 <= args.fresh_count <= 1000:
            print("  --fresh-count must be between 1 and 1000")
            return 2
        ran_task = True
        _t = args.audit_timeout
        con_result = pqverify_audit_contained(
            _p, _ps, keypair=args.kem_keypair, encaps=args.kem_encaps,
            decaps=args.kem_decaps, prefix=args.symbol_prefix,
            timeout=60 if _t is None else (_t or None), accumulated=_acc_n(_ps),
            fresh=args.fresh_count or FRESH_DEFAULT, fresh_seed=_seed)
    hbsa_result = hbsa_reason = hbsa_artifact = None
    hbsa_ran = bool(getattr(args, "audit_hbs", None))
    if hbsa_ran:
        from .hbs_audit import pqverify_audit_hbs, AdapterError
        ran_task = True
        try:
            hbsa_artifact = artifact_bound(args.audit_hbs)
        except OSError as exc:
            print(f"  cannot audit {args.audit_hbs}: {exc}")
            return 2
        print(f"  artifact: {hbsa_artifact['summary']}")
        try:
            hbsa_result, _loaded, hbsa_reason = _isolated(
                args, "pq_verify.hbs_audit", "pqverify_audit_hbs", args.audit_hbs,
                full=args.audit_hbs_full)
            _bound = _bind_loaded(hbsa_artifact, _loaded)
            hbsa_reason = hbsa_reason or _bound
            if hbsa_reason:
                hbsa_result = None
                print(f"  cannot verify: {hbsa_reason}")
        except (OSError, AdapterError) as exc:
            hbsa_reason = str(exc)
            print(f"  cannot audit: {hbsa_reason}")
    scan_coverage = None
    if args.audit_so:
        path, sym = args.audit_so
        ran_task = True
        try:
            scan_artifact = artifact_bound(path)
        except OSError as exc:
            print(f"  cannot audit {path}: {exc}")
            return 2
        print(f"  artifact: {scan_artifact['summary']}")
        out, _loaded, why = _isolated(args, "pq_verify.cli", "_audit_so_task",
                                      path, sym)
        _bound = _bind_loaded(scan_artifact, _loaded)
        why = why or _bound
        if why:
            # Still a report: a target that crashed or hung gets the same
            # JSON/SARIF a failing one does, with nothing counted as passed.
            print(f"  cannot verify {path}: {why}")
            scan_results = [{"name": f"{path}:{sym}", "passed": 0, "total": 0,
                             "findings": [f"cannot verify: {why}"],
                             "finding_rules": ["PQV000"],
                             "finding_keys": ["cannot-verify"]}]
        elif out[0] == "input":
            # An unloadable file or a refused width/field mismatch is an input
            # error, not a verification outcome: say so and stop rather than
            # emitting a report about a target that was never audited.
            print(f"  cannot audit {path}: {out[1]}")
            return 2
        else:
            _, scan_results, _full, _gaps = out
            scan_coverage = {"full": _full, "gaps": _gaps}
        # SARIF locates and fingerprints the findings by the library's own
        # path and the symbol, not the scan's display name (ntt_<basename>).
        for _r in scan_results:
            _r.update(target=path, subject=sym, subject_label="symbol")

    # Default: run the self-suite.
    selftest_results = None
    if not ran_task:
        selftest_results = run_selftest(quick=args.quick)

    # ---- machine-readable output --------------------------------------
    # One native report per invocation, chosen most-specific-first, so two
    # tasks in one command cannot silently overwrite each other's file. The
    # exit code still reflects EVERY task that ran, not just the reported one.
    from .report import (to_json, to_json_acvp, to_json_hybrid, to_json_kem,
                         to_json_dsa, to_json_hbs_audit, to_json_response, to_sarif,
                         sarif_notes_for_ct, artifact_unbound, write)
    from .core import VERSION

    exit_code = 0
    json_doc = sarif_doc = None
    reported = None
    # Gating is the default. A verifier whose failures exit 0 unless a flag is
    # remembered reports green from a failed job -- the GitHub Action did
    # exactly that for --acvp-all until 2.10.0.
    gate = not args.no_fail

    if selftest_results is not None:
        _rows = [t for r in selftest_results for t in r.tests]
        _failed = [t["name"] for t in _rows
                   if not t.get("skipped") and t["passed"] is not True]
        if gate and _failed:
            print(f"  FAILING: self-suite, {len(_failed)} check(s) failed: "
                  f"{', '.join(_failed[:5])}{', ...' if len(_failed) > 5 else ''}")
            exit_code = 1

    if scan_results is not None:
        json_doc = to_json(scan_results, extra={"coverage": scan_coverage},
                           artifact=scan_artifact)
        sarif_doc = to_sarif(scan_results, tool_version=VERSION,
                             artifact=scan_artifact)
        reported = "--audit-so"
        findings = sum(len(r.get("findings", [])) for r in scan_results)
        if gate and not json_doc["summary"]["verified"]:
            print(f"  FAILING: {findings} finding(s)" if findings else
                  "  FAILING: the scan did not verify")
            exit_code = 1

    if kem_ran is not None:
        doc = to_json_kem(kem_result, artifact=kem_artifact, param_set=kem_ran,
                          library=args.audit_kem[0], reason=kem_reason)
        if json_doc is None:
            json_doc, reported = doc, "--audit-kem"
        if sarif_doc is None:
            sarif_doc = to_sarif(
                [{"name": f"{args.audit_kem[0]}:{kem_ran}",
                  "target": args.audit_kem[0], "subject": kem_ran,
                  "subject_label": "parameter set",
                  "passed": doc["summary"]["checks_passed"],
                  "total": doc["summary"]["checks_total"],
                  "findings": doc["findings"], "finding_rules": doc["finding_rules"],
                  "finding_keys": doc["finding_keys"],
                  "notes_sarif": sarif_notes_for_ct(doc.get("constant_time"))}],
                tool_version=VERSION, artifact=kem_artifact)
        # A KEM audit that found faults, or that could not run at all, must
        # not exit 0 under a CI gate. The old code set a variable nothing read.
        if gate and not doc["verified"]:
            print(f"  FAILING: KEM audit {doc['status']}")
            exit_code = 1

    if dsa_ran is not None:
        doc = to_json_dsa(dsa_result, artifact=dsa_artifact, param_set=dsa_ran,
                          library=args.audit_dsa[0], reason=dsa_reason)
        if json_doc is None:
            json_doc, reported = doc, "--audit-dsa"
        if sarif_doc is None:
            sarif_doc = to_sarif(
                [{"name": f"{args.audit_dsa[0]}:{dsa_ran}",
                  "target": args.audit_dsa[0], "subject": dsa_ran,
                  "subject_label": "parameter set",
                  "passed": doc["summary"]["checks_passed"],
                  "total": doc["summary"]["checks_total"],
                  "findings": doc["findings"], "finding_rules": doc["finding_rules"],
                  "finding_keys": doc["finding_keys"],
                  "notes_sarif": sarif_notes_for_ct(doc.get("constant_time"))}],
                tool_version=VERSION, artifact=dsa_artifact)
        if doc.get("scope"):
            print(f"  SCOPE: {doc['scope']['statement']}")
        if gate and not doc["verified"]:
            print(f"  FAILING: ML-DSA audit {doc['status']}")
            exit_code = 1
        elif (gate and getattr(args, "require_full_coverage", False)
              and doc.get("scope") and not doc["scope"]["complete"]):
            print(f"  FAILING: ML-DSA audit scope is partial and "
                  f"--require-full-coverage was set")
            exit_code = 1

    if hbsa_ran:
        doc = to_json_hbs_audit(hbsa_result, artifact=hbsa_artifact,
                                library=args.audit_hbs, reason=hbsa_reason)
        if json_doc is None:
            json_doc, reported = doc, "--audit-hbs"
        if sarif_doc is None:
            sarif_doc = to_sarif(
                [{"name": f"{args.audit_hbs}:LMS/XMSS",
                  "target": args.audit_hbs, "subject": "LMS/XMSS",
                  "subject_label": "schemes",
                  "passed": doc["summary"]["checks_passed"],
                  "total": doc["summary"]["checks_total"],
                  "findings": doc["findings"], "finding_rules": doc["finding_rules"],
                  "finding_keys": doc["finding_keys"]}],
                tool_version=VERSION, artifact=hbsa_artifact)
        if doc.get("scope"):
            print(f"  SCOPE: {doc['scope']['statement']}")
        if gate and not doc["verified"]:
            print(f"  FAILING: LMS/XMSS audit {doc['status']}")
            exit_code = 1
        elif (gate and getattr(args, "require_full_coverage", False)
              and doc.get("scope") and not doc["scope"]["complete"]):
            print(f"  FAILING: LMS/XMSS audit scope is partial and "
                  f"--require-full-coverage was set")
            exit_code = 1

    if har_result is not None:
        from .report import to_json_harness_audit
        doc = to_json_harness_audit(har_result, artifact=har_artifact)
        if json_doc is None:
            json_doc, reported = doc, "--audit-harness"
        if sarif_doc is None:
            sarif_doc = to_sarif(
                [{"name": f"{args.audit_harness[0]}:{args.audit_harness[1]}",
                  "target": (har_artifact or {}).get("path") or args.audit_harness[0],
                  "subject": args.audit_harness[1], "subject_label": "parameter set",
                  "passed": doc["summary"]["checks_passed"],
                  "total": doc["summary"]["checks_total"],
                  "findings": doc["findings"], "finding_rules": doc["finding_rules"],
                  "finding_keys": doc["finding_keys"]}],
                tool_version=VERSION, artifact=har_artifact)
        if doc.get("scope"):
            print(f"  SCOPE: {doc['scope']['statement']}")
        if gate and not doc["verified"]:
            print(f"  FAILING: harness audit {doc['status']}")
            exit_code = 1
        elif (gate and getattr(args, "require_full_coverage", False)
              and doc.get("scope") and not doc["scope"]["complete"]):
            print("  FAILING: harness audit scope is partial and "
                  "--require-full-coverage was set")
            exit_code = 1

    if con_result is not None:
        from .report import to_json_contained_audit
        doc = to_json_contained_audit(con_result)
        if json_doc is None:
            json_doc, reported = doc, "--audit-contained"
        if sarif_doc is None:
            sarif_doc = to_sarif(
                [{"name": f"{args.audit_contained[0]}:{args.audit_contained[1]}",
                  "target": args.audit_contained[0],
                  "subject": args.audit_contained[1], "subject_label": "parameter set",
                  "passed": doc["summary"]["checks_passed"],
                  "total": doc["summary"]["checks_total"],
                  "findings": doc["findings"], "finding_rules": doc["finding_rules"],
                  "finding_keys": doc["finding_keys"]}],
                tool_version=VERSION, artifact=doc["artifact"])
        if doc.get("scope"):
            print(f"  SCOPE: {doc['scope']['statement']}")
        if gate and not doc["verified"]:
            print(f"  FAILING: contained audit {doc['status']}")
            exit_code = 1
        elif (gate and getattr(args, "require_full_coverage", False)
              and doc.get("scope") and not doc["scope"]["complete"]):
            print("  FAILING: contained audit scope is partial and "
                  "--require-full-coverage was set")
            exit_code = 1

    if sla_ran is not None:
        from .report import to_json_slhdsa_audit
        doc = to_json_slhdsa_audit(sla_result, artifact=sla_artifact, param_set=sla_ran,
                                   library=args.audit_slhdsa[0], reason=sla_reason)
        if json_doc is None:
            json_doc, reported = doc, "--audit-slhdsa"
        if sarif_doc is None:
            sarif_doc = to_sarif(
                [{"name": f"{args.audit_slhdsa[0]}:{sla_ran}",
                  "target": args.audit_slhdsa[0], "subject": sla_ran,
                  "subject_label": "parameter set",
                  "passed": doc["summary"]["checks_passed"],
                  "total": doc["summary"]["checks_total"],
                  "findings": doc["findings"], "finding_rules": doc["finding_rules"],
                  "finding_keys": doc["finding_keys"]}],
                tool_version=VERSION, artifact=sla_artifact)
        if doc.get("scope"):
            print(f"  SCOPE: {doc['scope']['statement']}")
        if gate and not doc["verified"]:
            print(f"  FAILING: SLH-DSA audit {doc['status']}")
            exit_code = 1
        elif (gate and getattr(args, "require_full_coverage", False)
              and doc.get("scope") and not doc["scope"]["complete"]):
            print("  FAILING: SLH-DSA audit scope is partial and "
                  "--require-full-coverage was set")
            exit_code = 1

    if fna_ran is not None:
        from .report import to_json_fndsa_audit
        doc = to_json_fndsa_audit(fna_result, artifact=fna_artifact, param_set=fna_ran,
                                  library=args.audit_fndsa[0], reason=fna_reason)
        if json_doc is None:
            json_doc, reported = doc, "--audit-fndsa"
        if sarif_doc is None:
            sarif_doc = to_sarif(
                [{"name": f"{args.audit_fndsa[0]}:{fna_ran}",
                  "target": args.audit_fndsa[0], "subject": fna_ran,
                  "subject_label": "parameter set",
                  "passed": doc["summary"]["checks_passed"],
                  "total": doc["summary"]["checks_total"],
                  "findings": doc["findings"], "finding_rules": doc["finding_rules"],
                  "finding_keys": doc["finding_keys"],
                  "notes_sarif": sarif_notes_for_ct(doc.get("constant_time"))}],
                tool_version=VERSION, artifact=fna_artifact)
        if doc.get("scope"):
            print(f"  SCOPE: {doc['scope']['statement']}")
        if gate and not doc["verified"]:
            print(f"  FAILING: FN-DSA audit (draft) {doc['status']}")
            exit_code = 1
        elif (gate and getattr(args, "require_full_coverage", False)
              and doc.get("scope") and not doc["scope"]["complete"]):
            print(f"  FAILING: FN-DSA audit scope is partial and "
                  f"--require-full-coverage was set")
            exit_code = 1

    if mca_ran is not None:
        from .report import to_json_mceliece_audit
        doc = to_json_mceliece_audit(mca_result, artifact=mca_artifact, param_set=mca_ran,
                                     library=args.audit_mceliece[0], reason=mca_reason)
        if json_doc is None:
            json_doc, reported = doc, "--audit-mceliece"
        if sarif_doc is None:
            sarif_doc = to_sarif(
                [{"name": f"{args.audit_mceliece[0]}:{mca_ran}",
                  "target": args.audit_mceliece[0], "subject": mca_ran,
                  "subject_label": "parameter set",
                  "passed": doc["summary"]["checks_passed"],
                  "total": doc["summary"]["checks_total"],
                  "findings": doc["findings"], "finding_rules": doc["finding_rules"],
                  "finding_keys": doc["finding_keys"],
                  "notes_sarif": sarif_notes_for_ct(doc.get("constant_time"))}],
                tool_version=VERSION, artifact=mca_artifact)
        if doc.get("scope"):
            print(f"  SCOPE: {doc['scope']['statement']}")
        if gate and not doc["verified"]:
            print(f"  FAILING: Classic McEliece audit {doc['status']}")
            exit_code = 1
        elif (gate and getattr(args, "require_full_coverage", False)
              and doc.get("scope") and not doc["scope"]["complete"]):
            print(f"  FAILING: Classic McEliece audit scope is partial and "
                  f"--require-full-coverage was set")
            exit_code = 1

    if hqa_ran is not None:
        from .report import to_json_hqc_audit
        doc = to_json_hqc_audit(hqa_result, artifact=hqa_artifact, param_set=hqa_ran,
                                library=args.audit_hqc[0], reason=hqa_reason)
        if json_doc is None:
            json_doc, reported = doc, "--audit-hqc"
        if sarif_doc is None:
            sarif_doc = to_sarif(
                [{"name": f"{args.audit_hqc[0]}:{hqa_ran}",
                  "target": args.audit_hqc[0], "subject": hqa_ran,
                  "subject_label": "parameter set",
                  "passed": doc["summary"]["checks_passed"],
                  "total": doc["summary"]["checks_total"],
                  "findings": doc["findings"], "finding_rules": doc["finding_rules"],
                  "finding_keys": doc["finding_keys"]}],
                tool_version=VERSION, artifact=hqa_artifact)
        if doc.get("scope"):
            print(f"  SCOPE: {doc['scope']['statement']}")
        if gate and not doc["verified"]:
            print(f"  FAILING: HQC decoder audit {doc['status']}")
            exit_code = 1
        elif (gate and getattr(args, "require_full_coverage", False)
              and doc.get("scope") and not doc["scope"]["complete"]):
            print("  FAILING: HQC decoder audit scope is partial and "
                  "--require-full-coverage was set")
            exit_code = 1

    if response_result is not None:
        doc = to_json_response(response_result)
        if json_doc is None:
            json_doc, reported = doc, "--verify-response"
        if sarif_doc is None:
            sarif_doc = to_sarif(
                [{"name": f"{response_result.get('parameter_set')}:response",
                  "target": response_result.get("response_file"),
                  "subject": response_result.get("parameter_set"),
                  "subject_label": "parameter set",
                  "passed": response_result.get("passed", 0),
                  "total": response_result.get("total", 0),
                  "findings": response_result.get("findings", []),
                  "finding_rules": response_result.get("finding_rules", []),
                  "finding_keys": response_result.get("finding_keys", [])}],
                tool_version=VERSION, artifact=response_result.get("artifact"))
        # INCOMPLETE and CANNOT VERIFY are both "did not verify".
        if gate and not response_result["verified"]:
            print(f"  FAILING: {response_result['status']}")
            exit_code = 1

    if hybrid_result is not None:
        doc = to_json_hybrid(hybrid_result)
        if json_doc is None:
            json_doc, reported = doc, "--verify-hybrid"
        if sarif_doc is None:
            sarif_doc = to_sarif(
                [{"name": f"{hybrid_result.get('group')}:hybrid",
                  "target": hybrid_result.get("transcript_file"),
                  "subject": hybrid_result.get("group"), "subject_label": "group",
                  "passed": hybrid_result.get("passed", 0),
                  "total": hybrid_result.get("total", 0),
                  "findings": hybrid_result.get("findings", []),
                  "finding_rules": hybrid_result.get("finding_rules", []),
                  "finding_keys": hybrid_result.get("finding_keys", [])}],
                tool_version=VERSION, artifact=hybrid_result.get("artifact"))
        # PARTIAL and CANNOT VERIFY are both "did not verify".
        if gate and not hybrid_result["verified"]:
            print(f"  FAILING: hybrid {hybrid_result['status']}")
            exit_code = 1

    if proofs_result is not None:
        doc = {"schema": "pq-verify/proofs-report", "tool_version": VERSION,
               "status": proofs_result["status"], "verified": proofs_result["verified"],
               "summary": {"checks_passed": proofs_result["passed"],
                           "checks_total": proofs_result["total"]},
               "files": proofs_result["files"],
               "artifact": {"summary": "pq-verify's shipped Coq proofs"}}
        if json_doc is None:
            json_doc, reported = doc, "--proofs"
        if gate and not proofs_result["verified"]:
            print(f"  FAILING: proofs {proofs_result['status']}")
            exit_code = 1

    if source_result is not None:
        from .report import to_json_source_audit
        doc = to_json_source_audit(source_result)
        if json_doc is None:
            json_doc, reported = doc, "--audit-source"
        if sarif_doc is None:
            sarif_doc = to_sarif([{"name": "source", "target": args.audit_source,
                                   "findings": doc["findings"],
                                   "finding_rules": doc["finding_rules"],
                                   "finding_keys": doc["finding_keys"],
                                   "finding_locations": doc["finding_locations"]}],
                                 tool_version=VERSION, artifact=doc["artifact"])
        if gate and not doc["verified"]:
            print(f"  FAILING: source audit {doc['status']}"
                  + (f" ({doc['reason']})" if doc.get("reason") else ""))
            exit_code = 1

    if edge_result is not None:
        doc = {"schema": "pq-verify/edge-report", "tool_version": VERSION,
               "status": edge_result["status"], "verified": edge_result["verified"],
               "vectors": edge_result.get("vectors"),
               "summary": {"checks_passed": edge_result["passed"],
                           "checks_total": edge_result["total"]},
               "sets": edge_result["sets"],
               "artifact": {"summary": "pq-verify's reference implementations"}}
        if json_doc is None:
            json_doc, reported = doc, "--edge-cases"
        if gate and not edge_result["verified"]:
            print(f"  FAILING: edge cases {edge_result['status']} "
                  f"({edge_result['passed']}/{edge_result['total']})")
            exit_code = 1

    if hbs_result is not None:
        from .report import to_json_hbs
        doc = to_json_hbs(hbs_result)
        if json_doc is None:
            json_doc, reported = doc, "--lms-xmss"
        if gate and not doc["verified"]:
            print(f"  FAILING: LMS/XMSS {doc['status']} "
                  f"({doc['summary']['checks_passed']}/{doc['summary']['checks_total']})")
            exit_code = 1

    if mce_result is not None:
        from .report import to_json_mceliece
        doc = to_json_mceliece(mce_result)
        if json_doc is None:
            json_doc, reported = doc, "--mceliece"
        if gate and not doc["verified"]:
            print(f"  FAILING: Classic McEliece {doc['status']} "
                  f"({doc['summary']['checks_passed']}/{doc['summary']['checks_total']})")
            exit_code = 1

    if hqc_result is not None:
        from .report import to_json_hqc
        doc = to_json_hqc(hqc_result)
        if json_doc is None:
            json_doc, reported = doc, "--hqc"
        if gate and not doc["verified"]:
            print(f"  FAILING: HQC code layer {doc['status']} "
                  f"({doc['summary']['checks_passed']}/{doc['summary']['checks_total']})")
            exit_code = 1

    if fndsa_result is not None:
        from .report import to_json_fndsa
        doc = to_json_fndsa(fndsa_result)
        if json_doc is None:
            json_doc, reported = doc, "--fndsa"
        if gate and not doc["verified"]:
            print(f"  FAILING: FN-DSA (draft) {doc['status']} "
                  f"({doc['summary']['checks_passed']}/{doc['summary']['checks_total']})")
            exit_code = 1

    if acvp_results:
        doc = to_json_acvp(acvp_results)
        if json_doc is None:
            json_doc, reported = doc, "ACVP"
        if gate and not doc["verified"]:
            print(f"  FAILING: ACVP {doc['status']} "
                  f"({doc['summary']['checks_passed']}/"
                  f"{doc['summary']['checks_total']})")
            exit_code = 1

    if args.json:
        if json_doc is not None:
            write(args.json, json_doc)
            print(f"  wrote {args.json}  (report for {reported}; "
                  f"artifact: {shown(json_doc['artifact']['summary'], 400)})")
        else:
            print(f"  note: --json wrote nothing — this task emits no "
                  f"machine-readable report")
    if args.sarif:
        if sarif_doc is not None:
            write(args.sarif, sarif_doc)
            print(f"  wrote {args.sarif}")
        else:
            print(f"  note: --sarif wrote nothing — this task emits no "
                  f"machine-readable report")

    # ---- integrity: did this run cover what the tool claims? -----------
    # Reported LAST, after every task, so it reflects the whole run.
    from .core import integrity_report
    # A self-suite-only run has already printed this inside its summary; the
    # gate below still uses it, but printing it twice reads as two reports.
    _full, _gaps = integrity_report(verbose=ran_task)
    if getattr(args, "require_full_coverage", False) and not _full:
        print("  FAILING: degraded run and --require-full-coverage was set")
        exit_code = 1

    return exit_code


if __name__ == "__main__":
    sys.exit(main())
