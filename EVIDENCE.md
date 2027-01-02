# Evidence: each claim, and how to check it

Each claim pq-verify makes, with the command that reproduces it, the CI job
that re-runs it, what it is pinned to, and what it does not show. None of it
is a certificate: a CMVP certificate is issued by NIST and the Canadian Centre
for Cyber Security after an accredited laboratory has tested the module.

**Verdicts.** A check ends VERIFIED, FINDINGS PRESENT or CANNOT VERIFY. CANNOT
VERIFY means a tool or input was missing, or a check did not decide; it is
never a pass. In the self-suite, a check whose optional dependency is missing
reports ⊘ SKIPPED, which is never a pass either.

**The audits' checks are shown to fail.** Each audit's checks are shown
failing on planted defects, in the run itself or in CI, so a pass is one they
could have refused:
- self-tests inside a run: CBMC's own, and each exhaustive test's control;
- mutants in CI: one planted bug each, which the audit must catch in the
  stage its row names;
- reachability checks: a false assertion at the end of each CBMC harness
  must fail.

CI's vendor-audit jobs run on every change to the audit code and weekly; a
row whose result differs from the one recorded fails the job.

## The claims

| Claim | Reproduce | Re-run in CI | Pinned to | Does not show |
|---|---|---|---|---|
| pq-verify's own references pass every NIST ACVP vector of the default run: ML-KEM 240, ML-DSA 615, SLH-DSA 624, LMS 87, 1,566 in all | `pq-verify --acvp-all`, offline, about a minute | `tests.yml`: each `py3.x` job and `macOS (Apple silicon)`; all four suites must run | the vectors shipped in `pq_verify/vectors/`, checked by `tools/doctor.py` in the `py3.x` jobs; `watch-nist-vectors.yml` checks NIST for changes weekly | anything about another implementation. These are the references every verdict rests on |
| SLH-DSA signature generation matches NIST byte for byte: 624 signatures | `pq-verify --slhdsa-siggen`, about 30 minutes | `slhdsa-siggen.yml`, weekly and on changes to it | the same vectors | as above |
| The self-suite: 160 checks, 54 of them on PQC | `pq-verify` | `tests.yml`, `self-suite (base)`, `(dev)` and `(full)`: the total is 160, none fail, every skip names its dependency, and the missing set is exactly the profile's | `constraints-reference.txt` for the reference packages | anything from the other 106 checks (the harness, classical and research engines), which are never PQC evidence |
| Coq proofs, for every input in range: FIPS 203's and FIPS 204's forward NTTs equal the CRT map they are defined to compute; `montgomery_reduce`, `barrett_reduce` and `reduce32` are congruent to their input and within bound, with no intermediate overflow | `pq-verify --proofs`, which needs `coqc`; CI uses Coq 8.18.0 | `tests.yml`, `self-suite (full)`, which installs Coq. Every theorem must print "Closed under the global context", and tests plant a wrong NTT spec, a false Montgomery range and an `Admitted` proof, each of which must be refused | `pq_verify/coq/NTT.v`, `Reduce.v` | anything about compiled code: these are the algorithms as written in Coq ([LIMITS.md](LIMITS.md#proofs-and-tests)) |
| Each third-party library's result in [AUDITS.md](AUDITS.md): ML-KEM, ML-DSA, SLH-DSA, LMS/XMSS, FN-DSA (draft), Classic McEliece, HQC | `python3 tools/vendor_audit.py`, or `--only` one scheme | `vendor-audits.yml`, `vendor audits (pinned libraries)`: each library rebuilt and re-audited, and each mutant listed for a row must fail | each library's commit in `tools/vendor_audits.json`; the reference packages in `constraints-reference.txt` | another version, build, compiler or CPU than the one pinned; behaviour when not under test ([LIMITS.md](LIMITS.md#what-a-pass-is-about)) |
| Constant time (`--constant-time`): no branch or memory address depends on a secret, in ML-KEM's Encaps and Decaps (and, on x86-64 with gdb, no integer division they execute takes a secret operand: `PQV013`), ML-DSA's key generation and signing (in a build carrying its own annotations), Classic McEliece's Encaps and Decaps, and FN-DSA's signing (beyond the branches its signer takes by design, matched by source line in a build with debug information) | `pq-verify --audit-kem LIB.so ML-KEM-768 --constant-time`, and the same with `--audit-dsa`, `--audit-mceliece` and `--audit-fndsa` | the vendor-audit rows above, including planted leaks that must be reported | as above, run under Valgrind memcheck | a proof for all inputs: it sees the runs it makes. Nor instruction timing: the latency of a division is not measured, divisions are checked only for ML-KEM and only those that run, and the integer divisions reachable from a secret-input entry are marked (`PQV012`, a review pointer, not a timing verdict). Nor the values computed, prefetches, or other builds ([LIMITS.md](LIMITS.md#side-channels)) |
| CBMC proves PQClean's ML-KEM and ML-DSA NTT and reduction code free of undefined behaviour on every input FIPS 203 or 204 allows, with each output in its bound; the reductions are tested on every input their contracts allow, and the zeta tables and ML-DSA's rounding in full | `pq-verify --audit-source DIR`; as CI runs it, `python3 tools/source_audit.py --scheme ml-kem` (or `ml-dsa`) | `vendor-audits.yml`, four `source audit` jobs: all six parameter sets VERIFIED, and all 7 ML-KEM and 12 ML-DSA mutants caught | PQClean at `0586a824`; Kissat at commit `8af8e56`, its 4.0.4 release; CBMC 5.95.1 and Z3 4.8.12 from Ubuntu 24.04's packages | that the NTTs compute the standard's transform, any other function, `poly_chknorm`'s decision, strict aliasing, timing ([SOURCE-AUDIT.md](SOURCE-AUDIT.md#what-this-does-not-show)) |
| LMS/HSS and XMSS/XMSS^MT: pq-verify's references agree with every other pinned source | `pq-verify --lms-xmss`; every height-10 tree with `--lms-xmss-full` | `tests.yml` at the default budget; `lms-xmss-full.yml` weekly, in full | the pinned vectors in `pq_verify/vectors/` | anything about a library: that is `--audit-hbs`, in the vendor audits |
| FN-DSA (draft FIPS 206), Classic McEliece (not a FIPS standard) and HQC's code layer (standard not final): the references against their pinned vectors | `pq-verify --fndsa`, `--mceliece`, `--hqc` | `tests.yml`, each `py3.x` job | the pinned KATs and upstream outputs in `pq_verify/vectors/` | a FIPS 203, 204 or 205 verdict: each is its own track. HQC's covers its error-correcting code, not the KEM |
| FN-DSA's sampler stage (draft) holds the variance of log\|x/y\| over neighbouring nonzero signature coefficients to the second-order Mellin–zeta value for D<sub>Z,σ</sub> (within 1.2e-13 of the exact sum), and the signed coefficients to SAGA's pooled chi-square; a sampler that draws again 12% of the time when \|x\| ≤ 3 fails the first while every older test passes, one that returns 0 for 0.12% of its draws fails the second while every other test passes, and an exact sampler passes both | `python -m pytest tests/test_fndsa_sampler_gates.py -q`, about 15 s; on a library, `pq-verify --audit-fndsa LIB FN-DSA-512` | `tests.yml`, each `py3.x` job; `vendor-audits.yml` on PQClean's and liboqs's Falcon | the reference values to Table 1 of the log-ratio paper, in the test; SAGA's bucket rule, transcribed in the test from PQShield/SAGA `1893b6e` | that a library's real fault reaches its signatures this way: the signing basis averages a base sampler's faults, and no planted signer moves the log-ratio; the 6-sd tail rates (2.0e-9 and 9.7e-10 per audit) are computed, not measured |
| An implementation that cannot be loaded (an HSM, a service) can be given fresh ACVP questions, whose answers exist nowhere until pq-verify computes them | `pq-verify --emit-prompt SET --fresh-key K`, then `--verify-response` | `tests.yml` tests: a computing responder passes; a prompt carries no answer; one wrong byte is a finding; published answers do not pass a fresh prompt | the auditor's key | which code answered: such a report says `artifact: none` ([LIMITS.md](LIMITS.md#what-a-pass-is-about)) |
| A library verdict is bound to the SHA-256 of the audited file, and the report lists that of the shared objects loaded with it and still mapped when the audit ended | any library audit with `--json FILE` | `tests.yml` tests: the binding is the file's own digest; a hash the vendor asserts is not a binding; a prompt/response result is never bound; a library the audited one needs is listed (by a contained audit whatever its inode number) | — | that the binary behaves the same when it is not under test; that nothing else ran: a library unloaded again during the audit, or one that Python had loaded before it, is not listed |
| Each audit of a built library, or of one behind a harness, is VERIFIED only if every stage it requires ran and passed, and its report's counts, findings and status agree with its stages' outcomes. Anything else exits 1: a stage that never ran, or could not be checked, is not a pass | `python -m pytest tests/test_verdict_routes.py -q`, about 2 minutes; the rule alone, `python -m pytest tests/test_pqverify.py -q -k "verdict_rule or finalize"` | `tests.yml`, each `py3.x` job: every stage of each audit is taken away in turn (Classic McEliece's in `tests/test_pqverify.py` and `tests/test_verdict_gates.py`) | the stages each audit requires, listed in the tests | that a stage's own checks are right, or all of them ran; that nothing else should be a stage. Nor the other reports, which `tests/test_pqverify.py` lists as not yet moved ([LIMITS.md](LIMITS.md#verdicts)) |
| A contained audit (`--audit-contained`) scores an ML-KEM library in pq-verify's own process: the library runs from a sealed copy, in a worker under a seccomp filter that pq-verify confirms before the library is mapped, and is asked fresh questions besides NIST's | `pq-verify --audit-contained LIB SET` | `tests.yml` tests, with planted libraries: every system call on the filter's list kills the worker; a library that writes a file, changes one, forks as it loads or signals another process is stopped and reported; one that answers NIST's vectors from a table passes them and fails the fresh questions; one that ignores the randomness it is given fails NIST's vectors as it does under `--audit-kem`; a process left behind is stopped and reported, also when the worker died first; a file swapped on disk does not change what runs; a library mapped before it was asked for, or not seen mapped once it is loaded, cannot be verified, nor one that makes the worker's memory map unreadable. `vendor-audits.yml`: on each pinned ML-KEM library the contained audit agrees with `--audit-kem` stage by stage | the pinned ML-KEM libraries' commits | that the filter's list is complete (it is a deny-list); anything about a library that computes correctly only while it is audited; that the worker cannot read files (it can); AArch64, where it does not run |
| Hybrid groups (RFC 10024), such as X25519MLKEM768: component order, offsets and lengths, checked from the wire bytes | `pq-verify --verify-hybrid TRANSCRIPT` | `tests.yml` steps: prompts are emitted and round-trip; an unparseable transcript fails a gate | — | the security of the combination, or of either component's implementation |
| Implementations in any language, audited through a Crucible-protocol harness | `python3 tools/harness_audit.py` | `vendor-audits.yml`, `harness audits (Crucible protocol, pinned)` | each harness's commit in `tools/harness_audits.json` | that the harness speaks for the library, which cannot be proved across a process boundary |
| An ML-DSA library, a liboqs with SLH-DSA, or an ML-KEM or ML-DSA harness, that draws its own randomness is not excused from key generation, encapsulation and signing: its own Decaps or Verify has to accept what it makes (stage `roundTrip`) | `python -m pytest tests/test_own_randomness.py -q`, about a minute | `tests.yml`, each `py3.x` job, with planted faults that were VERIFIED before: a shared secret of zeros, a signature over part of the message, a key pair whose halves do not match, the same key pairs again and again, an SLH-DSA signer and verifier that hash with the same wrong function | 25 key pairs for each audit, and for each signing interface; 37 for SLH-DSA; for an ML-DSA harness, one of NIST's as well | that the randomness is good, or the keys' distribution right ([LIMITS.md](LIMITS.md#within-a-covered-scheme)) |
| Where an ML-DSA library, or a harness, cannot be given all of NIST's signing and verification vectors, because it draws its own `rnd`, or takes no context or no expanded signing key, its Verify has to accept NIST's own signatures, those of the signing vectors (stage `sigGenVerify`) | `python -m pytest tests/test_nists_signatures.py -q`, about a minute | `tests.yml`, each `py3.x` job, with planted faults that were VERIFIED before: a Verify that looks at the first KiB of a message, and a Sign and a Verify with the same wrong identifier for a pre-hash function; `vendor-audits.yml`, `harness audits (Crucible protocol)`, for CIRCL | NIST's signatures in the bundle. Their public keys, which NIST leaves out, are computed from the signing keys: the same computation gives NIST's own for the 75 key pairs it publishes whole | a fault that starts at messages longer than NIST's ([LIMITS.md](LIMITS.md#within-a-covered-scheme)) |
| An ML-KEM harness whose library keeps its decapsulation keys as seeds is not reported as faulty for refusing NIST's, which are expanded, and is not excused from decapsulation: its Decaps has to give the answers published for seeds (stage `decapsSeed`) | `python -m pytest tests/test_seed_form_keys.py -q`, under half a minute | `tests.yml`, each `py3.x` job, with planted faults: seeds expanded as in FIPS 203's draft, Kyber's shared secret, no implicit rejection, an error or zeros in its place, a seed of any length accepted, expanded keys taken without their hash check, keys of its own that are neither seeds nor expanded keys | Wycheproof's 160, 161 and 162 shared secrets for ML-KEM-512, 768 and 1024 | that NIST's own answers hold: its decapsulation vectors have none for a seed ([LIMITS.md](LIMITS.md#within-a-covered-scheme)) |
| An ML-DSA harness whose library keeps its signing keys as 32-byte seeds is not reported as faulty for refusing NIST's, which are expanded, and is not excused from signing: its Sign has to make the signatures published for seeds (stage `sigGenSeed`), and signatures on longer messages that its Verify accepts (`roundTrip`). A wrong seed, or a key of any other form, is a finding | `python -m pytest tests/test_seed_form_signing_keys.py -q`, about a minute and a half | `tests.yml`, each `py3.x` job, with planted faults, whatever randomness the harness draws for itself and whether it signs M or M′: a wrong seed, a seed expanded as in FIPS 204's draft, 32 bytes that are no seed, a key of 33 or 64 bytes, a seed before its expanded key, an expanded key in another order, a public key or a signature with a byte in front, a key of any length accepted, a Sign or a Verify or both that look at the first KiB of a message, a wrong identifier for a pre-hash function | Wycheproof's 71 to 84 signatures for each parameter set | that NIST's own answers hold: its signing vectors have none for a seed ([LIMITS.md](LIMITS.md#within-a-covered-scheme)) |
| Each release is built by CI, with SLSA provenance and an SBOM attested | `gh attestation verify pq_verify-<version>-py3-none-any.whl --repo bigDSanalyst/pq-verify` | `release.yml`, run by the maintainer | — | anything about correctness: provenance says where a file came from |
| From v2.24.0, each release is also a container image, built from its attested wheel on a base image pinned by digest, and run as a user that is not root | `gh attestation verify oci://ghcr.io/bigdsanalyst/pq-verify:<version> --repo bigDSanalyst/pq-verify` | `release.yml`'s image job (from the `dist` artifact, once `gh attestation verify` has checked the wheel's provenance: signed by `release.yml`, for the released commit); `oci-image.yml` on pull requests, which builds and runs it and pushes nothing; `tests/test_oci_image.py` | the base image's digest in `Dockerfile`, which Dependabot proposes updates to; the wheel's attestation | that two builds are the same bytes: the Debian packages (gcc, g++, binutils) come from Debian's mirrors when it is built |
| The whole test suite runs on every Python version that pq-verify says it supports, and on each one that its workflows, the Action and the container image use | `python -m pytest tests/ -q`, with each version | `tests.yml`, one job per version; `release.yml`, before each release; `tests/test_python_versions.py` holds the classifiers, README.md, ARCHITECTURE.md and each version used to that matrix | the matrix in `tests.yml` | another build of the same version: the suite runs on the builds GitHub's runners install; in the image, whose Python is Docker's, CI runs the NIST suites only |
| The unit tests of the code that turns checks into a verdict notice each small mistake planted in it. That code: `pq_verify/verdict.py`, and in `pq_verify/response.py` the comparison of an answer and the scoring of an LMS signature | `python -m pytest tests/test_inward_mutation.py -q -rP`, about 5 s: one mistake at a time, hundreds in all, and a unit test has to fail on each; the number planted in each function is printed | `tests.yml`, each `py3.x` job and macOS. Its controls: the unit tests pass on the code as it is, and with one of them left out, the mistakes that only it notices are named | the kinds of mistake, with an example of each, in the test | two mistakes at once, other kinds, or a rule that is wrong in itself; nor anything about the rest of pq-verify: the audits, which count the cases, and the writing of the reports |
| CI's workflows pin each action to a commit and are checked for unsafe patterns | `zizmor .` | `zizmor.yml`, with zizmor 1.31.1, on every push and pull request | each action's commit | — |

## Not re-run by CI

AUDITS.md's first sections predate the pinned vendor audits. These are the
symbol audits of liboqs, PQClean and the pq-crystals reference, the BoringSSL
vector cross-check, and the negative control. pq-verify v2.6.4 produced them
on 2026-08-08, against the commits each section names, and gives the commands
to repeat them. CI does not repeat them; the full-scheme audits of the same
libraries, which it does, are in the tables below them.

## Reproducing the results

The checks of pq-verify itself need Python 3.9 or later and `gcc`, and run
offline:

```bash
pip install "pq-verify[full]"
pq-verify                  # the self-suite
pq-verify --acvp-all       # 1,566 NIST ACVP vectors
pq-verify --proofs         # the Coq proofs, with coqc installed (CI: Coq 8.18.0)
```

The vendor audits rebuild each pinned library, so they also need `cmake`,
`libssl-dev` and, for constant time, `valgrind`. The source audit needs `cbmc`
and, for ML-DSA, `z3` and Kissat; [SOURCE-AUDIT.md](SOURCE-AUDIT.md) says how
to build Kissat. From a checkout:

```bash
python3 tools/vendor_audit.py
python3 tools/source_audit.py --scheme ml-kem
python3 tools/source_audit.py --scheme ml-dsa
```

What pq-verify cannot check is in [LIMITS.md](LIMITS.md), and what it has
found in public libraries is in [AUDITS.md](AUDITS.md).

## Reproduced outside CI

These runs repeat a CI job on another machine, from a clean clone at the
commit shown. A run is listed only with its machine, its toolchain and its
result.

| Date | Command, at commit | Machine | Result |
|---|---|---|---|
| 2026-10-29 | `python3 tools/vendor_audit.py --only ML-DSA`, at `f34d06b` | Google Colab: AMD EPYC 7B12, Python 3.13.18, GCC 13.3.0 | exit 0: every ML-DSA row, mutant and constant-time result as AUDITS.md records |

That run rebuilt all six ML-DSA rows from their pinned commits, for all three
parameter sets. The liboqs rows came out as AUDITS.md records them: 322, 362
and 384 checks through the OQS API, and 464, 513 and 535 for each
mldsa-native backend, with each liboqs mutant caught and constant time
CANNOT VERIFY. A count leaves out the tests a library's API cannot be asked,
such as the OQS API's missing internal, pre-hash and external-μ entry points;
AUDITS.md counts them as not applicable, never as passes.
