# Limits

What pq-verify does not check, in one place. Each item is also stated where
the check it limits is documented; this page collects them so a reader can
see the edges before reading a result. A pass means what the check that
produced it says, and nothing on this page.

---

## What a pass is about

- **The binary you gave it, behaving as it did under test.** A library built
  to recognise pq-verify could behave differently when it is not being
  audited. That is the limit of any black-box test. The answers are a build
  you control, and the prompt/response path below
  ([ARCHITECTURE.md](ARCHITECTURE.md#what-a-result-is-bound-to-in-depth)).
- **Not a library written to deceive the audit.** A library audit
  (`--audit-kem`, `--audit-dsa` and the rest) computes its verdict in the
  process that has loaded the library, so a library written to deceive
  pq-verify can make it report a pass, in the JSON and the SARIF alike, and
  in the Action's outputs, by writing to the file the runner reads them
  from, which its environment names. What it writes to its standard output
  and error reaches the terminal or the CI log as written, workflow commands
  included: pq-verify filters what it prints, not what a library writes.
  pq-verify does not defend against that, and a container or a VM does not
  either: it protects your machine, not the verdict. Through
  `--audit-harness` the scoring runs in pq-verify's own process, apart from
  the library, which then has to answer the questions; it still runs as your
  user and can change any file you can, the report included.
  `--audit-contained` is that path with a harness of pq-verify's own, for an
  ML-KEM library, and it narrows this: the library cannot open pq-verify's
  memory, a seccomp filter stops it writing to files, starting processes and
  reaching the network, and it is asked fresh questions as well as NIST's
  ([below](#the-contained-worker)). None of that helps against the point
  above, a library that computes correctly whenever it is audited. Where a
  hostile library is the threat, audit a build you made from source you
  reviewed, or use the prompt/response path, which runs none of the vendor's
  code ([SECURITY.md](SECURITY.md#what-pq-verify-does-on-purpose)).
- **Not a file swapped during the audit and put back.** pq-verify hashes the
  library before the audit and again, by the same path, after it; if the two
  differ, the result is `CANNOT VERIFY`. Someone who can write to the file
  while the audit runs could replace it after the first hash and restore it
  before the second, and the report would name the restored file. Where that
  matters, audit the library from a read-only mount, so nothing can change it
  during the run ([SECURITY.md](SECURITY.md#what-pq-verify-does-on-purpose)).
  `--audit-contained` does not have this gap for the library itself: it runs
  a sealed in-memory copy made from the same open file that was hashed, and
  says so if the file on disk changed meanwhile. A library the loader pulls
  in with it (a libcrypto) is still hashed by its path, after the load.
- **Not every library that ran.** `artifact.loaded_objects` comes from the
  process's memory map. It holds what was not mapped when the audit began and
  is when it ends; `--audit-contained` also looks once the library is loaded.
  It leaves out, without saying so:
  - a library that was loaded and unloaded again in between;
  - a library that the process had loaded already. Except in a contained
    audit that process is Python, which often has the system's libcrypto
    loaded. A library that uses that same libcrypto is audited with it, and
    the report does not name it;
  - code that was read into memory and run from there, rather than mapped
    from a file.
- **The code path this machine took.** A library that picks its code at run
  time (liboqs's distribution build chooses AVX2 or portable code from the
  CPU's features) is audited on the path the auditing CPU selects. Another
  CPU, compiler or set of flags is another binary: the submitters' HQC AVX2
  decoder gets every block's sign right at `-O3` and wrong at GCC 13's `-O2`
  ([AUDITS.md](AUDITS.md#hqc-decoder-audit--standard-not-final-with-mutants)).
- **Not which binary answered, on the prompt/response path.** An
  implementation with no loadable entry points (an HSM, a remote service) can
  answer pq-verify's questions instead. A passing fresh response proves that
  the responder computed the standard on inputs nobody had seen. It does not
  prove which code did it, so the report says `artifact: none`
  ([README](README.md#what-a-result-is-bound-to)). Through a Crucible-protocol
  harness the harness speaks for the library, which cannot be proved across a
  process boundary ([AUDITS.md](AUDITS.md#any-language-through-crucible-protocol-harnesses)).
  pq-verify's Bouncy Castle harness names the jar it loaded, with its sha256,
  but that is the harness's word, not something pq-verify checked.
- **Only the functions a library exports.** liboqs builds HQC's code-layer
  functions and Classic McEliece's backends with hidden visibility: its HQC
  shared library cannot be audited at all, and its McEliece only through the
  KEM API. BoringSSL does not export its NTT (nor ML-DSA's), so pq-verify
  checks it against BoringSSL's own in-tree NIST vectors instead.

## The contained worker

`--audit-contained` keeps a library away from its verdict
([SECURITY.md](SECURITY.md#what-pq-verify-does-on-purpose)). What it does not
do:

- **It does not stop the library reading files.** The worker can read
  whatever your user can, and that includes NIST's expected answers, which
  this package ships. On NIST's vectors, on the edge cases and on the
  accumulated vectors (all published, or derived from published seeds), a
  pass says the answers were right, not that the library computed them. Only
  the fresh questions have answers that exist nowhere until pq-verify computes
  them, and there are few of them: 40 by default, eight in each of five
  groups (`--fresh-count`).
- **A replayed seed asks nothing new.** `--fresh-seed` reproduces an earlier
  run. The seed is on the command line and in the earlier report, where the
  worker can read it.
- **The fresh answers come from pq-verify's reference.** They need kyber-py
  (`pip install "pq-verify[full]"`). Without it no fresh question is asked.
  The verdict covers NIST's vectors and the edge cases, which still ran; the
  scope names the fresh questions as not asked, and the run is degraded: the
  integrity report names kyber-py and the questions it skipped. Every
  question such a run asks is published, NIST's vectors and the edge cases
  alike, so a library that looks all of them up can pass it.
- **It is not a sandbox.** The filter is a list of system calls pq-verify
  knows to be dangerous. A call that is not on it is allowed, and nothing
  shows the list is complete. There is no limit on memory or CPU, and no
  namespace: run a binary you do not trust in a container or a VM.
- **Its `bounds` stage is the worker's word, so the library's.** The worker
  puts 64 guard bytes on each side of every buffer it hands the library and
  checks them after each call, in the library's own process. A library that
  writes past a buffer and puts the guard bytes back passes the stage, and
  a library can write on the pipe the worker replies on, as if it were the
  worker. The stage catches a library's mistakes, not a library hiding
  them. What the library cannot reach is on pq-verify's side: the filter,
  which the kernel enforces; the containment pq-verify confirms from /proc
  before the library is mapped; and the scoring of every answer, in
  pq-verify's own process.
- **A crash's core dump is the system's.** The worker's core-dump limit is
  zero, soft and hard, and without capabilities the library cannot raise
  it, so the kernel writes no core file. Where the system hands core dumps
  to a program instead (a `core_pattern` that starts with `|`), the kernel
  sends that program the worker's memory whatever the limit, and what it
  keeps is its own policy. That memory holds the library, the questions
  pq-verify asked and the library's answers; the worker's environment is
  only `PATH` and `LC_ALL`. Making the worker non-dumpable would not close
  this: the library can make it dumpable again, and without
  `CAP_SYS_PTRACE` pq-verify could not read the memory map of a worker that
  is not, which it confirms containment from.
- **A library that hides the worker's memory map is not verified.** The
  filter lets a library make the worker non-dumpable
  (`prctl(PR_SET_DUMPABLE, 0)`), as one that guards its secrets might. Without
  `CAP_SYS_PTRACE` pq-verify can then no longer read from `/proc` which files
  the worker has mapped, and the result is `CANNOT VERIFY`, not a finding.
- **A filter kill is a finding about the library, not a proof of malice.** A
  library that opens a log file for writing, or a socket to the kernel's
  crypto API, is stopped and reported like any other. Whether that behaviour
  belongs in your product is yours to judge; pq-verify reports that it
  happened, and cannot say which call it was.
- **ML-KEM only, x86-64 Linux only.** The worker serves the derandomised
  ML-KEM entry points `--audit-kem` binds. There is no contained path yet for
  ML-DSA, SLH-DSA or the other schemes, and none for `--constant-time`. The
  worker's source has the AArch64 system calls, but nothing has run it there,
  so pq-verify does not start it there: `CANNOT VERIFY`.
- **The library must load on its own.** The worker starts with an environment
  of its own (no `LD_LIBRARY_PATH`, no `LD_PRELOAD`) and loads the library
  from memory, so a dependency found only through `LD_LIBRARY_PATH`, or
  relative to the library's own directory (`$ORIGIN`), is not found:
  `CANNOT VERIFY`, with the loader's message.
- **Processes are attributed by where they hang.** While a contained audit
  runs, pq-verify adopts orphaned descendants, and at the end it stops every
  child it did not have before and did not start itself. A program that
  embeds pq-verify and starts children of its own on another thread during an
  audit would see them stopped. The command line starts none.
- **The worker is compiled where it runs.** A C compiler is needed at audit
  time, and the report names it and hashes the worker it built
  (`containment.worker`).

## Schemes

Covered: ML-KEM, ML-DSA and SLH-DSA (FIPS 203/204/205), LMS/HSS and
XMSS/XMSS^MT (SP 800-208), and the composition of RFC 10024 hybrid groups. On
tracks of their own, never part of a FIPS verdict: FN-DSA (FIPS 206 draft),
Classic McEliece (not a FIPS standard) and HQC's code layer (standard not
final).

**Not covered:** FrodoKEM, NTRU and NTRU Prime, BIKE, isogeny-based schemes
such as SQIsign, NIST's additional signature candidates (MAYO, UOV, CROSS,
HAWK and the rest), and the classical half of a hybrid beyond the checks
[HYBRID.md](HYBRID.md) lists. A parameter set pq-verify does not know is
refused on the command line (`unknown parameter set`, exit status 2). That
is "not covered", not `CANNOT VERIFY`: no report is written, and nothing
about the library is claimed.

## Within a covered scheme

- **One form of each operation.** A library often has key generation,
  encapsulation or signing twice: a function that takes the randomness as an
  argument, and the one applications call, which draws it. NIST's answers
  need the first. `--audit-kem` and `--audit-contained` call
  `keypair_derand`, `enc_derand` and `dec`, never `keypair()` and `enc()`.
  `--audit-dsa` calls `keypair()` and `signature()` through liboqs's API and
  in a build linked with pq-verify's randomness harness; in any other,
  `keypair_internal` and `signature_internal`, where it has them. The report
  names what was called (`symbols`, and `via` for ML-DSA). A fault only in
  the form that was not called goes unseen, and so does any fault in the
  random generator behind it.
- **Randomness of its own.** If a library (ML-DSA, and for SLH-DSA a liboqs
  that does not export its randomness hook) or a harness gives no way to hand
  it the randomness, NIST's answers do not apply to what it makes. Its own
  Decaps or Verify has to accept that instead (`roundTrip`): 25 key pairs (37
  for SLH-DSA), with a ciphertext or a signature each. That shows they are
  valid and that no key pair came twice. An ML-DSA harness has to sign with a
  key pair of NIST's as well.
  - It does not show that the randomness is good, or that keys are made as
    FIPS 203 or 204 says: an ML-DSA library whose secret vectors are all zero
    passes, and so does one that counts where it should draw randomness.
  - For ML-DSA, Verify has to accept NIST's own signatures too
    (`sigGenVerify`), which shows most of what signer and verifier get wrong
    alike.
  - For SLH-DSA, liboqs's internal verifier, which takes FIPS 205's encoded
    message M′ from pq-verify, has to accept the signature too. If the
    library does not export `slh_verify_internal` either, a pre-hash function
    or an empty context that signer and verifier get wrong alike goes unseen,
    unless NIST has a valid signature for it: for each parameter set it has
    one for two of the twelve pre-hash functions, and for an empty context in
    three of the twelve sets.
- **Long messages.** NIST's messages for ML-DSA and SLH-DSA are of 8,192 bytes
  at most. The round trips, for a library that draws its own randomness or
  keeps ML-DSA keys as seeds, reach 13,824. Through an ML-DSA function that
  takes no context, NIST has only two valid signatures for each parameter set,
  on messages of at most 6,393 (ML-DSA-44), 3,702 (ML-DSA-65) and 3,328 bytes
  (ML-DSA-87). A fault that starts at longer messages goes unseen.
- **ML-KEM keys kept as seeds.** A library may keep a decapsulation key as its
  seed d ‖ z, and refuse an expanded one. NIST's decapsulation vectors hold
  expanded keys only, so through a harness (`--audit-harness`) none of NIST's
  answers checks the Decaps of such a library. Wycheproof's for seeds do
  (`decapsSeed`): 160 to 162 shared secrets per parameter set, 29 to 31 of
  them by implicit rejection. `--audit-kem` and `--audit-contained` hand every
  library expanded keys, and report findings for a correct one that takes only
  seeds.
  - If KeyGen ignores the seed it is sent, it could give back 64 bytes by which
    Decaps looks the key up. If its Decaps takes seeds as well, that is not
    found.
- **ML-DSA keys kept as seeds.** A library may keep a signing key as the 32
  bytes that KeyGen expands, and refuse an expanded one. NIST's signing
  vectors hold expanded keys only, so through a harness (`--audit-harness`)
  none of NIST's signatures checks the Sign of such a library. Wycheproof's
  for seeds do (`sigGenSeed`): 71 to 84 signatures per parameter set, byte for
  byte if the library takes the `rnd` it is sent. If it draws its own, what it
  signs with each of those seeds has to verify under the public key published
  for that seed, and its own Verify is the judge.
  - Those messages are of 64 bytes at most, and no case is a pre-hash one.
    What the library signs beyond them is checked by its own Verify alone
    (`roundTrip`, `preHashVerify`), which has to accept NIST's signatures
    (`sigGenVerify`).
  - If KeyGen ignores the seed it is sent, it could give back 32 bytes by which
    Sign looks the key up. If its Sign takes seeds as well, that is not found.
  - `--audit-dsa` has no such stage. It reports findings for a correct library
    that takes only seeds, unless the library draws its own randomness. Then no
    published answer checks its keys: one that expands a seed wrongly, in
    KeyGen and Sign alike, is not found.
- **FN-DSA (draft).** Verification is checked against pinned vectors and
  malformed inputs. A library's signatures are checked for validity under
  pq-verify's verifier, with no nonce reused, not byte for byte: signing is
  randomised. Framing (headers, padding, context strings) follows Falcon
  round 3 and may change in the final standard.
  - **Emulated floating point (`fpr_*`).** Where a library exports Falcon's
    emulation of binary64 (PQClean's clean build and the reference built with
    `FALCON_FPEMU` do), `fpr_scaled`, `fpr_add`, `fpr_mul`, `fpr_div` and
    `fpr_sqrt` are held to exact rounding to nearest, ties to even, and
    `fpr_expm_p63` to the reference's ApproxExp bit for bit, on about 19,000
    inputs from a seed recorded in the report. That is a test, not a proof: a
    defect confined to inputs that are not drawn passes. Not checked:
    - the sign of a zero result (either is accepted: Falcon's emulation does
      not promise IEEE's rule);
    - the primitives Falcon inlines (`fpr_of`, `fpr_rint`, `fpr_floor`,
      `fpr_trunc`, `fpr_sub`, `fpr_inv`, `fpr_lt` and the rest): they cannot
      be called on their own;
    - a build on the CPU's floating point (PQClean's AVX2 and AArch64
      Falcon, liboqs on a CPU with AVX2), or one that hides the symbols: the
      stages are not applicable, and say so;
    - inputs outside Falcon's own domain: subnormals, infinities, NaNs.
  - **The sampler, through its signatures.** 1,000 signatures under one
    of the library's keys are tested for centring, symmetry, variance σ²
    (over all the coefficients together), the shape of their covariance
    (at each point of the FFT), the distribution of their coefficients
    (|s1| and |s2| each against the discrete Gaussian of their own
    variance), the variance of log|x/y| over neighbouring nonzero
    coefficients (against its exact value for the discrete Gaussian) and
    SAGA's chi-square of the signed coefficients, each to 6 standard
    deviations. It tests what the signatures show, not the sampler inside
    them:
    - a defect inside the sampler that the signing basis averages away
      passes. Each coefficient of a signature is a weighted sum of 2n of
      the sampler's draws, near Gaussian whatever their own shape: a base
      sampler with one row of its table zeroed, so that every value above
      6 comes out one less (about one draw in 4,000), passes every test,
      the distribution's included (measured);
    - so does a covariance off only at particular coefficients, which the
      FFT averages across its points, and correlation between different
      points of the FFT;
    - so does a smaller bias than 1,000 signatures resolve: a sign bit
      within about one point of 1/2, a σ within about half a percent,
      the conditioning coefficient of `ffSampling` 0.1% off, a signer that
      redraws whenever a coefficient passes a bound beyond about 3.7σ
      (3.9σ for FN-DSA-1024);
    - so does one that shows only under other keys, after more signatures,
      or for particular messages;
    - a sampler so wrong that nearly every signature fails the norm bound
      is seen only through the time limit: signing stalls, and after an
      hour (`--audit-timeout`) the audit says CANNOT VERIFY, that the
      library may hang on an input, without naming the sampler and with
      no stage's result. A sampler with its rejection step removed, and
      one whose conditioning coefficient was 10% off, did not finish
      1,000 signatures in 240 s and 400 s, where a correct build takes
      about 9 s (measured);
    - the log-ratio test has caught no planted signer the other tests
      miss: what moves it, mass moved at the small values, is hard for a
      valid signature to carry (the basis averages a sampler's faults, and
      a change to s2 alone breaks the signature), so it guards against a
      rule that redraws finished signatures on their small coefficients,
      which no library is known to have;
    - a correct library fails it about 3.6 times in 10^8 audits of
      FN-DSA-512 and 2.2 times in 10^8 of FN-DSA-1024, mostly on the
      centring and covariance tests, whose chi-squares have a heavier tail
      than a normal one.
  - **Not checked at all:** the FFT, `ffSampling` as such, and timing.
- **Classic McEliece.** Encapsulation's error vectors are checked for
  weight, validity and repetition, not for their distribution. A pass says
  the library computes the scheme exactly, not that the scheme or a
  parameter set is secure ([README](docs/SCHEMES.md#not-a-fips-standard-classic-mceliece)).
- **HQC.** The code layer only: the Reed–Solomon and Reed–Muller encoders and
  decoders. Not the KEM around it (key generation, encryption, sampling,
  hashing), and not constant time. Its rm-symmetry stage certifies that the
  inner decoder commutes with the code's symmetries, not that it is right: it
  skips ties and cannot see a defect that is itself symmetric, which the
  exact rm-decode stage catches. The KEM's formats are not settled: HQC-1's
  secret key is 2,305 bytes in the 2023 submission PQClean carries, 2,321 in
  v5.0.0 (August 2025) and 32, a seed, on the unreleased next-release branch.
- **Sampled and budgeted checks.** Where a check is sampled (xmss-reference's
  signing) or over a hash budget (larger LMS and XMSS trees), what did not
  run is reported as not run, never as passed, and `scope.complete` is
  false. A `VERIFIED` with an incomplete scope means every check that ran
  passed.
- **Vectors from another source** (`--vector-dir`, `--live`). The pinned
  bundle is the measure of what NIST publishes. In `--audit-kem`,
  `--audit-dsa` and `--audit-slhdsa`, a stage the bundle has vectors for,
  which the library has an entry point for, and which the vectors read do
  not reach, fails as not run (`PQV000`); a run whose only failures are of
  that kind is CANNOT VERIFY. `--verify-response` is INCOMPLETE when its
  prompt lacked a group the bundle has for the set. The ACVP suites list
  each group of the bundle that did not run from the source and mark the
  run degraded, so `--require-full-coverage` fails it. A test the source
  holds and a suite cannot run (an ML-KEM decapsulation test without a key,
  a function or an SLH-DSA parameter set it has no reference for) leaves
  that suite not verified, CANNOT VERIFY if nothing failed. The rule counts
  stages and groups, not cases: a source with one case of a group the
  bundle has 25 of reaches that group. Such a source's answers are taken as
  given: pq-verify checks a library or a response against them, not them
  against NIST, so a directory with a wrong answer can fail a correct
  implementation or pass a wrong one. Every other task, fresh questions
  (`--fresh-key`) among them, reads only pq-verify's pinned data, or no
  vectors at all, and refuses both flags.

## Side channels

pq-verify compares values. It measures nothing physical: no timing, power,
electromagnetic or microarchitectural behaviour
([README](README.md#side-channels-are-not-measured)).

`--constant-time` is the exception, and it covers:

| Audit | Checked under Valgrind memcheck | Not checked |
|---|---|---|
| `--audit-kem` (ML-KEM) | Encaps and Decaps: secret-dependent branches and memory addresses; on x86-64 with gdb installed, the operands of every integer division the library executes while secrets are live (`PQV013`) | key generation (the public matrix seed is derived from the secret seed) |
| `--audit-dsa` (ML-DSA) | key generation and signing, in a build with the library's own declassifications compiled in and pq-verify's shim in front of them; every declassification is judged by the site table for that implementation ([CONSTANT-TIME.md](CONSTANT-TIME.md)) | any other build, which is CANNOT VERIFY: Sign branches on secret-derived values by design. Today only mldsa-native's portable C backend has a site table |
| `--audit-mceliece` (Classic McEliece) | Encaps and Decaps, the same way | key generation (its retries are declassified by design); inside the error-vector sampler, reports are listed, not judged |
| `--audit-fndsa` (FN-DSA, draft track) | signing, with the secret key and the signer's randomness secret. Each branch is matched by its function and source line against the sites Falcon's signer takes by design (the sampler's rejection, BerExp's lazy comparison, the norm bound, the encoder, the key's validity checks), which are listed, not judged; any other branch, and any secret memory address, fails | key generation (it rejects candidate keys by design). A build without debug information, or whose source is not where that information says, is CANNOT VERIFY, as is a secret operand memcheck needs public that is neither a branch nor an address (clang's vectorised rounding shifts by a secret count). Floating-point instructions' timing, where the library computes on the CPU's doubles (liboqs's AVX2 Falcon) |

Not covered by it at all: SLH-DSA, LMS/HSS, XMSS, HQC and the hybrid
groups. Within its scope memcheck cannot see instruction timing, KyberSlash's
secret division. For ML-KEM on x86-64, with gdb and vgdb installed, the
secret-division check (`PQV013`) reads memcheck's shadow bits for the dividend
and divisor of each integer division the library executes while secrets are
live. It sees only divisions that run in the audit, the first 1,024
executions of each, and only division instructions in the library's own code,
not a call into a shared library's division routine. It has memcheck's
precision: an operand memcheck cannot prove public is reported. It does not
measure latency, which depends on the processor. Everywhere else (ML-DSA,
Classic McEliece, FN-DSA, other architectures, or without gdb) the library's
integer divisions are listed for a reviewer instead, on x86, ARM and RISC-V;
an ML-KEM report says why the check did not run. Those reachable from the
secret-input entry points are marked by call-graph reachability, the
note-level rule `PQV012`: a review pointer and not a timing verdict, whose
"not reached" is a lower bound because calls and jumps through a pointer, or
into code that is not one named function, are not resolved, and which is not
computed for a library without its symbol table (stripped). A jump CET marks
`notrack` is taken for a switch's jump table, so a tail call through a function
pointer declared `nocf_check` goes unseen. Nor does memcheck see the values a
computation produces (Berzati et al.'s
template attack on ML-DSA's signing-time values,
[CONSTANT-TIME.md](CONSTANT-TIME.md#5-scope)) or anything below the
instruction level. It sees only the memory accesses Valgrind translates:
every run commits each instruction's result, so a secret-indexed load whose
value is discarded is still seen, but prefetch instructions are not
translated, so a secret-indexed prefetch is not. It checks the one binary
and code path described above
([AUDITS.md](AUDITS.md#constant-time---constant-time)).

`--leakage` is not a measurement: it computes, from the NTT's structure,
which layers would expose the secret if observed, as an input to masking
design.

Fault injection and masked implementations are not checked. pq-verify does
not simulate faults (an instruction skipped, a glitched comparison, a flipped
bit) or check what a library does under one, so it says nothing about the
fault resistance of an implicit-rejection comparison or of a signature's norm
check. Nor does it check masked or otherwise side-channel-protected
implementations: their functional equivalence and probing security need such
an implementation to test, and tools built for it. The allocation `--leakage`
prints is a design input, not a check of any implementation.

## Parameter security

`pqverify_params` is not a cryptanalysis.

- **ML-KEM's three sets** report the lattice-estimator's primal-uSVP result
  (Albrecht et al.), pinned in `pq_verify/core.py`: β = 406, 630 and 864,
  118.6, 183.9 and 252.3 core-SVP bits classical. Only primal uSVP: not
  dual, dual-hybrid, Arora–Ge, BKW or any later attack. The values are a
  snapshot, with no lattice-estimator commit recorded, and change only by a
  deliberate edit; a newer estimator or a new attack does not reach them.
- **Custom parameters** go through a simplified primal-uSVP and primal-hybrid
  formula, calibrated on Kyber-512 (β = 406) and a sparse-secret set
  (hw = 40, β = 328). Elsewhere it is close, not exact: on ML-KEM-768's and
  ML-KEM-1024's parameters it gives β = 624 and 874, against the
  lattice-estimator's 630 and 864.
- **MEETS / BELOW** compares core-SVP bits with fixed thresholds (118, 183,
  252). NIST defines its levels by comparison with key search on AES and
  collision search on SHA; core-SVP is a convention for approximating that,
  not the definition.
- No estimate exists for ML-DSA, SLH-DSA, the hash-based schemes, FN-DSA,
  Classic McEliece or HQC.

More generally, no hardness assumption is verified: Module-LWE and
Module-SIS, the security of SHA-2, SHA-3 and SHAKE, and the decoding problems
under Classic McEliece and HQC are taken as given. A pass means the library
computes the standard; whether the standard is secure is outside pq-verify.

## Verdicts

A result is one of `VERIFIED`, `FINDINGS PRESENT`, `CANNOT VERIFY` or (on the
prompt/response path) `INCOMPLETE`. There is no approximate class: no
"verified within ε" and no confidence level. Every conformance check is
exact on the inputs it ran, and says nothing about inputs it did not run;
the one approximate figure, the parameter estimate above, is not a verdict. Random and
accumulated vectors widen the inputs; they do not turn a test into a bound.

Nine audits take their verdict from one rule (`pq_verify/verdict.py`):
`--audit-kem`, `--audit-dsa`, `--audit-slhdsa`, `--audit-fndsa`,
`--audit-mceliece`, `--audit-hqc`, `--audit-hbs`, `--audit-harness` and
`--audit-contained`. Each stage an audit requires is a pass, a fail, could not
be checked, not run, or not applicable; `VERIFIED` needs a pass and nothing
but passes and stages that do not apply; any fail is `FINDINGS PRESENT`;
anything else is `CANNOT VERIFY`. A report whose own counts or findings
disagree with its stages' outcomes is `CANNOT VERIFY`, saying so. The tests
check the rule on every combination of outcomes over up to five stages. That
validates the rule; it does not prove that an audit reports each stage's
outcome correctly.

Each audit names the stages it requires, so one in which a stage never ran is
not `VERIFIED`, and the tests take each stage away in turn. The rule does not
see:

- **A stage that ran only in part.** It works on stages, not cases: one that
  ran some of its cases, and passed them, is a pass. The report has the number
  (`stages`). If some of a stage's cases do not apply to the library, the
  others must have run. There is one exception. In an ML-DSA, SLH-DSA or
  harness audit, a stage of NIST's vectors reads as not applicable when none of
  its cases ran and one did not apply, whatever became of the others.
- **A check known only by what it finds.** If one of these did not run, the
  rule cannot tell: writes outside a buffer (`--audit-kem`, `--audit-dsa` and
  `--audit-slhdsa` report the number of calls checked), what an ML-DSA library
  draws from its random generator, and the secret-division check (`PQV013`; an
  ML-KEM report says why it did not run).

The scan and `--audit-so`, the source audit, `--verify-response`,
`--verify-hybrid` and pq-verify's checks of its own references have not moved
to this rule. The test suite lists every report still to move, and each moves
when its own fault tests are written.

## Proofs and tests

Two files carry proofs that hold for every input, checked by Coq with
`pq-verify --proofs` (each theorem must be closed under the global context,
with no axiom and nothing admitted):

| File | Proves |
|---|---|
| `pq_verify/coq/NTT.v` | the FIPS 203 and FIPS 204 forward NTTs equal the Chinese-remainder map they are defined to compute |
| `pq_verify/coq/Reduce.v` | `montgomery_reduce` (ML-KEM and ML-DSA), `barrett_reduce` and `reduce32` are congruent to their input and within bound for every input in range, with no intermediate overflowing its C type |

These are proofs about the algorithms as written in Coq, not about any
vendor's compiled code. CI checks them with Coq 8.18.0, the version Ubuntu
24.04 packages, and fails if that version changes; no other version is tested,
and a newer Coq or Rocq may need changes to the proof scripts.

`--audit-source` proves something about a library's own C source, by CBMC,
in C's semantics as CBMC models them. For ML-KEM: that four of its
functions have no undefined behaviour on any input FIPS 203 allows them, and
that its NTT and NTT-domain multiplication never overflow an int16
coefficient. For ML-DSA: that six of its functions have no undefined
behaviour on any input FIPS 204 gives them, and that its NTTs and NTT-domain
multiplication never overflow an int32 coefficient. It tests the reductions,
the zeta tables and ML-DSA's rounding on every input, as compiled. It does
not prove that an NTT computes the standard's transform, it covers no other
function, and it does not check strict aliasing
([SOURCE-AUDIT.md](SOURCE-AUDIT.md)).

Everything else is tested, not proved: every other vendor audit; the inverse NTTs; pq-verify's own SLH-DSA, LMS/HSS, XMSS, FN-DSA,
Classic McEliece and HQC references; and all hashing, sampling, encoding and
the FO transform. Each tested reference is held to at least one independent
source (NIST's ACVP vectors, the submitters' KATs, their decoders' answers).
A pass is two implementations agreeing on those inputs. A defect shared by
pq-verify's reference and the source it is pinned to would not show.

## Outside the code

- **Not a certificate.** Results are evidence toward FIPS 140-3 / CMVP and
  CNSA 2.0 readiness. A CMVP certificate is issued by NIST and the Canadian
  Centre for Cyber Security, after an accredited laboratory has tested the
  module.
- **Randomness.** pq-verify supplies or controls the randomness it audits
  with. Beyond refusing repeats (a reused FN-DSA nonce or McEliece error
  vector is a finding), it does not assess a library's own random number
  generator or entropy source.
- **Memory safety and the surrounding code.** The ML-KEM, ML-DSA, SLH-DSA
  and HQC audits give every buffer they pass the library 64 guard bytes on
  each side and check them after every call; a write into them fails the
  `bounds` stage. A write that skips past the guard bytes or lands elsewhere,
  a read out of bounds and a use of freed memory are not caught: run the
  library under AddressSanitizer or Valgrind for those. None of this is
  fuzzing or a review of the rest of the implementation: a passing NTT audit
  says the transform is correct, not that the library is free of defects
  elsewhere.
- **Secrets left in memory.** pq-verify does not check whether a library
  wipes its secrets after use. A secret key, seed or secret intermediate left
  on the stack, in freed memory, or in a workspace kept for the key's
  lifetime is not detected: a library that keeps a copy of the message
  Decaps decrypts is still VERIFIED. FIPS 140-3's zeroisation requirements
  belong to module validation, which pq-verify does not do.
- **The self-suite.** Of its 160 checks, 54 verify post-quantum cryptography
  directly. The rest check the harness, or are classical and research
  engines, and are never counted as post-quantum evidence
  ([ARCHITECTURE.md](ARCHITECTURE.md#engines-and-where-they-are-heading)).
  The research track's DQBF stage decides XOR matrices, and matrices with
  clauses whose expansion has at most 2¹⁸ variables and clauses; a larger
  one is CANNOT VERIFY unless its XOR constraints alone refute it
  ([DQBF.md](docs/DQBF.md)). Its curve checks count points with certificates
  ([ECC.md](docs/ECC.md)): a general curve (j ≠ 0, 1728) from 2⁶⁴ to 2³²⁰ is
  counted by Schoof–Elkies–Atkin ([SEA.md](docs/SEA.md)), in minutes near the top
  of that range, and above 2³²⁰ it is CANNOT VERIFY unless its order is
  published.
