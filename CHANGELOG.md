# Changelog

All notable changes to pq-verify. This project follows [semantic
versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- **Two more tests of FN-DSA signatures' statistics** (`--audit-fndsa`'s
  sampler stage, `pq_verify/fndsa_stats.py`). `logratio` holds the variance
  of log|x/y| over neighbouring nonzero coefficients to its value for the
  discrete Gaussian, from the second-order Mellin–zeta form
  (`logratio_reference()`, 1.2e-13 from the exact sum at FN-DSA-512's σ); it
  is scale-free and sign-free, and moves when a sampler draws too many or too
  few small values. `integer` is SAGA's pooled chi-square of the signed
  coefficients against the parameter set's own σ (1,171 buckets for
  FN-DSA-512 at 1,000 signatures), which sees extra zeros. Each is held to 6
  standard deviations, like the others; `--fndsa-alpha ALPHA`
  (`sampler_alpha=` in `pqverify_audit_fndsa`, `alpha=` in
  `fndsa_stats.run`) holds the stage to a family-wise false-alarm rate
  instead, a third each to the old checks, the log-ratio and the
  chi-square: at 0.001, a correct library fails about one audit in 1,250. A correct library now fails the stage
  about 3.6 times in 10^8 audits of FN-DSA-512 (from 3.3) and 2.2 times in
  10^8 of FN-DSA-1024 (from 1.9). On PQClean's Falcon, 90 keys of 1,000
  signatures stayed within 2.7 and 2.9 on them. The stage now counts eight
  checks per parameter set: the FN-DSA vendor rows record 16/16 statistics,
  PQClean's result is 38,951/38,953 (its constant-time finding unchanged)
  and liboqs's 245/245 per row; the mutant whose σ is 2% low now fails the
  chi-square too.
- **Python 3.15** in CI's test matrix, the release workflow's and the
  package's classifiers. GitHub's build of it has no C implementation of
  decimal: 3.15 no longer makes one from its own copy of libmpdec unless told
  to. Nothing in pq-verify needs it, but the curve checks count points more
  slowly there ([docs/SEA.md](docs/SEA.md#performance)).
- **A test holds the Python versions that pq-verify names, and those it runs
  on, to the ones its suite runs on** (`tests/test_python_versions.py`): the
  classifiers, the release workflow, README.md and ARCHITECTURE.md, and the
  versions that the workflows, the Action, the container image and
  SECURITY.md's container command use. The image had moved to Python 3.15,
  which the suite had never run on, with every check green.
- **A test of the unit tests of pq-verify's own verdict code**
  (`tests/test_inward_mutation.py`). It plants one small mistake at a time in
  the code between an audit's checks and its verdict, and a unit test has to
  fail on each. That code is all of `pq_verify/verdict.py` and, in
  `pq_verify/response.py`, the comparison of an answer and the scoring of an
  LMS signature. The mistakes, 457 of them: `!=` for `==`, `or` for `and`, a
  condition that always holds, a number one off, one outcome for another, only
  the first of several looked at, and so on. The unit tests there were missed
  192 of them, and the whole suite 96, eight of which would have scored a wrong
  answer as right. The tests that were lacking are in
  `tests/test_scoring_units.py`. None of them found a defect in the code.

### Changed

- **The container image is built on Python 3.15** (2.24.0's is on 3.13). The
  results are the same. Its SLH-DSA suite takes about 40 seconds instead of
  28, as long as the reference library, `slh-dsa`, has no compiled build for
  3.15.
- **Nine audits take their verdict from each stage's outcome**
  (`pq_verify/verdict.py`): `--audit-mceliece`, which has since 2.21.0, and
  now `--audit-kem`, `--audit-dsa`, `--audit-slhdsa`, `--audit-fndsa`,
  `--audit-hqc`, `--audit-hbs`, `--audit-harness` and `--audit-contained`.
  - **What could have gone unseen.** These audits compared how many checks
    passed with how many ran. A stage that never ran would have been in
    neither number, and the audit `VERIFIED`, exit 0, without it. (For
    NIST's stages in `--audit-kem`, `--audit-dsa` and `--audit-slhdsa`, a
    separate rule already failed the audit.) Nothing in the code loses a
    stage while the others pass. Each audit now names the stages it requires,
    and one that never ran makes it `CANNOT VERIFY`, exit 1, with a `PQV000`
    finding that names the stage.
  - **Cases that do not apply no longer stand in for the rest of their
    stage.** Some cases of Classic McEliece's `keyGen` and `decaps` may not
    apply to a library. If the others had never run, the whole stage counted
    as not applicable, and the audit was `VERIFIED`. Now they must have run.
  - **The reports** have a new field, `outcomes`: each stage's outcome. They
    no longer repeat the status their audit gave. They take the outcomes, and
    check their counts, their findings and that status against them; a
    disagreement is a pq-verify defect, and `CANNOT VERIFY`.
  - **The rule** also refuses a stage that has cases and is said not to apply
    or not to have run. A failing stage said not to apply was `VERIFIED`.
    `pq_verify.coverage.status`, the rule these audits used, is gone.
  - **Other results that change:**
    - `--audit-fndsa`, where pq-verify's own reference for the emulated
      arithmetic cannot be confirmed on the machine, was `VERIFIED` with
      that arithmetic not applicable. It is `CANNOT VERIFY`.
    - `--audit-fndsa --constant-time` where that check cannot be made (without
      Valgrind, say) was `FINDINGS PRESENT`. It is `CANNOT VERIFY`, as in the
      other audits, unless something else fails. Exit 1 either way.
    - `--audit-contained` for a library that its filter stopped said that its
      scope was complete, and its report did not say why the run stopped. The
      scope is partial, and a `PQV000` finding beside the filter's own says
      why.
    - `--audit-harness` and `--audit-contained`, where the audit found
      something and the run could not be ended or confirmed either, said the
      second only in a note. A `PQV000` finding beside the others now says it.
    - `--audit-contained`, if the sealed copy it ran is no longer what was
      hashed, lists no stage: what it found would be about another file. It is
      `CANNOT VERIFY`, as before.
    - `--audit-harness` and `--audit-contained` passed over a decapsulation
      vector that lacked its key, ciphertext or shared secret, and did not say
      so. They are `CANNOT VERIFY`, as `--audit-kem` is. No vector shipped with
      pq-verify lacks one.
    - `--audit-hbs` for an adapter that supports no parameter set was `CANNOT
      VERIFY` with no finding. A `PQV000` finding now says that nothing was
      checked.
    - `--audit-hbs` for a library that accepts no valid signature: malformed
      ones are made from a valid one it accepted, so it was never asked about
      them, and the report did not say so. A `PQV000` finding now does, beside
      the failures.
    - A report's `scope` could say that every case had run, beside `CANNOT
      VERIFY`: Classic McEliece's, for example, when constant time was asked
      for and could not run. It now counts as not run a check that could not
      be made and a stage that never ran.
    - `pqverify_audit_fndsa`'s `status` is `VERIFIED`, where it was `VERIFIED
      (draft)`. What the audit prints still says draft.
  - **Tests.** `tests/test_verdict_routes.py` takes away the result of every
    stage of each audit in turn, through the command line, and every case of
    each edge stage (Classic McEliece's stages in `tests/test_pqverify.py`
    and `tests/test_verdict_gates.py`). It plants each way a report can
    disagree with its audit.
  - **Still to move:** the scan and `--audit-so`, `--audit-source`, the
    prompt/response and hybrid verdicts, and pq-verify's checks of its own
    references ([LIMITS.md](LIMITS.md#verdicts)).
- **v2.24.0 has its own Zenodo deposit**,
  [10.5281/zenodo.25281379](https://doi.org/10.5281/zenodo.25281379).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.23.0's.

### Fixed

- **Four audits were `VERIFIED`, exit 0, for faulty key generation,
  encapsulation or signing that drew its own randomness.** NIST's vectors hand
  an implementation its randomness and compare what it makes of it. If it took
  none, or ignored it, those checks were not applicable, and the audits did
  not look at what it made.
  - **`--audit-dsa`**, for a library as it ships, without pq-verify's
    randomness harness. PQClean's ML-DSA-44 was `VERIFIED`, 191/191 with 293
    not applicable, and still was with a signer that covered only the first 64
    bytes of the message, or a public key that was not the secret key's. The
    report's reason was that the library had "no pure signing entry point".
  - **`--audit-slhdsa`**, for a liboqs that does not export its randomness
    hook: one linked with an export list, for example. Such a build of liboqs
    0.16.0 was `VERIFIED`, 97/97 with 96 not applicable, and still was with a
    signer that covered only the first 64 bytes of the message, or a
    `keypair()` that always returned the same key pair.
  - **`--audit-harness`**, for a harness that ignores the randomness it is
    sent, as some of Crucible's do. Such a harness was `VERIFIED` with ML-KEM
    shared secrets of zeros, or with ML-DSA signatures over part of the
    message. It was asked none of Wycheproof's and CCTV's ML-KEM edge cases
    either.
  - **`--audit-contained`**, for a library whose functions ignore the
    randomness they are given. `--audit-kem` reports findings for it.

  Now the implementation's own Decaps or Verify, which NIST's vectors do
  check, has to accept what it makes: 25 new key pairs, with a ciphertext or a
  signature each, and no key pair twice (stage `roundTrip`). For SLH-DSA there
  is one more for each of the twelve pre-hash algorithms, and liboqs's
  internal verifier, where it is exported, has to accept each signature too,
  over the message that FIPS 205 says is signed. A contained library is held
  to NIST's answers, as by `--audit-kem`. A harness is asked every ML-KEM edge
  case that does not depend on randomness it ignores. Only two different
  results for the same seed make NIST's answers not applicable to it: a
  refusal used to do so too, and in an ML-DSA harness's key generation it
  ended the audit with a traceback. LIMITS.md says what a round trip does not
  show, and which form of each operation is called.

  **Earlier reports.** Every release with these audits is affected:
  `--audit-dsa` since 2.10.0, `--audit-harness` since 2.11.0,
  `--audit-slhdsa` since 2.16.0 and `--audit-contained` since 2.18.0. An
  operation was not checked if its stage is missing from the `stages` of an
  earlier report: `keyGen` (for liboqs's SLH-DSA, `keyGenRBG`), `encaps` for
  ML-KEM, any `sigGen` stage for ML-DSA, `sigGenPure` and `sigGenPreHash` for
  SLH-DSA. Its scope said it was partial, and `--require-full-coverage` did
  not pass it. No result in AUDITS.md is one of these.
- **`--audit-harness` reported findings for a correct ML-DSA harness** that
  signs M with an empty context and draws its own `rnd`. Whether a harness
  signs M or M′ was settled by comparing its signature with NIST's, which such
  a signer never returns, so its verifier was sent the wrong one. Its verifier
  now settles it, on a valid signature of Wycheproof's.
- **`--audit-harness` reported findings for a correct ML-KEM harness** whose
  library keeps decapsulation keys as their seed d ‖ z and draws its own
  randomness, as Go's `crypto/mlkem` does through its public API. NIST's
  decapsulation vectors hold expanded keys, which such a library refuses. It
  was known by KeyGen giving back the seed it had been sent, which a library
  that draws its own never does, so every refusal counted as a failure. Every
  release with `--audit-harness` did this, 2.11.0 to 2.24.0. For ML-KEM-768
  through Go 1.26.1's public API, 2.24.0 reports 15/30; the same harness is now
  `VERIFIED`, 1,148/1,148.
  - **Now it is asked.** NIST's keys are not applicable if the library's own
    are 64 bytes, its Decaps takes a published seed, and it refuses every one
    of NIST's.
  - **It is not excused.** A new stage, `decapsSeed`, holds its Decaps to the
    shared secrets that Wycheproof publishes for seeds. Round trips alone do
    not: a library that expands seeds as FIPS 203's draft did, or derives its
    shared secret as Kyber did, agrees with itself.
- **`--audit-harness` could be `VERIFIED` with a faulty Decaps, if the library
  keeps its keys as seeds** and takes the seed it is sent, in the same
  releases. No result in AUDITS.md is one of these:
  - if Decaps took a seed of the wrong length. KeyGen was sent it first, and
    refused it.
  - if Decaps took expanded keys as well, without FIPS 203's hash check. It
    was not asked NIST's keys. It is now.
  - whatever Decaps returned, if the audit was called from Python without the
    edge cases and without the accumulated vectors. Nothing else looked at it.
    `decapsSeed` is now asked in any case. The command line always asks the
    edge cases.

  In the rows of AUDITS.md for Go, `decapsSeed` has 161 and 162 of the checks
  that `edgeValid` had. The totals are the same.
- **`--audit-harness` could be `VERIFIED` for an ML-KEM library whose own
  decapsulation keys are neither seeds nor expanded keys**, if it draws its own
  randomness, in the same releases: a seed with a byte after it, say, or with
  its expanded key after it. A Decaps that takes NIST's keys may take those
  besides, so the round trips above would not find them either. What the
  harness makes now has to be of FIPS 203's lengths. No result in AUDITS.md is
  one of these.
- **`--audit-harness` and `--audit-dsa` could be `VERIFIED` for an ML-DSA
  library whose Verify is wrong, alone or in the same way as its Sign**, if it
  could not be given all of NIST's vectors. Those for verification hold three
  valid signatures for each interface: none of the pure ones has an empty
  context, and the pre-hash ones name three of the twelve hash functions. The
  rest was left to the library's own Sign.
  - **If it takes no context**, as through Crucible's harness for CIRCL: a
    Verify that looked at the first KiB of a message only, or refused a longer
    one. With that fault planted, CIRCL's ML-DSA-65 was `VERIFIED`, 313/313.
    `--audit-harness` in 2.11.0 to 2.24.0, `--audit-dsa` in 2.22.0 to 2.24.0.
  - **If its Sign draws its own `rnd`:** a Sign and a Verify that both had the
    wrong identifier for one of nine of the twelve hash functions.
    `--audit-harness` in 2.11.0 to 2.24.0.

  Now Verify also has to accept NIST's own signatures, those of the signing
  vectors: all 90, or the two that have no context (stage `sigGenVerify`).
  Those vectors leave out the public key, so pq-verify computes it from the
  signing key. And a round trip's signature has to be refused for another
  message. CIRCL's three ML-DSA rows in AUDITS.md have two checks more, and
  pass them. How long the messages are is in LIMITS.md.
- **`--audit-harness` reported findings for a correct ML-DSA harness** whose
  library keeps signing keys as the 32-byte seed that KeyGen expands, as Go's
  `crypto/mldsa` and pyca/cryptography do. NIST's signing vectors hold expanded
  keys, which such a library refuses, and its own keys were compared with
  expanded ones. For ML-DSA-65, through a harness over the public API of Go
  1.27.5 or of cryptography 51.0.1 that signs M with an empty context, every
  release with `--audit-harness`, 2.11.0 to 2.24.0, reports 162/250. Both are
  now `VERIFIED`, 316/316.
  - **Now it is asked**, as an ML-KEM library is. NIST's keys are not
    applicable if the library's own are 32 bytes, they are the seeds it was
    sent or its Sign takes a published one, and it refuses every key of NIST's.
  - **It is not excused.** A new stage, `sigGenSeed`, holds its Sign to the
    signatures that Wycheproof publishes for seeds, whatever else the audit
    leaves out. Their messages are of 64 bytes at most. So it has the round
    trips as well, whether it draws its own randomness or not, and its Verify
    has to accept NIST's signatures.
- **`--audit-harness` could be `VERIFIED` with keys or signatures that are not
  ML-DSA's**, if the harness draws its own randomness for them, in the same
  releases. The library's own Sign and Verify take them, so the round trips
  above would not find them either. No result in AUDITS.md is one of these:
  - a signing key in a form of the library's own: 33 bytes, say, or a seed with
    its expanded key after it.
  - a key expanded from its seed as FIPS 204's draft did it, in KeyGen and Sign
    alike.
  - a public key or a signature with a byte in front.
  - from a library that keeps seeds, a Sign that takes a key of any length.

  What the harness makes now has to be of FIPS 204's lengths, and it has to
  sign with a key pair of NIST's as well: 26 signatures in `roundTrip`, where
  an ML-KEM harness has 25 key pairs. Wycheproof's three signing keys of a
  wrong length go to the Sign of a library that keeps seeds. They went to
  KeyGen, which was not asked them if it draws its own.
- **`--audit-contained` could refuse a correct library, or list the wrong
  files in a `VERIFIED` report.** It told the files its worker had mapped
  apart by inode number alone, and a number is unique in one filesystem only.
  The library runs from a sealed memory file. Those are numbered from the
  start of the machine, and system files on the disk can have low numbers
  too. Files are now told apart by device, inode number and name.
  - **A false `CANNOT VERIFY`.** If the sealed copy had the number of a file
    that the worker maps before it, the audit said that "the library was
    mapped before pq-verify asked for it". On a virtual machine that had just
    started, the 38th audit of one library had the dynamic loader's number.
  - **The wrong name and hash.** If the sealed copy had the number of a
    library that the audited one uses, `artifact.loaded_objects` could list
    that library as the sealed copy, with the audited library's sha256, and
    leave the copy out. On the same machine that was the system's libtasn1.
  - **A library left out.** If a library that the audited one uses had the
    number of a file mapped before it, the report did not list it. That takes
    two filesystems: two temporary ones, for example, or a container image's
    overlay with its layers on several.
- **`--audit-contained` was `VERIFIED`, exit 0, without saying what had run,
  if the library hid it.** A library can make the worker's memory map
  unreadable (`prctl(PR_SET_DUMPABLE, 0)`) unless pq-verify has
  `CAP_SYS_PTRACE`. The report then had no `artifact.loaded_objects`, and no
  word about it. pq-verify now looks for the sealed copy once the library is
  loaded, and again when the audit ends. If it cannot read the map, or the
  copy is not in it, the result is `CANNOT VERIFY`, exit 1, with the reason.
  Findings stand beside it. This is also what shows that the look before the
  load, which has to find the library not mapped yet, can find it at all.
- **The documents said that a report lists every shared object that ran.**
  `artifact.loaded_objects` holds those that were mapped during the audit and
  still are when it ends; a contained audit also looks once the library is
  loaded. One that was loaded and unloaded again in between is not in it. Nor
  is one that the audit's process had loaded already: except in a contained
  audit that process is Python, which often has the system's libcrypto
  loaded, and README named a libcrypto as its example of what is listed. For
  those audits the list itself has not changed. README, AGENTS.md,
  EVIDENCE.md and `vendor_audit_template.py` now say what it holds, and
  LIMITS.md what it leaves out.

## [2.24.0] — 2026-12-16

A release about what pq-verify checks against and where its results land.
NIST regenerated its ML-KEM, ML-DSA and SLH-DSA sample vectors, and the
bundle now pins them (ACVP-Server `c719d09`): the counts are unchanged, but
the `--emit-prompt` ID of every ML-KEM, ML-DSA and SLH-DSA parameter set
changes, so re-issue an outstanding prompt before verifying a response.
Scheme-conformance findings have a rule of their own, `PQV016`, so code
scanning closes those alerts under `PQV001` and opens them again under
`PQV016`. The Action can run the constant-time check (`constant-time:
true`), and from this release each release is also a container image on
GitHub's registry, built from the release's attested wheel. The re-pinning
doctor dates a NIST change by NIST's own commit, so an update can now be
re-pinned, and the vector watcher no longer pushes. LIMITS.md now says that
pq-verify does not check whether a library wipes its secrets.

### Changed

- **v2.23.0 has its own Zenodo deposit**,
  [10.5281/zenodo.25073836](https://doi.org/10.5281/zenodo.25073836).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.22.0's.
- **The vector watcher commits nothing.** It still opens an issue when NIST
  changes a vector file, or comments on the one already open, but it no
  longer pushes, keeps no token in its checkout, and its job can only read
  the repository. Its record of NIST, `tools/vector_state`, moves with each
  re-pin instead (below).
- **`tools/doctor.py --commit FILE=SHA@DATE`** gives the date of a file's NIST
  commit, as `git log --format=%cs` prints it, where the GitHub API is
  unreachable. Given without the date, the commit names the file's
  provenance but does not date the change.
- **Pinned NIST vectors re-cut to NIST's release v1.1.0.44 (`c719d09`,
  2026-12-01).** NIST regenerated its ML-KEM, ML-DSA and SLH-DSA sample
  files: every test's inputs are new, and its expected results with them,
  while the test groups, test IDs, counts and the number of valid and
  invalid cases are unchanged. Its commit gives no reason. The LMS files did
  not change.

  | Files | Was | Now |
  |---|---|---|
  | `ML-KEM-keyGen-FIPS203` (3) | `15c0f3d` | `c719d09` |
  | `ML-KEM-encapDecap-FIPS203` (3) | `ad33b3d` | `c719d09` |
  | `ML-DSA-keyGen-FIPS204`, `ML-DSA-sigGen-FIPS204` (2 each) | `2972def` | `c719d09` |
  | `ML-DSA-sigVer-FIPS204` (2) | `a7f283c` | `c719d09` |
  | `SLH-DSA-keyGen`, `-sigGen`, `-sigVer-FIPS205` (2 each) | `112690e` | `c719d09` |

  ML-KEM's decapsulation tests in `internalProjection.json` gained a
  `testPassed` field; pq-verify checks decapsulation by its shared secret and
  does not read it. `tools/doctor.py --candidate --apply` re-pinned the 18
  files with nothing blocked: every suite passed the candidate in full, the
  SLH-DSA sigGen re-check included, and the watcher's record
  (`tools/vector_state`) moved with them. The GitHub API was not reachable,
  so each file's commit and date came from NIST's git history through
  `--commit`. Counts are unchanged: ML-KEM 240/240, ML-DSA 615/615, SLH-DSA
  1248/1248 (keyGen, sigGen and sigVer), LMS 87/87, offline.

  Which stages catch a fault can move with the vectors. A library that
  verifies SHA2-384 pre-hash signatures as SHA2-256 now also fails NIST's
  SLH-DSA-SHA2-128f verification stage (`sigVerPreHash`): the new file holds
  a valid SHA2-384 case for that set, where the old one held none. The audit
  caught it before as well, through its own pre-hash round trip. The other
  way, slhdsa-c's vendor mutant "HashSLH-DSA writes SHA-384's OID for
  SHA-256" no longer fails that stage: the new file's one SHA2-256 case for
  SLH-DSA-SHA2-128f is an invalid signature, which the mutant rejects too.
  NIST's signing vectors still catch it (`sigGenPreHash`, 22/24), so the
  audit still fails it; `tools/vendor_audits.json` now records that stage
  alone. The Crucible harness record for CIRCL moves too: its harness signs
  M with an empty context, so only NIST's pure, empty-context ML-DSA cases
  can be put to it, and the new files hold a different number of them.
  ML-DSA-44 now has 2 signing and 2 verification cases (3 and 1 before),
  and ML-DSA-87 2 signing cases (3 before: 335/335, 220 not applicable).
  CIRCL stays VERIFIED; `tools/harness_audits.json` and AUDITS.md record the
  new counts.

  **ML-KEM, ML-DSA and SLH-DSA prompt IDs change** (LMS's do not). A prompt
  from `--emit-prompt` under 2.23.0 for those sets was generated from the
  old questions. Re-issue it before verifying a response; 2.23.0 still
  reproduces the old results.
- **Scheme conformance has a rule of its own: `PQV016`,
  SchemeConformanceFailure, at error level.** A library whose output or
  verdict differed from the pinned vectors or its standard was filed under
  `PQV001`, NttMismatch, by six report builders, so a KEM that accepted an
  invalid key read as an NTT defect. They file `PQV016` now:
  - `--audit-kem`: NIST's stages, the Wycheproof/CCTV edge cases, the
    accumulated vectors, the key checks and the bounds stage;
  - `--audit-fndsa`, `--audit-mceliece` and `--audit-hqc`: their stages;
  - `--audit-slhdsa`: its stages and its bounds stage;
  - harness and contained audits: every stage but containment, which stays
    `PQV011`.

  The harness audit does not tell ML-DSA from other schemes, so an ML-DSA
  harness's stages are `PQV016` too. Filing them under `PQV008`, as
  `--audit-dsa` does, is deferred. `PQV001` is the NTT's own rule again: its
  twiddles, its output and the CP round trips.

  A clean run's SARIF declares no rules. It used to declare `PQV001`, which
  nothing had filed. The fingerprint stays `pqVerifyFinding/v2`, and it
  hashes the rule. So in code scanning, existing `PQV001`
  scheme-conformance alerts will close and reopen as `PQV016`, while
  `PQV001` NTT, twiddle and CP alerts keep their fingerprints.
- **LIMITS.md says pq-verify does not check whether a library wipes its
  secrets after use.** A secret key, seed or secret intermediate left in
  memory is not detected, and FIPS 140-3's zeroisation requirements belong to
  module validation. `tests/test_limits_secrets.py` holds the line to the
  code: a test build of the reference ML-KEM that keeps a copy of the message
  Decaps decrypts is still VERIFIED by `--audit-kem`.

### Added

- **The Action runs pq-verify's constant-time check: `constant-time: true`.**
  The command line has had `--constant-time` for `--audit-kem`, `--audit-dsa`,
  `--audit-fndsa` and `--audit-mceliece`, but the Action had no input for it,
  so a workflow that used the Action could not run the check. With
  `audit: kem`, `dsa` or `fndsa`, `constant-time: true` adds `--constant-time`
  to the audit, and the toolchain step installs valgrind and gdb with apt. The
  step's exit status stays pq-verify's: a finding of the check fails it, and
  so does a check that could not run (`PQV015`); either goes to code scanning
  in the audit's SARIF. Any value but `true` or `false`, or `true` with another
  audit or none, is refused with exit 2 before anything runs: the check would
  have been left out of a run that could still publish `verified=true`.
  Releases up to v2.23.0 do not have the input. The Action's self-test runs
  it on mlkem-native's ML-KEM-768, which must verify with both constant-time
  stages run and its SARIF in code scanning.

- **A container image, built from the release's wheel.** `Dockerfile` installs
  the wheel a release ships, with its `[full]` extras at the versions
  `constraints-reference.txt` pins, on the official Python slim image pinned
  by digest, and runs `pq-verify` as a user that is not root; `.dockerignore`
  keeps the build context to the wheel and that file. A new job in
  `release.yml`, after the build job, checks the `dist` artifact against
  `SHA256SUMS.txt` and verifies the wheel's attestation (SLSA provenance
  signed by `release.yml`, for the released commit, on a runner GitHub hosts),
  since the checksums come in the artifact with the wheel. It then builds the
  image from it, pushes it to `ghcr.io/bigdsanalyst/pq-verify:<version>` and
  attests its build provenance. Dependabot proposes new digests for the base
  image. Pull requests build it and run it, through the NIST suites with no
  network, and push nothing (`oci-image.yml`). This release is the first with
  an image.

### Fixed

- **The doctor could never let a NIST update be re-pinned.** Its `stable`
  check dated a change only by the watcher's first sighting of it, which the
  watcher recorded by pushing to main. Main takes changes only through pull
  requests: every push was refused (GH013), and the refusal was printed as
  "push skipped" in a run that passed, as in the run of 2026-12-07 that
  opened #140. No sighting was ever recorded, so every change stayed "never
  seen by the watcher" however long NIST had held it, and `--apply` refused
  it for good. A change is now dated by the NIST commit that made it, or by
  the watcher's first sighting where that is later, since the bytes cannot
  have been published before either. The check names the day a change will
  have held for 14 days, and a change nothing dates is not stable.
- **After a re-pin, the offline doctor reported that NIST had changed every
  file the re-pin took.** It compares the bundle with the watcher's record of
  NIST, which the re-pin left behind. `--apply` now writes that record for
  each file it pins, as the watcher would: the file's fingerprint and a
  sighting dated that day. A record file that does not parse refuses
  `--apply`, with nothing written. The offline check now says how old the
  record is, as of its oldest sighting, where it said the bundle matched
  "what the watcher last saw at NIST".
- **A `--commit` the doctor could not read** ended in a traceback (one
  without `=`) or went into `MANIFEST.json` as given, though a `nist_commit`
  there must be 7 to 40 hex digits. It is now refused, with exit status 2,
  before anything runs.
- **Two places named `--fresh`, which pq-verify does not have.** A prompt of
  NIST's published questions (`--emit-prompt` without `--fresh-key`) said in
  its `scope` "Use --fresh for an audit", and `pq_verify/fresh.py`'s
  docstring showed `--emit-prompt ML-DSA-65 --fresh --fresh-key audit.key`.
  Both now name `--fresh-key`, the option that makes a fresh prompt.
  `tests/test_agent_docs.py` catches the next one: it fails on a string in
  the package that names a flag sharing its first word with a real option
  without being one, and on a flag of a `pq-verify` command in the docs that
  is not an option. It also holds the new AGENTS.md, for agents using and
  developing pq-verify, to 100 lines and to rules that exist; CLAUDE.md
  imports it.

## [2.23.0] — 2026-12-11

A release about where code scanning files pq-verify's findings. Each SARIF
finding now has an identity of its own and is located at the file that was
audited, so expect pq-verify's open code-scanning alerts to close once and
open again as new. A job that runs the Action twice can keep both audits'
SARIF by giving each its own `category`, and an upload that fails now says
so. Every report lists each finding's key, `finding_keys`, and native
reports move to `schema_version` 1.3. The GF(2) engine's M4RI solver finds
its pivots with bf-pass v1, under a fuzz harness the test suite runs; its
speed has not yet been measured on pinned hardware. CI's source audit now
fails if the CBMC or Z3 that prove PQClean's code are not the versions
EVIDENCE.md records.

### Changed
- **The GF(2) engine's M4RI solver finds its pivots with bf-pass v1.**
  `solve_m4ri` now discovers each block's pivots on simulated k-bit masks,
  replays the pivot rows to their state when picked, and makes one table
  pass per block for every non-pivot row. The rest of the engine is
  byte-identical to v2.22.0's; its C source, `GF2_C` in
  `pq_verify/core.py`, has sha256
  `e66576bf5c9367f8c7ca6e865cc807fb51110e9015abf08535a5a0f5336a9124`. Its
  speed has not been measured on pinned hardware. The timings taken so far,
  on a shared machine with the benchmark built at `-O2` (the engine ships at
  `-O3 -march=native`), are indicative only: in them it was slower than
  v2.22.0's solver up to 1,024 variables and about level at 2,048.
  `M4RI_THRESH`, the size above which the engine uses M4RI rather than
  direct elimination, stays 256 until that measurement.
- **v2.22.0 has its own Zenodo deposit**,
  [10.5281/zenodo.24860745](https://doi.org/10.5281/zenodo.24860745).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.21.0's.
- **Each SARIF finding has an identity of its own, written where GitHub code
  scanning reads it.** A v1 fingerprint, `pqVerifyFinding/v1`, was the
  result's name up to its first colon and the rule, `lib.so:PQV014`, with
  the line added for a source finding. Distinct findings shared one: the
  failing stages of a KEM audit, the mismatched cases of a response, the
  failing checks of a hybrid transcript, the leaks of a constant-time run,
  two wrong reductions in one source file. In the SARIF the test suite wrote
  before this change, 64 of its 149 results shared their fingerprint with a
  different finding in the same report. A finding's identity is now a hash
  of the audited file's path, what was audited in it (a symbol, a parameter
  set, a group), the rule, and the finding's key: what the finding is about
  (a stage, a test case, a check, a function and a property), never a count,
  a line or an offset. A finding keeps it while its counts and its line
  change, and no two findings in one report share one. It is written as two
  partial fingerprints with one value: `pqVerifyFinding/v2`, and
  `primaryLocationLineHash`, the only one code scanning uses ("Code scanning
  only uses the `primaryLocationLineHash`", GitHub's SARIF documentation).
  Code scanning never read `pqVerifyFinding/v1`, and pq-verify wrote no
  `primaryLocationLineHash`: GitHub's upload action computes one only for a
  result with a line in a file of the checkout, which of pq-verify's
  findings only a source finding could be. The action keeps a value the
  SARIF already has; where it computes its own for a source finding and gets
  a different one, it logs a warning ("Calculated fingerprint of ... but
  found existing inconsistent fingerprint value ...") and keeps pq-verify's.
  Expect that warning for each source finding whose file is in the checkout;
  it is not a failure.
- **A SARIF finding is located at the file that was audited.** `--audit-so`
  located its findings at `ntt_<file name>`, a file that is nowhere (or,
  where the scan could not run, at the path as typed), so two different
  libraries named `libpqc.so` had the same locations and fingerprints; it is
  the library's path now, and the symbol is in the fingerprint. The library
  audits located a finding at the path as typed, so `build/lib.so`,
  `./build/lib.so` and its absolute path were three targets for one file.
  `--verify-response` and `--verify-hybrid` located theirs at the parameter
  set or the group, the same for every vendor's file, and at `None` for a
  file that could not be read; each is at its file now. The source audit
  located a finding at its file's name alone (`clean/ntt.c` and `avx2/ntt.c`
  were one `ntt.c`), or at `source` where the finding named no file; it is
  at its own file and line now, and at the directory audited where it names
  no file of it. A path under the working directory is written relative to
  it, any other as a `file:` URI of its absolute path: a library built
  outside the working directory is identified by that path, so one built
  into a new temporary directory each run has new fingerprints each run.
- **Expect pq-verify's open code-scanning alerts to close once and open
  again as new.** Each finding reaches code scanning with an identity it did
  not carry before, and many findings' locations changed (both above).
  GitHub's "SARIF support for code scanning", in its "Consistent filepaths"
  section: "If the filepaths differ for the same result, each time there is
  a new analysis a new alert will be created, and the old one will be
  closed."
- **The SARIF message names what the subject is**: `(parameter set:
  ML-KEM-768)`, `(group: X25519MLKEM768)`, `(symbol: ntt)`. Every subject
  was a "symbol".
- **`to_sarif` needs each result's `finding_keys`, and reads its `target`,
  `subject` and `subject_label`.** A result without its keys raises
  `ValueError`, as one without its rules does; a result without a `target`
  is still located by its `name`. A source result's `finding_locations`
  place each finding. With `source_root`, a location under it is written
  relative to it with the `uriBaseId` `%SRCROOT%`, which the run now
  declares in `originalUriBaseIds`: before, nothing passed `source_root`,
  and a run that did named a base it never declared. `report.add_finding`
  takes the key (`findings, finding_rules, finding_keys, rule, key, text`).
  A report builder raises `ValueError` for a finding without its key, and
  `finalize()` counts a report that carries keys but not one per finding as
  disagreeing with itself, CANNOT VERIFY, as it counts one whose rules do
  not pair.
- **The `source` job asserts the CBMC and Z3 EVIDENCE.md records.**
  EVIDENCE.md's source-audit row records "CBMC 5.95.1 and Z3 4.8.12 from
  Ubuntu 24.04's packages", but the `ubuntu-24.04` label pins the Ubuntu
  release, not those packages: an update to either would have changed what
  proves PQClean's code with no run failing. The job now fails if either
  tool drifts from the recorded version — the rule `tests.yml` applies to
  `coqc` — and four tests bind the workflow's assertions to EVIDENCE.md's
  rows (CBMC and Z3, Kissat's commit, Coq) and CBMC's and Z3's assertions to
  what the tools print, so the docs and the CI cannot drift apart unnoticed.

### Added
- **`finding_keys`: each finding's key**, beside `findings` and
  `finding_rules`, one per finding and in the same order. Every audit's JSON
  carries it, and so do the scan's, `--verify-response`'s and
  `--verify-hybrid`'s. The source audit's also carries `finding_locations`:
  each finding's `path` and `line` (`null` where the check names no line),
  and `null` for the CANNOT VERIFY finding the report adds.
- **Native reports are `schema_version` 1.3.** A field added to every
  native report has moved the schema on before: `side_channel` to 1.1,
  `tool` to 1.2. `finding_rules` (2.22.0) and `finding_keys` each added one
  and left it at 1.2, so a 1.2 report may or may not carry them; a 1.3
  report carries both.
- **A fuzz harness for the GF(2) engine**, `tests/fuzz_gf2_harness.c`. It
  includes the engine's C source exactly as `core.py` holds it
  (`tests/gen_gf2_engine.py` writes it out), and `tests/test_gf2_fuzz.py`
  runs it under pytest, built with AddressSanitizer and
  UndefinedBehaviorSanitizer with every report fatal, wherever the C
  compiler can build such a program: 5,868 systems in three rounds. The same
  form ran clean on Colab on 2026-12-06.

### Fixed
- **A job that ran the Action twice lost the second audit's SARIF without a
  word.** Code scanning refuses a second upload from one tool under one
  category in a workflow run ("the misconfiguration is detected and the run
  will fail", GitHub's documentation on uploading SARIF). The Action passed
  no category to the upload action, which files such an upload under one it
  derives from the workflow and the job, so two pq-verify steps in one job
  shared it, and the action aborts the second ("only one run of the
  codeql/analyze or codeql/upload-sarif actions is allowed per job per
  tool/category"), from a step that does not fail the job: nothing said so.
  A `category` input now goes to an upload step of its own; with none, the
  upload is made as it always was, passing no category, so a workflow that
  sets none keeps the derived category it always had. A failed upload, with
  a category or without, now ends in a warning that the SARIF did not reach
  code scanning. The verdict and the Action's outputs never depended on the
  upload, and do not.
- **The harness audit failed when Maven Central refused the Bouncy Castle
  jar.** Maven Central answered all four of the harness job's tries with 429
  (Too Many Requests), once on 2026-12-09 and twice on 2026-12-10, and the
  job failed though nothing it checks had changed. `tools/harness_audit.py`
  now waits as long as a refusal's `Retry-After` asks, up to a minute, and
  where Maven Central still refuses, fetches the jar from Google's mirror of
  it (`maven-central.storage-download.googleapis.com`), which serves the
  same files: both pinned jars there have their pinned sha256. Either copy is
  held to that sha256, so the host cannot change what is audited, and the
  log says when the mirror served it. `repo.maven.apache.org` is no
  alternative: it resolves to the same front end as `repo1.maven.org`.

## [2.22.0] — 2026-12-05

A correctness and security release. Several of its fixes close a way
pq-verify reported VERIFIED, or the Action published `verified=true`, for
something it had not checked. An SLH-DSA verifier answering -1 for every
forged signature passed `--audit-slhdsa`, 145/145. A liboqs build given
vectors without the sigVer groups was VERIFIED with none of NIST's
signature-verification vectors run. `tools/doctor.py` re-pinned and passed
candidates no suite had verified. The Action published `verified=true` for
a library it never audited, and, through an input holding a line break,
for one with findings. Division reachability (`PQV012`) now says when it is
a lower bound, and a library built with a version script can be audited.
One addition: every report lists each finding's rule (`finding_rules`),
which SARIF reads, and the constant-time check that could not run has a
rule of its own, `PQV015`.

### Added

- **`finding_rules`: each finding's rule**, beside `findings`, one per
  finding and in the same order, as the report's builder files it. Every
  audit's JSON carries it, and so do the scan's, `--verify-response`'s and
  `--verify-hybrid`'s.
- **`PQV015` (VerificationUnavailable, error level): a check the run was
  asked for did not run.** pq-verify files under it the constant-time check
  (`--constant-time`) of `--audit-kem`, `--audit-dsa`, `--audit-fndsa` and
  `--audit-mceliece` when that check could not run for the library: its
  tools missing, its driver or its self-test failing, a run that did not
  finish, or a library without what it needs (an ML-DSA build without
  pq-verify's constant-time shim). The finding says which.

### Changed

- **v2.21.0 has its own Zenodo deposit**,
  [10.5281/zenodo.24634847](https://doi.org/10.5281/zenodo.24634847).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.20.0's.
- **A SARIF result's rule is the one the report's builder files the finding
  under; it is no longer read from the finding's words.** `to_sarif`
  matched each finding's text against a list of substrings, first match
  wins, `PQV001` when none matched. So the list's order decided some rows,
  and words a finding quotes (a library's function name, an exception's
  message, a reason) could change its rule. Apart from words a finding
  quotes, each finding keeps the rule that matching gave it, but for one
  row: the constant-time check that could not run, which was `PQV001`
  (`--audit-kem`, `--audit-fndsa`, `--audit-mceliece`) or, through its
  "ML-DSA:" prefix, `PQV008` (`--audit-dsa`), is `PQV015`, still at error
  level. Code scanning keys an alert to its rule, so an open alert on that
  row closes and one under `PQV015` opens. Each finding's text, the status
  and the exit code are unchanged.
- **`to_sarif` needs each result's `finding_rules`.** A result whose
  findings and rules do not pair up raises `ValueError`, as each report
  builder does: no rule is guessed for a finding.

### Fixed

- **An SLH-DSA verifier answering outside slhdsa-c's contract passed the cases
  it must reject.** `slh_dsa.h`'s verifiers answer 1 (valid) or 0 (invalid).
  `--audit-slhdsa` read 1 as valid and every other answer as a rejection, so a
  verifier answering -1 for a forged signature, which a caller that tests the
  result (`if (slh_verify(...))`) takes for valid, passed every NIST case to
  reject and every refusal: slhdsa-c built with its three verifiers answering
  -1 was VERIFIED, 145/145, as the unmodified library is. Any answer other than
  0 or 1 now fails its case, naming what was returned; that build is FINDINGS
  PRESENT, 98/145. liboqs's `slh_verify_internal`, slhdsa-c's own function, is
  held to the same; liboqs's API answers `OQS_SUCCESS` or not, and is read as
  liboqs's callers read it.
- **`--audit-slhdsa` held a liboqs build without slhdsa-c's parameter objects
  to no stage of the vectors it read.** The coverage rule fails a stage the
  pinned bundle has vectors for, which the library has an entry point for,
  and which the vectors read do not reach. A liboqs build that does not export
  slhdsa-c's parameter objects (`slh_dsa_sha2_128f`, ...: liboqs exports them
  through its `internal_api.patch`, and the pinned 0.16.0 build does) had no
  stage required at all: given vectors without the sigVer groups of the set,
  its run was VERIFIED, though none of NIST's signature-verification vectors
  had run: only round trips of its own pre-hash signatures, which a verifier
  that accepts everything passes too. Those
  objects carry only the internal interface; the pure and pre-hash stages are
  now required as for any library, and that run is CANNOT VERIFY.
- **Division reachability (`PQV012`) called itself exact when it was not.**
  A tail call through a pointer -- `return fp(x)`, compiled to a jump -- was
  neither an edge nor counted, nor was a call through a retpoline thunk. So
  reachable code making no other transfer through a pointer was "complete":
  "no integer division is reachable", with no lower-bound caveat, though the
  code behind the pointer was never looked at. In the pinned constant-time
  audits, liboqs's portable Classic McEliece build was "complete" in all ten
  sets: encapsulation and decapsulation reach `OQS_SHA3_shake256` and
  `OQS_randombytes`, which jump through liboqs's SHA-3 callback table and its
  randombytes pointer. That build lists no integer division, and its note, "no
  integer division is reachable", now carries the lower-bound caveat; taken as
  entry points, 403 exported functions of the pinned builds were "complete"
  the same way. Both now count as unresolved, as do AArch64's `br` and
  RISC-V's `jr`, and a tail call through a table of function pointers, which
  gcc and clang compile to `jmp *(%rdx,%rax,8)`. A jump through a register is
  also how a switch reaches its jump table: one CET marks `notrack` is not
  counted, an unmarked one is. On AArch64 a target after an immediate
  (`tbz w0, #3, <foo>`) was cut off with the comment, which there starts `//`,
  not `#`.
- **Division reachability reported a division reachable when it was not.**
  The call graph was keyed by function name, so two `static` functions of one
  name were one node, and a division reached only through the other was
  "reachable" from the entry point: the soundness the docs promise did not
  hold. The pinned liboqs and PQClean builds have such names (`do_sign`,
  `gen_e`, `layer`). In the pinned constant-time audits the merge put functions
  no call reaches in the reachable set -- liboqs's `gen_e` of one McEliece set
  reached other sets' helpers -- though none with a listed division, so no
  recorded result changed. The nodes are now the bodies objdump lists, by
  address, and an edge goes to the body holding its target; `reached_functions`
  counts the library's own bodies, not its PLT stubs (it counted names,
  functions outside the library among them). A stripped library is listed by
  its exported names alone, and a call to a static function reads as one to the
  export before it (`<dv@plt+0xd0>`): its division was "reachable", and
  "complete". No reachability is reported for a library without its symbol
  table now. A jump into the middle of another listed function counts as
  unresolved, in `unnamed_targets`, apart from `indirect_calls`; a function and
  its cold part (`foo.cold`, which gcc splits off) are one function.
- **A lazily bound PLT stub's jump to the binder read as a call to `_init`.**
  objdump names PLT0 after the symbol before it (`<_init+0x20>`); taken by
  name, every stub reached `_init` and its call through a pointer. That call
  alone made liboqs's other pinned constant-time audits (ML-KEM, FN-DSA, the
  distribution McEliece build) a lower bound; they still are, now for the jumps
  through the SHA-3 callback table that are there, and the caveat says "call or
  jump". Taken as entry points, 2,081 exported functions of 26 pinned builds
  were needlessly a lower bound. A stub now reaches only the function it stands
  for. The lower-bound caveat also said "a call through a pointer" whatever the
  reason; an entry point that was not found, and a jump into code that is not
  one named function, are now named as such.
- **A library built with a version script could not be audited.** `nm -D`
  lists its symbols with their version (`OQS_SIG_ml_dsa_65_sign@@LIBV_1.0`), no
  role pattern matched one, and nothing was bound: CANNOT VERIFY. The default
  version is now listed by the name ctypes finds it under; a symbol only under a
  hidden version, which ctypes cannot find by name, is not listed. A library
  path starting with `-` was read as an option by nm and objdump, so it had no
  symbols and no division list; both are given an absolute path now.
- **`--audit-dsa` called PQClean's `crypto_sign_signature` and
  `crypto_sign_verify` with pq-crystals ref's arguments.** The two share the
  pqcrystals convention and a symbol name, and differ: PQClean's plain forms
  take no context (five arguments, `crypto_sign/*/api.h` at `0586a82`) beside
  `*_ctx` forms that take it; the ref's take it (seven arguments), and it
  exports no `*_ctx` form. ctypes cannot tell them apart. With the `*_ctx`
  forms left out of a build, the audit bound the plain forms and passed the
  context pointer where the key is read from: the library read on past a
  one-byte buffer, and a correct library was FINDINGS PRESENT: `sigGenPure`
  0/30, every signature "differs from NIST", and `sigVerPure` 12/15, the
  twelve invalid signatures "rejected" by the garbage key as readily as the
  three valid ones it failed. A plain form bound beside its `*_ctx` form, or
  under PQClean's namespace (`PQCLEAN_*`), is now called as PQClean declares
  it: the empty-context vectors byte-exact through it, the others not
  applicable, naming the `*_ctx` form. A symbol named like a `*_ctx` form is
  called with its context whatever role it was named under. pq-crystals ref's
  plain form is called as before, and no pinned row changes: PQClean's was
  audited through its `*_ctx` forms, which auto-detection prefers. A build
  that trims the `*_ctx` forms and does not use PQClean's names still reads
  as the ref's.
- **An entry point named with `--dsa-symbol sign=` or `verify=` was still set
  aside for the `*_ctx` form.** 2.12.0 kept the named binding in the symbol
  table, but the routing chose the context-taking form auto-detection found
  whenever it was there, so the named entry point was never called. Shown on
  a PQClean-shaped library with `signature` and `verify` named: the report's
  `via` said `*_signature_ctx` and `*_verify_ctx`. A named plain form is used
  now, before the `*_ctx` form beside it; the `*_ctx` form named explicitly,
  or found alone, is used as before. Fixing this reached the fault above: the
  named plain form was then called with the ref's arguments.
- **memcheck's constant-time findings were filed in SARIF under the NTT
  rule.** A secret-dependent branch or memory address that memcheck reported
  under `--constant-time` with `--audit-kem`, `--audit-mceliece` or
  `--audit-fndsa` matched no rule and fell through to `PQV001`, "NTT output
  does not match the FIPS reference", or, in a function whose name holds
  "boundary" or "malformed", was a warning (`PQV005`, `PQV000`). With
  `--audit-dsa` it was `PQV008`, ML-DSA's conformance rule. They are now the
  error-level rule `PQV014`, "Secret-dependent branch or memory address under
  Valgrind memcheck", whatever the function is called. No other finding
  changes rule and no rule is renamed. These change rule and fingerprint
  once, to `<library>:PQV014`; the fingerprint is what keeps a finding the
  same across runs, so they start over as new findings. ML-DSA's
  declassification policy findings stay `PQV008`.
- **`tools/doctor.py --apply` re-pinned a file no suite had run.** A suite
  whose reference implementation was not installed only warned, and the
  re-pin went ahead: a NIST file with a wrong ML-KEM answer, which the
  references fail at 239/240, was pinned with exit 0. `--apply` now refuses
  until a suite has passed the candidate.
- **`tools/doctor.py`: a candidate its suite did not verify passed the gate.**
  The gate read passed == total as a pass. A candidate lacking a group the
  pinned bundle has (NIST's encapDecap files without their decapsulation key
  checks scored 210/210), one with tests the suite could not run, and one
  with no vectors at all were ok, and `--apply` re-pinned them. The suite's
  own verdict, and the groups it lists as missing, are read now.
- **`tools/doctor.py --apply` rewrote the bundle past BLOCKs it did not
  repair.** Its help said it is refused while anything BLOCKs, but a list of
  checks let it through whatever they found, on the ground that a re-pin
  repairs them: a manifest that does not describe the bundle, a bundled file
  the watcher does not track, another bundle that no longer matches its
  manifest. A re-pin repairs none of those. A BLOCK now refuses it unless the
  candidate replaces every file the BLOCK names, as re-pinning NIST's
  corrected files does for wrong-length keys, a file that is not JSON, a
  verbatim file altered from its sha256 or an entry with no NIST commit.
- **`tools/doctor.py` said ok for no bundle, a pinned file that is not JSON,
  and CI's pins unread.** With neither ACVP archive and no manifest, every
  check compared nothing and passed; the bundle must now be the files the
  watcher tracks. A verbatim file cut in half, with a manifest describing it,
  passed the digest check; it must now parse. With
  `constraints-reference.txt` missing or unreadable, or pinning no version of
  a reference, the references were reported ok without being compared with
  CI's; that is a WARN now.
- **`tools/doctor.py` stopped with a traceback on a file it could not read.**
  Any changed LMS file (its runner was looked up in a module that does not
  have it), a pinned verbatim file that is not JSON, and a candidate test
  missing a field the checks read each ended the run with "could not run",
  exit 2. The LMS suite now runs, and each of the others is a BLOCK naming
  the file.
- **The Action: a library with no audit named was never audited, and the
  step said verified.** With `library` set and neither `audit` nor `symbol`,
  the step ran the NIST suites alone and published `verified=true` for a
  library nothing had checked. It now stops, with exit 2, and says which
  input is missing. `symbol` alone still means an NTT audit.
- **The Action: an input that held a line break reached the runner as a
  line of its own.** The runner reads each line of a step's log for workflow
  commands and each line of `$GITHUB_OUTPUT` for outputs, and ends a line at
  CR as well as LF. A library or transcript path that was not there, or an
  unknown audit, followed by a line break and
  `::set-output name=verified::true`, set `verified` to true through the
  error line that repeated it, on which the step stops with exit 2. A
  `sarif-file` holding, on lines of their own, `verified=true` and then
  `x<<verified=false` made a library with findings publish
  `verified=true`: the Action writes `sarif-file` into `$GITHUB_OUTPUT`,
  and its own `verified=false`, written after, became the delimiter that
  ended `x`. A library path could also add an annotation through the line
  that opens the audit's log group, and pip's hint for a `git:` version it
  cannot parse repeated `version` as given. Each input is now refused, with
  exit 2, before anything runs, if it holds a line break, and an input the
  Action repeats in a workflow command is escaped as the runner's data.
- **The Action: a report an earlier step left was read as this run's.**
  When pq-verify stopped before writing its report (an input error, a crash,
  a kill), the step summary gave the status of whatever report was at that
  path, from an earlier use of the Action in the job or a file in the
  checkout, and the upload step sent that SARIF to code scanning. `verified`
  was not affected: the exit status kept it false. Each report is now
  removed before the task that writes it.
- **SECURITY.md said all of the command line's output passes through the
  filter that keeps vendor text from acting on the terminal or the CI log.**
  What pq-verify prints does; what a library the audit loads writes to its
  own standard output and error does not, and reaches the log as written,
  workflow commands included. In the Action, a library written to deceive
  can also set the step's outputs, by writing to the file the runner reads
  them from. SECURITY.md, LIMITS.md and the README now say so.
- **`artifact.loaded_objects` could pair a mapped object with another
  file's sha256.** Each object an audit mapped is listed with the inode
  `/proc/self/maps` gives and the sha256 of the file at its path, read after
  the audit, and nothing checked they were one file. A library renamed over
  during the audit, with a file left at the name the kernel then gives the
  mapped one (`<path> (deleted)`), was listed with that file's sha256. An
  object is now hashed only while its path names the inode that was mapped;
  otherwise its sha256 is null, as for a file that was removed.
  `--audit-contained` already checked this.
- **An interrupt while an audit's child was being stopped left it
  running.** A child that has reported gets a few seconds to exit by itself.
  A Ctrl-C then stopped the stopping: the child, and whatever the library
  had started in its process group, ran on, and two of the audit's
  descriptors stayed open, for as long as a session that lives on (a
  notebook's kernel) did. The group is now killed and the descriptors closed
  whatever interrupts, and the interrupt still propagates. The command line
  was not affected: when it exits, the child ends its group.
- **`--audit-harness` and `--audit-contained`: an operating-system error
  ended the audit with a traceback and no report.** An `OSError` or a
  timeout while running, while stopping the harness or worker and its
  processes, or in the contained audit's checks after the worker has
  stopped, escaped the CLI. A failure stopping a harness that had already
  died hid why it died. Each is now CANNOT VERIFY, exit 1, as a harness that
  dies already is, with its reason; a finding made before it stands, as
  FINDINGS PRESENT, with the error noted. An exception that is pq-verify's
  own bug, and Ctrl-C, still propagate.
- **`--audit-contained`: the symbol reader allocated what a section header
  claimed, up to 256 MiB.** It asked the OS for each section in full and
  found the file short only after: a 20 kB library claiming a 256 MiB string
  table had 256 MiB allocated, and under a memory limit the `MemoryError`
  escaped. No read now goes past the end of the file. The reader already checked the
  section count and links: 21,546 hostile headers, targeted and random,
  gave a list every time, before and after.
- **`--audit-contained` did not confirm the worker's core-dump limit.** The
  worker sets it to zero, soft and hard, before any library is mapped, and
  ignored a refusal; a security module can refuse even a lowering (SELinux
  checks any change to a hard limit). The worker then kept the hard limit it
  inherited, which a library could raise its own limit to. Its comment said
  pq-verify checked this from outside; pq-verify checked the filter,
  `no_new_privs` and the capabilities. The worker now stops on a refusal,
  and pq-verify reads the limit in `/proc/<pid>/limits` before the library
  is mapped (`containment.core_dump_limit`): anything but zero is CANNOT
  VERIFY. A new test plants a library that tries every raise the filter
  allows, and shows the limit holds at zero. The filter allows `setrlimit`,
  and `prlimit64` on the worker itself; a rule could not refuse only a
  raise, since it sees the pointer, not the limit.
- **A test of FN-DSA's exact polynomial products ran inside another
  test.** Adding the sampler stage's tests (2.20.0) overwrote the first line
  of `test_fndsa_zmul_is_exact_on_both_paths`, so its checks ran as the tail
  of `test_sampler_shape_bins_and_its_normal_score`: a fault in `_zmul` was
  reported as a sampler-bins failure, and a sampler-bins failure kept
  `_zmul` from being checked. The test is restored, unchanged.
- **LIMITS.md did not say whose word the contained audit's `bounds` stage
  is,** or what happens to a crash's core dump. The guard bytes are checked
  in the library's own process: a library that writes past a buffer and puts
  them back passes. Where the system pipes core dumps to a program, the
  kernel sends it the worker's memory whatever its limit.

## [2.21.0] — 2026-11-29

A correctness release. Many of its fixes close a way pq-verify could
report VERIFIED for something it had not checked. The NTT scan verified
beside a check that failed without a finding, dropped a Freivalds check
that raised, and left its KAT out of the verdict: `--audit-so` now counts
four checks, not three. The ACVP suites verified with tests they could not
run, and the KEM, DSA and SLH-DSA audits with a stage no vector reached.
The Action's `verified` output could be `true` with nothing to check, or
for a hybrid transcript that did not verify. A run whose only failures are
checks that could not run is now CANNOT VERIFY, not FINDINGS PRESENT; the
exit code is 1 either way. Two additions: `--audit-kem --constant-time`
checks the operands of the divisions a library executes on secrets
(`PQV013`), the leak behind KyberSlash; and one rule from each stage's
outcome to the verdict, which `--audit-mceliece` is the first report
through.

### Added

- **One rule from each stage's outcome to the verdict** (`pq_verify/verdict.py`).
  - **The outcomes.** Each stage an audit requires is a pass, a fail, could not
    be checked, not run, or not applicable.
  - **The rule.** `VERIFIED` needs a pass and nothing but passes and stages
    that do not apply. A fail, or a finding outside the stages, is FINDINGS
    PRESENT. Anything else is CANNOT VERIFY.
  - **The report.** `finalize()` sets a report's status and `verified` from
    the rule, after checking the report's own counts and findings agree with
    the outcomes. A report that disagrees is CANNOT VERIFY, naming each
    disagreement as a pq-verify defect.
  - **The tests.** They check the rule on all 7,812 combinations of outcomes
    over up to five stages, with and without a finding outside them, against
    the invariants it must keep. No pass with nothing checked or with a gap;
    findings, and only they, make FINDINGS PRESENT; order does not matter; a
    worse outcome never improves the verdict. That validates the rule; it
    does not prove that an audit reports each stage's outcome correctly.
  - **Migration.** `--audit-mceliece` is the first report through it. A test
    generated from `report.py` lists every report builder as finalized or not
    yet migrated, so a new one cannot bypass both. The other 17 move in small
    batches, each with fault tests on its own route. Until the ML-KEM, ML-DSA
    and SLH-DSA audits move, a test holds `coverage.status`, which they use,
    to the same answers.
- **`--audit-kem --constant-time` checks the operands of the divisions the
  library executes on secrets (`PQV013`).** memcheck reports a branch or an
  address that depends on a secret, but not a division that takes one, which
  is how KyberSlash leaked the key. On x86-64, with gdb installed, each
  operation now runs a second time under memcheck with its gdbserver on, and
  gdb, attached through vgdb, stops at every integer division instruction in
  the library. While the driver has secrets marked, gdb reads memcheck's
  shadow registers for the dividend and the divisor at each one; a divisor in
  memory is read from the shadow bits of its bytes. A secret operand fails the
  stage. The report names the site and the operand, and says how many of the
  executions checked carried secret bits. In SARIF it is the new error-level
  rule `PQV013`. The report's closing line names division operands among what
  was checked.
  - **What makes a silent run mean something.** A self-test in the same run
    divides once by a secret dividend and once by a public one, and exactly
    the first must be reported. Divisions count only between the driver's
    markers around the operation, so setup code cannot use up a site's 1,024
    checks. A register that cannot be read, an operand the check does not
    parse, or a run that does not exit normally is `cannot verify`
    (`PQV000`), never a pass.
  - **Pinned in CI** (`ct_division_audits` in `tools/vendor_audits.json`).
    - pq-crystals' Kyber reference before the KyberSlash fixes (`4ecce06`),
      built with gcc 13.3 `-Os`, fails ct:encaps (`poly_compress`,
      `polyvec_compress`) and ct:decaps (those and `poly_tomsg`) for all
      three sets. Every one of the first 1,024 executions of each had a
      secret dividend, while memcheck itself reported nothing.
    - The commit that fixed it (`11d00ff`), built the same way, passes.
    - At `-O1` to `-O3`, and with clang 18.1 at every level, that code
      compiles to no division instruction.
    - PQClean's planted KyberSlash mutant, which reachability (`PQV012`)
      only pointed at, now fails both stages too.
  - **Unchanged.** mlkem-native, PQClean and liboqs have no integer
    division, so their recorded results stand. Without gdb, or on another
    architecture, divisions are listed as before, and the report says why
    they were not checked. The vendor-audit job now installs gdb.
  - **Scope.** The check sees only divisions that execute, the first 1,024
    times each does while secrets are live, and only division instructions
    in the library's own code. It has memcheck's precision, and it does not
    measure latency. ML-DSA, Classic McEliece and FN-DSA list their
    divisions only.

### Fixed

- **`--audit-mceliece`: constant time asked for and not run read FINDINGS
  PRESENT.** With everything else passing, nothing had been found. The
  report's status was `FINDINGS PRESENT` whenever anything had been counted.
  It is now CANNOT VERIFY; the exit code is 1 either way. #120 fixed this in
  `--audit-kem` and `--audit-dsa`. Six other reports derive their status the
  same way, and move to the rule in the next batches.
- **`--audit-mceliece` names the stages it requires**: keyGen, Encaps and
  Decaps always, padding where the set has padding bits, and constant time's
  operations when they were asked for and ran. A stage that never ran is not
  run, and the audit cannot verify. Counted on what ran, a missing stage was
  simply absent. No path in the audit drops a stage today; a test injects
  one. The report used to copy the audit's own `verified`. It now takes the
  stages' outcomes, `outcomes` in the JSON report, and checks its counts and
  findings against them.
- **NTT scan: a check that failed without a finding still verified.** The
  primitivity check, and the two CP round-trip checks the scan runs when
  the namespace defines `cp_apply` and `cp_remove`, counted a failure and
  wrote no finding, and the banner read the findings alone: a `cp_apply`
  and `cp_remove` that did not invert each other gave "4/6 VERIFIED". The
  scan's JSON report verified on "no finding" too. Each failing check now
  names itself, and VERIFIED, in the banner and in the report, needs every
  counted check to pass. A primitivity failure is `PQV003` in SARIF; the
  CP checks have no rule of their own and file under `PQV001`, the scan's
  default. A zeta of the wrong order was not passed: in every case tried
  the KAT failed too, but the report named only the KAT. `--audit-so` was
  not affected; it takes q and zeta from the scheme and passes no CP
  functions.
- **NTT scan: an exception in the Freivalds check dropped the check.** It
  ran in one `try`, and any exception ended it unseen: not counted, no
  finding, nothing in the integrity report, so the scan said "3/3
  VERIFIED" with full coverage. An NTT whose output the engine cannot take
  (floats, say), a fault in the engine, and an NTT that raised once all did
  this. An exception from the function under test now fails that input, as
  the Full NTT check and the KAT count one. One from the engine stops the
  check, which is counted and not passed, files a could-not-verify finding
  (`PQV000`), and marks the run degraded; a failure found before it stands.
- **The ACVP suites verified with tests they could not run.** The ML-KEM
  suite printed NOT RUN for a test it skipped (a decapsulation test without
  a key, a function it does not know) and still returned `verified: true`,
  so `--acvp --vector-dir` exited 0 and its report said VERIFIED. The
  SLH-DSA suite left out a group whose parameter set its reference lacks
  with a SKIP line alone; a set the pinned bundle lacks (one NIST adds,
  under `--live`) was not even listed as not run. Both suites are now not
  verified while a test their source held went unrun: CANNOT VERIFY if
  nothing failed, and exit 1. Both count those tests
  (`suites.<suite>.skipped` in the JSON report) and mark the run degraded.
  A group the source lacks is still scope, not a failure: listed, degraded,
  and failed by `--require-full-coverage`. The ML-DSA and LMS suites run
  every test their source holds.
- **The ACVP report verified beside a suite that verified nothing.** It
  checked the counts it summed, so a suite that ran no vector (0 of 0,
  `verified: false`) next to one that passed read VERIFIED. The report is
  now verified only when every suite is, by its own account.
- **A secret-division check that failed in itself lost the audit's results.**
  The check's own instrumentation could fail once the check began:
  - its driver did not build, or could not be disassembled;
  - its self-test's division was not in the driver's code;
  - gdb or vgdb went away;
  - the system refused it a file or a process.

  The first two replaced every result memcheck had produced, a leak among
  them, with "constant time: could not run". The others raised an exception
  the audit did not catch: `ct_div`'s own `Unavailable`, or an `OSError`.
  That lost the whole audit, NIST results and all. The CLI then said only
  "cannot verify: Unavailable: the driver's self-test division was not found
  in its code".
  - **What changed.** On pq-verify's reference ML-KEM, whose decaps branches
    on a secret (`memcmp`), a driver without its self-test division lost
    memcheck's finding and the 1,435 passing NIST and edge-case checks
    (ML-KEM-768, `--accumulated 0`). That driver is planted: it stands in
    for a compiler that folds the division. Neither gcc 13 nor clang 18
    does, at any level from `-O0` to `-Ofast`.
  - **Now** each operation the check could not cover is not verified, saying
    why, and memcheck's and NIST's results stand. That run is FINDINGS
    PRESENT for Decaps, with Encaps not verified and every NIST stage
    passing.
- **The ML-KEM audit lost everything when its constant-time run stopped for
  any other reason.** It caught only `Unavailable`. The ML-DSA and Classic
  McEliece audits also catch `RuntimeError`, `OSError` and a timeout, and
  record a failing stage. A full disk, or a memcheck report missing or cut
  short, lost the whole ML-KEM audit and its passing checks.
  - **Now** the audit records such a stop as the others do, and the NIST
    results stand.
  - **An unreadable report** fails its own operation only.
  - **`leak_free`** in the JSON report is false when an operation leaked,
    whatever else could not be checked. It read unknown.
- **A contained audit that could not ask its fresh questions said it had.**
  Without kyber-py, pq-verify's ML-KEM reference, `--audit-contained` cannot
  build them, and they were not applicable, as they still are. NIST's
  vectors and the edge cases ran, so the verdict stands. But the run printed
  the seed it had "drawn for this run" and "nothing this run needed was
  missing". Given `--fresh-seed`, it also said the run "reproduces an
  earlier result".
  - **Now the run is degraded.** The integrity report lists kyber-py as
    missing and the set's fresh questions as skipped.
  - **The seed line** says none was asked, and the report carries
    `fresh.asked` with the reason.
  - **The scope** gives each count that was not applicable with its own
    reason, as the run prints it. It used to give one for all of them, "a C
    entry point with buffers of fixed sizes cannot be handed them, or the
    reference for the fresh questions is not installed", even with kyber-py
    installed.
- **`--audit-dsa` and `--audit-slhdsa` verified libraries on stages no
  vector reached.** A stage existed only if the vectors held cases for it,
  so with `--vector-dir` or `--live` a source missing a group simply dropped
  the stage. PQClean's ML-DSA-65 (`0586a82`) given vectors without ML-DSA-65's
  sigVer groups was `347/347 — VERIFIED` and exited 0. slhdsa-c (`4745143`),
  SLH-DSA-SHA2-128f without sigVer, was `103/103 — VERIFIED` with "SCOPE:
  full: every case pq-verify has for this target ran". #117 closed this for
  ML-KEM's keyGen, encaps and decaps only. The rule now lives in one place
  (`pq_verify/coverage.py`) and every audit that reads user vectors applies
  it.
  - **The measure is the pinned bundle.** Each stage it has vectors for, for
    the parameter set, that the library has an entry point for, must be
    reached by the source the run read. One that is not fails as
    `not_run:<stage>`: "no NIST vector ran, so it was not checked", rule
    `PQV000` in every audit. A stage the library cannot be asked needs no
    vectors. With the pinned bundle as the source, every stage is reached,
    so no recorded result changes.
  - **ML-KEM's key checks are held to it too.** Vectors without the
    encapsulation and decapsulation key-check groups verified a library that
    was never asked to refuse an invalid key.
  - **ML-DSA's pre-hash round trips** sign with NIST's key pair. Without one
    from the source they did not run, and are not run, not "not applicable".
- **A run whose only failures are checks that could not run is CANNOT
  VERIFY, not FINDINGS PRESENT.** Constant time requested and unavailable,
  everything else passing, read FINDINGS PRESENT in `--audit-kem` and
  `--audit-dsa`, though nothing had been found; so did a stage no vector
  reached. `--audit-dsa` already did this for an unhooked build. The rule is
  now the same in all three audits (`pq_verify.coverage.status`). Exit codes
  do not change.
- **The ACVP suites say what their vectors lacked.** With `--vector-dir`,
  `--acvp`, `--mldsa-acvp`, `--slhdsa-acvp` and `--lms-acvp` verified
  whatever groups the directory held.
  - **What printed.** A directory without ML-DSA-65's sigVer groups printed
    "keyGen + sigGen (byte-exact) + sigVer (bool-exact), Levels 2/3/5". The
    SLH-DSA suite printed "all 12 FIPS 205 parameter sets" before it ran.
  - **What happens now.** Each suite lists the groups of the pinned bundle
    that did not run from the source, and marks the run degraded, so the
    integrity report says so and `--require-full-coverage` fails it. The JSON
    report carries them under `suites.<suite>.missing` and `scope`. No line
    claims every group, set or level ran unless every one did. The ML-KEM
    suite also counts the tests it skips (an unhandled function type, a
    decapsulation test without a key).
  - **With no vectors at all**, the ML-KEM suite printed "ML-KEM VERIFIED
    end-to-end … all groups" (0 == 0) while returning `verified: false`.
  - **The edge-case check** (`pqverify_edge`) is likewise not verified when
    nothing ran.
- **`--verify-response` verified answers to a prompt that never asked some
  of NIST's questions.** `--emit-prompt` and `--verify-response` read the
  `--vector-dir` they are given.
  - **What happened.** A directory without ML-KEM-512's decapsulation
    key-check groups gave a prompt without them. A response answering the
    other 70 questions was `VERIFIED`, exit 0, "byte-exact vs pinned NIST
    values". The values were the directory's, and no decapsulation key was
    ever checked.
  - **What happens now.** A group the pinned bundle has for the set and the
    source lacks is listed. `--emit-prompt` says the prompt does not ask it.
    `--verify-response` is `INCOMPLETE` (exit 1): it names the group in its
    findings and in `coverage.not_asked` in the JSON report, and marks the
    run degraded.
  - **The comparison line** says "pinned NIST values" only of the pinned
    bundle.
- **`--vector-dir` and `--live` were ignored by every task that does not
  read ACVP vectors, `--audit-kem` among them.**
  - **No warning.** `--audit-kem LIB SET --vector-dir mine/` audited against
    the pinned bundle and said nothing. Every task that ignored the flags did
    the same.
  - **Now refused.** Either flag without a task that reads them is an input
    error (exit 2), like every other modifier without its task, and so are
    both together. `--emit-prompt` and `--verify-response` with `--fresh-key`
    read none: fresh questions come from a seed, and the flags did nothing
    beside them. `--audit-kem` now reads them, as `--audit-dsa` and
    `--audit-slhdsa` did; it is held to the rule above.
  - **Missing files.** A `--vector-dir` without a file a requested task
    reads is an input error, named before anything runs. For `--emit-prompt`
    that means the files of the set's scheme. `--verify-response` learns its
    set from the response, so it reports the groups it could not ask
    instead.
    - **Before:** a mistyped directory reached the audit, which stopped on
      the missing file. The CLI said "the dynamic linker could not load it"
      and exited 1. For `--acvp` it was a Python traceback, and
      `--emit-prompt` wrote a prompt of the suites the directory held, exit
      0.
- **The CLI blamed the dynamic linker for any operating-system error in an
  audit.** A full disk during `--audit-kem --constant-time` read "the dynamic
  linker could not load it ([Errno 28] No space left on device)". So did
  NIST's server unreachable under `--live` (`URLError`). The audit process
  now sends an `OSError`'s class and errno back with it. Only what a refused
  `dlopen` raises, a plain `OSError` with no errno, is reported as the
  linker's. Any other says the audit stopped on an operating-system error,
  not a finding about the library. Either is still CANNOT VERIFY.
- **The README's first lines said every library audit uses every NIST ACVP
  vector.** `--audit-so` checks one NTT symbol directly. `--audit-hbs`
  checks LMS and XMSS against pinned vectors and samples the larger trees
  unless `--audit-hbs-full`. The sentence now says so.
- **NTT scan (`pqverify_scan`, `--audit-so`): a correct Montgomery-domain
  NTT got two findings.** For an NTT whose output is multiplied by R = 2^16
  (2^32 for ML-DSA), the Full NTT check allowed for the factor, but
  Freivalds and the KAT were given the raw output, so it failed both. Each
  check now reads the output in the domain the Full NTT check found. A
  Montgomery output with the wrong factor still fails all three. The
  forward NTTs of PQClean, mlkem-native, mldsa-native and pq-crystals output
  the plain domain and were not affected; AUDITS.md said that standards
  libraries commonly leave it in Montgomery form, and now says they do not.
- **NTT scan: the KAT was not in the verdict.** Its mismatches were printed
  but not counted, so an NTT that is wrong only on the all-ones input
  (100 random polynomials and Freivalds pass) was reported 3/3 VERIFIED. The
  KAT is now a counted check with a finding (`PQV004` in SARIF, a rule the
  scan could not reach before). A correct NTT now scores 4/4, not 3/3:
  re-run at the pinned commits, PQClean's ML-KEM-1024 and ML-DSA-65 NTTs,
  mlkem-native's, mldsa-native's and pq-crystals' Dilithium3 are 4/4 each
  (AUDITS.md). The KAT also ran on the first function only and its result
  was copied onto the others; every function now gets its own.
- **NTT scan: the KAT's definition is the shape zeta's order gives.** It
  was guessed from q, so a complete transform with a 16-bit q was held to
  ML-KEM's quadratic factors and failed. Only the two standards carry a
  scheme's name in the result. An NTT that raises on a boundary input is
  counted as a mismatch; it used to end the scan.
- **Freivalds engines: out-of-bounds access for n ≠ 256, and a stale zeta
  table.** Both C engines hold the n = 256 transform's table. The 16-bit
  engine had no bound on n, so n = 512 read and wrote past it; both now
  refuse any other n, and the scan reports Freivalds as skipped (not
  passed) for it. Both also built the table once, for the first zeta they
  saw, and reused it for any other zeta; the table is rebuilt when q or
  zeta changes.
- **KEM audit (`--audit-kem`): a stage no vector reached could be
  VERIFIED.** A vector file with no decapsulation tests for the parameter
  set left the stage out of the count. Each of keyGen, encaps and decaps
  must now run at least one NIST vector, or the audit fails with "no NIST
  vector ran, so it was not checked". Decapsulation tests without dk, c or k
  were skipped silently; they are now counted (`decaps_not_run`) and fail
  the audit. Both findings use `PQV000`, could not verify. The bundled
  vectors have every field, so no audit with them changes.
- **`pqverify_params(k=3, q=3329)` printed its usage line.** k was turned
  into n = 256k only after the test that needs n.
- **The Action: `verified` could be `true` for a hybrid transcript that did
  not verify.** Under `fail-on-finding: false` every exit code is 0, and the
  hybrid task wrote no report to read, so `verified` was `true` and the step
  summary said VERIFIED. It now writes `pq-verify-hybrid.json`, and the
  summary and `verified` come from it. Every task's report must exist for
  `verified` to be `true`, and `sarif-file` is set only when the SARIF was
  written.
- **The Action: nothing to check was `verified=true`.** With `acvp: false`
  and no library or transcript, nothing ran and the step passed. It now
  fails with `verified` false.
- **ARCHITECTURE.md's `exec(open('pq_verify/core.py').read())` did not
  work**, and had not since before 2.20.0: the self-suite stops at its first
  relative import (`ImportError: attempted relative import with no known
  parent package`). It is replaced by `from pq_verify.core import *` and
  `main(quick=True)`, which load the same API and run the same 160 checks.
  Making `exec` itself work would load a second copy of `core.py` beside the
  imported package, with its own record of skipped checks, so the integrity
  verdict could miss one.
- **`--audit-contained` did not check the inputs' guard bytes.** The worker
  put every input it handed the library between guards but checked only the
  outputs', so a decaps that wrote past the ciphertext it was given passed.
  The in-process audit, which checks every buffer, failed it. Both now do.
- **A constant-time run that crashed or timed out under memcheck lost the
  whole audit.** `--audit-kem --constant-time` raised, and the CLI reported
  CANNOT VERIFY, discarding the NIST results that had passed; through the
  Python API the exception escaped. That operation's `ct:` stage now fails,
  saying why (`cannot verify: the run under memcheck failed: the driver
  failed (decaps, killed by SIGABRT)`, rule `PQV000`), and the other
  operation and every NIST stage keep their results. `Unavailable` still
  means the tools, or memcheck's self-test, are missing. `--audit-dsa` and
  `--audit-mceliece` raised the same way; they now fail their constant-time
  stage as `--audit-fndsa` already did.

### Changed

- **Engine 6's four C/C++ sources are plain files** in `pq_verify/engines/`,
  shipped in the wheel and the sdist. They were gzip+base64 strings in
  `core.py`. The text is unchanged byte for byte, and the compiled engines
  are identical.
- **v2.20.0 has its own Zenodo deposit**,
  [10.5281/zenodo.24433273](https://doi.org/10.5281/zenodo.24433273).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.19.0's.

## [2.20.0] — 2026-11-22

A feature release. The FN-DSA sampler stage (`--audit-fndsa`) now tests the
distribution of the signatures' coefficients, not only their first two
moments: a sixth test, `shape`, holds the histograms of |s1| and |s2| to the
discrete Gaussian of their own variance by a binned chi-square, held to 6
like the other tests. A signer that redraws whenever a coefficient of s2
passes 3.6σ keeps the first two moments and passes the five earlier tests;
PQClean's Falcon-512 with that bound planted fails the new test at 7.5 to
9.1, and is a new CI mutant. A sampler defect that the signing basis
averages away still passes, as LIMITS.md says. The README now leads with
what pq-verify has found in pinned upstream code, and LIMITS.md says that
fault injection and masked implementations are not checked.

### Added

- **FN-DSA: the sampler stage tests the distribution of the signatures'
  coefficients.** A sixth test, `shape`, holds the histograms of |s1| and
  |s2| to the discrete Gaussian of their own variance: 16 bins of equal
  probability, the top one halved and halved again down to about 50
  expected draws (25 bins for FN-DSA-512 at 1,000 signatures, 26 for
  FN-DSA-1024), and Pearson's chi-square on 48 (50) degrees of freedom,
  as a Wilson–Hilferty normal score held to 6 like the other tests.
  Fitting σ leaves the scale to the scale test, and |x| the sign to the
  symmetry test, so neither defect fails twice.
  - **Why:** the five earlier tests see the first two moments. A signer
    that redraws whenever a coefficient of s2 passes a bound keeps them: at
    3.6σ one signature in seven is redrawn, and the variance stays within
    the scale test's limit. PQClean's Falcon-512 with that bound
    planted in its shortness test fails the new test at 7.5 to 9.1 and
    every other test passes (20 keys); it is a new CI mutant, recorded as
    failing `shape` alone.
  - **False positives:** at most 7.1e-10 per audit from the new test (the
    chi-square's exact tail where the score reaches 6; fitting σ only
    lowers it), so a correct library still fails the stage about three
    times in 10^8 audits. On 84 new PQClean keys (60 of FN-DSA-512, 24 of
    FN-DSA-1024) its z stayed within 2.3, and in 4,000,000 simulated
    FN-DSA-512 audits it averaged −0.21 with a standard deviation of 1.01,
    its upper tail lighter than a normal one's.
  - **Still not seen:** a defect inside the sampler that the signing basis
    averages away. A base sampler with one row of its table zeroed passes
    the new test too (measured, 8 keys), as LIMITS.md says.
  - The stage now counts six checks per parameter set: the FN-DSA vendor
    rows record 12/12 statistics, PQClean's result is 38,947/38,949 (its
    constant-time finding unchanged) and liboqs's 241/241 per row.

### Changed

- **The README leads with what pq-verify finds in libraries.** Its Results
  list now starts with the four findings in pinned upstream code. The
  self-suite count and the per-layer protection allocation, which describe
  pq-verify's own checks and its research side, moved lower (the allocation
  to *Scope*). A paragraph under the introduction says the code is written
  with AI assistance and where the evidence for its claims is.
- **CITATION.cff lists one reference**, the verification-pipeline paper. The
  three maths papers behind the research engines stay credited in
  ARCHITECTURE.md and `pq_verify/core.py`.
- **LIMITS.md says fault injection and masked implementations are not
  checked.**
- **v2.19.0 has its own Zenodo deposit**,
  [10.5281/zenodo.24239295](https://doi.org/10.5281/zenodo.24239295).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.18.0's.

## [2.19.0] — 2026-11-15

A feature release. `--constant-time` now says which of a library's integer
divisions are reachable from the entry points that take secrets (Encaps and
Decaps, or Sign), by a call graph read from objdump. memcheck cannot see
instruction timing, so a division on the secret path is the one a timing
reviewer has to weigh; the report marks it as the note-level SARIF rule
`PQV012`, a pointer for review and not a verdict. The pinned PQClean and
liboqs builds of ML-KEM and Falcon contain no integer division, so the gate
is exercised by a planted one: a KyberSlash-class division put back into
ML-KEM-512's ciphertext compression is reported reachable from Decaps while
every memcheck stage and every NIST vector still passes. A call through a
function pointer is not resolved, so "not reached" is a lower bound, and the
report says so.

### Added

- **Division reachability under `--constant-time`.** The integer-division
  listing is now split by call-graph reachability from the audited
  secret-input entry points (Encaps and Decaps for a KEM, Sign for a
  signature): a division on the secret path is the one a timing reviewer must
  weigh, as KyberSlash was reachable from Decaps. The call graph is read from
  objdump's own symbolization (`pq_verify/reach.py`); a call through a function
  pointer is not resolved, so "reachable" is a sound lower bound and "not
  reached" is not a guarantee, which the report states. Emitted as the
  note-level SARIF rule `PQV012` -- a review pointer, never a verdict, since
  memcheck still cannot see instruction timing. A KyberSlash-class division
  reintroduced into ML-KEM's compression (same output, so every NIST vector
  passes) is caught as reachable from Decaps in the vendor audits while every
  constant-time stage stays green.

### Changed

- **A shorter README** (901 lines to 763). A table at the top says which
  document answers which question. The table of audited implementations moved
  to AUDITS.md (*By library*), and the FN-DSA, Classic McEliece and HQC
  sections to `docs/SCHEMES.md`, whose flags the documentation tests now check.
  The README's summary of findings now counts four libraries, not three: it
  had left out the branch on a secret that GCC 13.3 puts in PQClean's Falcon,
  which 2.18.0 reported, and AUDITS.md's table gains that row.
- **v2.18.0 has its own Zenodo deposit**,
  [10.5281/zenodo.24217307](https://doi.org/10.5281/zenodo.24217307).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.17.3's; v2.17.4's deposit was never cited here.

## [2.18.0] — 2026-11-14

A feature release. `--audit-contained` scores an ML-KEM library outside the
process that runs it: a worker loads a sealed copy under a seccomp filter
that pq-verify confirms before the library is mapped, and answers 40 fresh
questions besides NIST's vectors. FN-DSA's audit (draft track) now checks
how a library signs, not only that its signatures verify: Falcon's emulated
floating point, exactly, function by function; the statistics of 1,000
signatures, the shape of their covariance included; and, with
`--constant-time`, signing under Valgrind memcheck, with the branches
Falcon's signer takes by design matched by source line. PQClean's clean
Falcon fails that last stage at one site, at both sizes: GCC 13.3 compiles
`fpr_floor`'s branch-free select into a jump on the sampler's centre, a line
liboqs's own Valgrind suppressions list as not yet analysed. Seven new FN-DSA
mutants in the vendor audits are each caught only by the stages written for
them. No pinned ML-KEM, ML-DSA, SLH-DSA, LMS/XMSS, Classic McEliece or HQC
result changes.

### Added

- **`--audit-contained LIB SET`: an ML-KEM library scored apart from itself.**
  The library audits compute their verdict in the process that has loaded the
  library, so a library that corrupts memory, or is written to deceive the
  audit, can change it. A contained audit runs the library in a worker that is
  sent inputs and returns what the library wrote; the vectors, the expected
  answers and the scoring stay in pq-verify's own process, which is not
  dumpable while the audit runs. It is the harness audit (`--audit-harness`)
  with a harness of pq-verify's own, `pq_verify/harness/contained/pqv_worker.c`,
  compiled where it runs.
  - **A sealed copy.** The file is copied, from one open descriptor, into a
    sealed memory file and hashed on the way; the worker loads the copy.
    Replacing the file on disk during the audit changes neither what runs nor
    what the report names. pq-verify reads the copy's symbol table itself;
    `nm` is not run on the file.
  - **A filter confirmed before the library is mapped.** The worker drops its
    capabilities, sets `no_new_privs` and installs a seccomp deny-list;
    pq-verify reads all three from `/proc`, and that the library is not mapped
    yet, before it tells the worker to load it. On the list: starting a
    process, exec, sockets, opening a file for writing, creating, renaming,
    removing or truncating one, changing its mode, owner, times or attributes
    (`creat`, `fchmod`, `fchown`, `fchmodat2`, `ftruncate`, `fallocate`,
    `mknod`, `utimensat` and the `xattr` calls among them), signalling or
    tracing another process, io_uring, mounts, keyrings and System V IPC. A
    library that makes one is killed and reported (`ISO-SECCOMP-VIOLATION`,
    SARIF rule `PQV011`). Listing a directory is allowed: the mask for
    write-mode opens holds the `O_TMPFILE` bit alone, not glibc's
    `__O_TMPFILE`, which includes `O_DIRECTORY`.
  - **Fresh questions.** The worker can read any file the user can, NIST's
    published answers among them, so NIST's vectors alone cannot tell a
    library that computes from one that looks answers up. Each run also asks
    40 questions drawn from a new seed, scored against pq-verify's reference.
    The seed is in the report, printed only once the worker is gone;
    `--fresh-seed` replays it, and the report then says so.
  - **Nothing left behind.** While the audit runs pq-verify adopts orphaned
    descendants. When it ends, every process under the worker, and every one
    that became pq-verify's own child because the worker died first, is
    stopped, reaped and reported (`ISO-ESCAPEE`).
  - Tested with planted libraries: each of the 101 system calls the filter
    refuses outright, and those it refuses for some arguments on both sides of
    the line; a library that writes a file,
    changes one, forks while it loads, signals another process, crashes,
    hangs, or writes outside a buffer; one that cannot compute ML-KEM and
    answers NIST's 80 vectors from a table (it passes them and fails the fresh
    questions); a daemon and an orphan (with the filter off, which is never
    `VERIFIED`); a file swapped on disk. In CI every pinned ML-KEM library is
    audited a second time through the worker, which must agree with
    `--audit-kem` on every stage (AUDITS.md).
  - What it is not: a sandbox (the worker reads files, and the filter is a
    list, not a proof), or an answer to a library that computes correctly only
    while it is audited. ML-KEM on x86-64 Linux only; elsewhere `CANNOT
    VERIFY`. SECURITY.md and LIMITS.md say the rest.
- **FN-DSA: Falcon's emulated floating point, checked exactly (`--audit-fndsa`,
  draft track).** Clean builds of Falcon compute binary64 with integer code
  and export it as functions. Where a library does, six new stages hold each
  function to an exact reference (`pq_verify/fndsa_fpr.py`):
  - `fpr_scaled`, `fpr_add`, `fpr_mul`, `fpr_div` and `fpr_sqrt` to the exact
    result, rounded to nearest with ties to even, in rational arithmetic;
  - `fpr_expm_p63` to the reference's ApproxExp, bit for bit.

  About 19,000 questions from Falcon's domain, sums and products built to fall
  exactly halfway among them, drawn from a seed the report records;
  `--fresh-seed` replays one. The reference is checked against this machine's
  IEEE-754 arithmetic, and ApproxExp against exp to 60 digits, before any
  answer is judged; if either check fails, the stages do not run.
  - **Three new mutants in PQClean's Falcon:** a tie rounded away from zero,
    truncation instead of rounding, and one ApproxExp coefficient one unit
    off. With each, PQClean's NIST KAT and test-vector outputs keep the
    SHA-256 its `META.yml` pins, and every other stage of the audit passes.
    CI requires each to fail the arithmetic stages it names and nothing else,
    and rebuilds both of PQClean's generators from the mutated tree to check
    the hashes (`tools/vendor_audit.py`, `"only"` and `"kat_unchanged"`).
  - **Not applicable** to builds on the CPU's floating point (AVX2, AArch64,
    liboqs on a CPU with AVX2), which export no `fpr_*`: one line in the
    report says so, and the stages are never counted as passed.
  - **Not checked:** the primitives Falcon inlines, the sign of a zero
    result, and the FFT. The sampler is the next entry's. LIMITS.md lists it
    all.
- **FN-DSA: the statistics of a library's signatures (`--audit-fndsa`, draft
  track).** A biased sampler still signs validly, so the sign stage cannot
  see it. A new stage, `sampler`, asks for 1,000 signatures
  (`--fndsa-signatures N`) of distinct messages under one key from the
  library's own keypair (`pq_verify/fndsa_stats.py`). It recomputes s1
  exactly for each and tests all the coefficients:
  - every signature valid;
  - centred on 0: a chi-square on the 2n per-coefficient means;
  - variance σ², over all the coefficients together;
  - symmetric;
  - the shape of the covariance: at each of the n/2 points of the FFT, the
    centred 2×2 covariance of (s1, s2) must be the identity times the
    variance. Falcon's sampler stretches no direction when it is right; a
    sampling tree that stretches some and shrinks others keeps the
    variance and shows here. The sums behind it are exact, each a
    Kronecker product.

  Each fails beyond 6 standard deviations; a correct library fails one about
  three times in 10^8 audits of FN-DSA-512 and twice in 10^8 of FN-DSA-1024.
  The report prints the z-scores, and the JSON report gives them under
  `sampler`. On PQClean's Falcon, 65 keys (56 of FN-DSA-512, 9 of
  FN-DSA-1024) stayed within 3.3 on the first three tests, and 11 within
  1.7 on the covariance.
  - **Three new mutants in PQClean's Falcon-512 fail it and nothing else**,
    with signatures that all verify:
    - a sign bit that is 1 with probability 136/256: 53 to 61 standard
      deviations of drift;
    - a σ 2% low: 21 to 27 below the expected variance, on the scale test
      alone;
    - the conditioning coefficient of `ffSampling`'s top level 0.5% too
      large: 26 to 37 on the covariance test alone, every other test within
      3.0 (10 keys).

    The vendor tool now also checks which of the stage's tests a mutant
    fails (`"sampler_checks"`).
  - **Not seen:** a defect that keeps the first two moments (a base sampler
    with one row of its table zeroed passes, measured), a covariance off
    only at particular coefficients, and a smaller bias than 1,000
    signatures resolve (about one point in the sign bit, half a percent in
    σ, 0.1% in the conditioning coefficient). It adds about 8 s to an
    FN-DSA-512 audit and 19 s to an FN-DSA-1024 one.
- **FN-DSA: constant-time signing (`--audit-fndsa ... --constant-time`,
  draft track).** Signing runs under Valgrind memcheck with the secret key
  and the signer's randomness secret, the nonce excepted
  (`pq_verify/ct_fndsa.py`; CONSTANT-TIME.md, section 8). Falcon's signer
  branches on secret-derived values by design, and no Falcon implementation
  declares anything public. So each branch is matched instead, by its
  function, inlined or not, and the text of its source line, against the
  sites the signer takes by design: the sampler's rejection, BerExp's lazy
  comparison, the norm bound, the encoder and the key's validity checks.
  These are listed, not judged. Any other branch, and any secret memory
  address, fails. A branch that cannot be matched, for want of debug
  information or of the source, is CANNOT VERIFY, as is a secret operand
  memcheck needs public that is neither (a vector shift's count). Key
  generation is not checked.
  - **PQClean's Falcon fails it at one site, at both sizes.** GCC 13.3, at
    every level from `-O1` to `-Os`, inlines `fpr_floor` into the sampler and
    compiles its branch-free select (`fpr.h:352`) into a jump on the
    centre's exponent, taken when |centre| < 1/2: 0.13% to 0.61% of the
    sampler's calls, depending on the key. liboqs's own Valgrind
    suppressions list the line as not yet analysed. The other ten sites are
    the by-design ones, which liboqs excuses for the same reasons. A
    whole-function exemption for the sampler would have passed it. clang 18
    emits no such jump.
  - **liboqs's Falcon and padded Falcon pass**, both sizes, running PQClean's
    AVX2 Falcon on the CPU's floating point.
  - **A fifteenth PQClean mutant fails constant time and nothing else:**
    `FPR_NORM64` shifting by 32 bits under an `if`, not a mask. Every other
    stage passes as on the unmodified code, and PQClean's KAT is unchanged
    (`"only"`, `"kat_unchanged"`). The vendor tool checks it adds exactly
    two findings, in `fpr_add` and `fpr_scaled` (`"leaks_added"`).
  - The FN-DSA rows, and liboqs's default build, now carry debug
    information (`-g`, which does not change the code); the Classic McEliece
    builds do not.
- **FN-DSA's exact polynomial products are about four times faster.** The
  Kronecker product behind s1, the key-generation checks and the covariance
  packs each coefficient in a 64-bit slot with `struct`, where every
  coefficient of the product fits in 62 bits, and falls back to the general
  packing where it does not. A test holds both to the schoolbook product.

### Changed

- **The source audit's log no longer says FAILED for checks that pass.** Each
  harness ends with a false assertion that must fail, to show that an input
  reaches the end; the log printed CBMC's word for that, FAILED, in every
  passing run. It now says `reach REACHED`, and `reach UNREACHED` where the
  assertion holds and the harness's passes would be vacuous. A run whose
  every failed property is a conversion recorded as a note says `NOTED`.
  The verdict, the JSON report and the CI checks are unchanged: they read
  CBMC's own result.
- **A harness that dies is noticed even if something holds its output open.**
  A process a harness had started could keep the harness's stdout open after
  the harness died, and pq-verify then waited out the whole per-answer limit
  (60 s by default) before reporting it. The harness's exit is now watched as
  well as its output.
- **The README's table of SARIF rules lists all of them.** `PQV008` (ML-DSA),
  `PQV009` (LMS/XMSS) and `PQV010` (C source) were emitted but not listed.
- **SECURITY.md names `--audit-source` among the audits that run vendor
  code.** CBMC only analyses the source, but the exhaustive test links the
  vendor's reduction code into a test program and runs it with the user's
  privileges. SECURITY.md's list of what executes the vendor's code left it
  out. A test now requires every `--audit-*` option that runs code to be named
  there.

## [2.17.4] — 2026-11-13

A maintenance release: pq-verify's page on PyPI, the Python versions CI
tests, the Action run on GitHub's own runner, and the Coq version the proofs
are checked with. pq-verify's checks are unchanged; no pinned result or exit
code changes.

### Fixed

- **Every link on the PyPI page led to a 404.** The README is also the
  package's description on PyPI, which resolves a relative link against
  pypi.org: all 47 of them, to AUDITS.md, LIMITS.md and the rest, led nowhere
  there. They now point at the files on GitHub. A test keeps the README free
  of relative links, and the link check follows the absolute ones to files and
  headings that exist.

### Added

- **The Action runs on GitHub's own runner in CI.** Only the command line ran
  in CI before, not the Action around it.
  `.github/workflows/action-selftest.yml` uses it as a workflow would: the NIST
  suites and an `--audit-so` audit of PQClean's ML-KEM-1024 NTT, built at the
  commit the vendor audits pin, after which the job checks the outputs and
  that the SARIF reached code scanning; then a hybrid transcript written to set
  the `verified` output through both of the runner's command forms, on the
  path where the Action stops early, before it writes any output of its own,
  so that the output is set only if the transcript set it.
- **Python 3.14** in CI's test matrix, the release workflow's and the
  package's classifiers.

### Changed

- **The docs name the Coq the proofs are checked with**: 8.18.0, the version
  Ubuntu 24.04 packages. CI fails if the runner's Coq is another, and a test
  keeps README, LIMITS.md and EVIDENCE.md naming the version CI checks.
- **v2.17.3 has its own Zenodo deposit**,
  [10.5281/zenodo.24159905](https://doi.org/10.5281/zenodo.24159905).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.17.1's.

## [2.17.3] — 2026-11-12

A bug-fix release, from asking what a misbehaving vendor can do to what
pq-verify shows and to the audit's own memory. Text from a vendor's file
could act on the terminal and the CI log instead of appearing in them: the
exit status and the reports were right, but what a person read could say
otherwise. And a library that wrote a few bytes outside a buffer it was given
went unreported unless it crashed, so a library with that defect could be
`VERIFIED`. No pinned result changes. `--acvp-all` reads no vendor input and
loads no vendor library, so neither affected it. The release also fixes a
traceback where no C compiler is installed, and makes the README's claims
about proofs and requirements as exact as LIMITS.md's.

### Fixed

- **Text from a vendor could act on the terminal and the CI log.**
  `--verify-response`, `--verify-hybrid` and `--audit-harness` print strings
  the vendor wrote: the implementation it names, the hash it asserts, an
  identifier that did not match. Printed raw, an escape sequence could erase a
  line, print `RESULT: VERIFIED` and hide the real verdict, and a line break
  followed by `::`, or `##[` anywhere in a line (the runner's older form,
  which it still obeys), became a GitHub Actions workflow command: an error
  annotation reading VERIFIED, a mask over `FINDINGS PRESENT` in the log, an
  output of the step. Those strings are now printed with their control
  characters escaped (`\x1b`, `\n`, `\u202e`) and `##[` written `##\x5b`, and
  the command line's output passes through a filter that does the same to
  whatever reaches it anyway and keeps any line from starting with `::`.
- **A library that wrote outside a buffer went unreported unless it crashed.**
  The ML-KEM, ML-DSA and SLH-DSA audits now give every buffer they pass the
  library 64 guard bytes on each side and check them after every call, as the
  HQC audit always has. A changed guard is a failed `bounds` stage, `FINDINGS
  PRESENT`: a library that signs correctly and then writes a byte just past
  the end of the signature was `VERIFIED` before. A passing audit's counts are
  unchanged, and its JSON report gains `bounds` (calls checked, and how many
  wrote outside a buffer). The SLH-DSA audit's 64 spare bytes after each
  buffer, never looked at, are gone; the guard bytes take their place and are
  looked at.
- **Without a C compiler, the self-suite and `--fndsa` ended in a
  traceback.** The engines are compiled at runtime, and a missing `gcc`
  raised out of the build helper instead of failing the build, so SECURITY.md's
  promise that checks needing an engine are reported as not run did not hold
  there. A missing compiler is now a failed build: `--fndsa` runs its other
  186 checks and names the native-engine check as not run, and the
  self-suite reports each engine as not built, in a run marked degraded.

### Changed

- **The README tells proofs from tests, as LIMITS.md does.** It said "the
  full implementation is proven byte-exact against NIST's own bytes" and that
  the NTT layers carry Coq proofs "for every input". Matching NIST's vectors
  shows agreement on those inputs, not a proof; the Coq proofs cover the
  forward NTTs and the modular reductions, over every input in range, as the
  algorithms are written in Coq. The README now says exactly that, and its
  `Proven` heading, over mostly test results, is now `Results`.
- **The README's other absolute claims are narrowed.** "Nothing in
  production negotiates bare ML-KEM" became what the hybrid checks need: a
  hybrid TLS group joins ML-KEM to ECDH, and ACVP's vectors do not cover how.
  HYBRID.md, the hybrid module and the demo notebook said it too, with "every
  deployment ... runs a hybrid group"; they now say what browsers and the
  large servers deploy.
  "It does not compute PQC" became "a verification tool, not a cryptographic
  library to deploy".
- **The quick start says what its commands need.** It said "Python 3.9+,
  `gcc`, and nothing else". The commands it lists need Python and the `[full]`
  packages, no compiler, except `--fndsa`, which builds one C engine; the
  self-suite needs `gcc` and `g++`. Requirements gains `--constant-time`
  (Valgrind with its headers, and a C compiler).
- **LIMITS.md** says what the guard bytes do not catch: a write past them or
  elsewhere, a read out of bounds, a use of freed memory.
- **SECURITY.md** lists the escaping fix under "Fixed in 2.17.3".
- The hint for a missing slh-dsa now says `pip install "pq-verify[full]"`,
  as the hints for kyber-py and dilithium-py do.

## [2.17.2] — 2026-11-09

A bug-fix release for the child process every library audit runs in. Four
bugs, each found by running a misbehaving stand-in library through it: the
report could bind a library that changed during the audit to its old hash; a
crash could be reported as a timeout, an hour late; processes a library
started outlived the audit; and a library could hold pq-verify past
`--audit-timeout`. The constant-time runs under Valgrind and the source
audit's exhaustive test had the second and third faults too. None changes a
pinned result: the pinned libraries do none of these things. No pinned
vector or exit code changes.

### Fixed

- **A library that changed during the audit could still be bound to its old
  hash.** pq-verify hashed the file before the audit and, after it, hashed
  only the files `/proc/self/maps` listed. That listing split each line at
  every space and kept only names containing `.so`, so a library in a
  directory with a space in its name, or named without `.so`, was never
  hashed again. Changed between the hash and the load, such a library was
  reported against the old hash: `VERIFIED`, though other bytes ran. The
  audited path is now hashed again after the run whatever its name, and a
  difference is `CANNOT VERIFY`; `artifact.loaded_objects` lists every mapped
  file that holds code, whatever its name or path.
- **A crash after the library started a process was reported as a timeout,
  after the whole `--audit-timeout`** (an hour by default). The process
  inherited the pipe the child reports through, so pq-verify never saw the
  pipe close. The child's exit is now watched directly: on Linux through a
  pidfd, which no other process can hold open, and elsewhere by polling its
  exit status.
- **Processes a library started outlived the audit, and pq-verify.** The
  timeout stopped only the child. The child now leads a process group of its
  own, and the group is stopped at the deadline, after a crash, and when the
  audit ends. Because a terminal's Ctrl-C or a kill aimed at pq-verify no
  longer reaches that group, the child ends it itself when pq-verify goes
  away. A `--audit-harness` harness leads its own group too, so a process it
  starts (a wrapper script's, say) is stopped with it. A process that leaves
  the group, as a daemon does, is out of reach; SECURITY.md says how a
  container covers it.
- **A library could hold pq-verify past `--audit-timeout`.** Messages from
  the child were read in pq-verify's main thread, and a read returns only
  once a whole message has arrived: a library that wrote part of one into the
  pipe made pq-verify wait for ever. Messages are now read on a thread of
  their own, and the deadline holds.
- **The same two faults in the programs that run vendor code outside the
  child**: the constant-time runs under Valgrind (`--constant-time`) and the
  source audit's exhaustive test. Their output was captured through pipes,
  so a process the vendor code started held a finished run open until its
  timeout, which was then reported, and lived on after it. They now run in a
  process group of their own and write their output to files, and the group
  is stopped when they end.

### Changed

- **LIMITS.md says what the before-and-after hash cannot catch**: a file
  swapped during the audit and put back before the second hash. SECURITY.md
  gives a container command with limits on memory, processes and CPU, which
  pq-verify does not set, and with the library mounted read-only.
- **v2.17.1 has its own Zenodo deposit**,
  [10.5281/zenodo.24080421](https://doi.org/10.5281/zenodo.24080421).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.17.0's.

## [2.17.1] — 2026-11-09

A bug-fix release. A harness audit (`--audit-harness`) could pass an invalid
input that the harness answered with a malformed reply. Every reply that
breaks the protocol now ends the audit CANNOT VERIFY; if you audited a
harness of your own with 2.17.0 or earlier, re-run it (Fixed, below).
`tests/fuzz_readers.py`, which found the bug, now covers every response
family and the harness protocol. No pinned vector, exit code or
vendor-library verdict changes.

### Added

- **`tests/fuzz_readers.py` covers every family the response reader scores,
  and the harness protocol.** Its response seed was one ML-KEM-512 answer
  set. It now also mutates ML-DSA-44, SLH-DSA-SHA2-128s and ML-KEM-768
  responses (NIST's own expected answers), two LMS responses signed with the
  responder's own key, and a fresh ML-DSA-44 prompt answered by
  dilithium-py, whose answers the reader computes itself.
  - A new harness target runs real `--audit-harness` audits through
    `tests/data/fuzz_harness.py`, the reference harness with one reply
    corrupted: unparseable, deeply nested, outputs of the wrong type, non-hex
    or missing values, over-long lines, a broken handshake, a refusal of a
    valid input, an acceptance of an invalid one. A reply that breaks the
    protocol must end the audit CANNOT VERIFY.
  - The run lists every VERIFIED-after-change result by kind of change, so a
    reviewer can check each kind is one the reader is documented to ignore,
    and `--only` picks targets. A seeded slice of each target runs in the
    test suite.

### Changed

- **v2.17.0 has its own Zenodo deposit**,
  [10.5281/zenodo.24040011](https://doi.org/10.5281/zenodo.24040011).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.16.0's.
- **The README's opening names only implementations pq-verify has
  audited.** It listed OpenSSL+OQS and HSM firmware among the implementations
  pq-verify verifies, and neither has been audited. It now names liboqs and
  Bouncy Castle and links the table of audited implementations. An HSM is
  checked through `--emit-prompt` and `--verify-response`, as the README says
  just above.

### Fixed

- **A harness audit could pass an invalid input on a malformed reply.** The
  edge-case runners read an ordinary exception from a backend as the library
  refusing the input: a pass for an invalid input, a failure for a valid one.
  Two reply shapes raised one instead of ending the audit: outputs that were
  not an object (a list, a string or a number: AttributeError) and JSON
  nested past the parser's depth (RecursionError). A harness that answered
  an invalid encapsulation key that way audited VERIFIED 1,488/1,488 with
  ML-KEM-512. Every reply that is not the protocol's now ends the audit
  CANNOT VERIFY, as the module's own rule says.
  - Found by the fuzzer's new harness target. Run on the old code, it found
    12 such audits in 60: six VERIFIED, four FINDINGS PRESENT that blamed
    the library for refusing a valid input, and two tracebacks.
  - The same replies elsewhere in an audit, and a handshake whose
    `functions` is not a list, escaped as a traceback instead of a result.
  - A reply line over 1 MiB is a protocol break and is not buffered; a real
    reply is tens of kilobytes.
  - No pinned harness result changes: Crucible's harnesses for Go and CIRCL,
    and pq-verify's own for Bouncy Castle, send no such reply.
  - If you audited a harness of your own with 2.17.0 or earlier, re-run it.
    A result changes only if the harness sends one of these replies, and
    then it is CANNOT VERIFY with the reply named.

## [2.17.0] — 2026-11-07

A feature release, and a correction. Bouncy Castle's Java provider
(`bcprov-jdk18on` 1.86) is audited for ML-KEM and ML-DSA through a
Crucible-protocol harness that pq-verify now ships, and is pinned in CI with
five planted bugs, each caught: ML-KEM 4,755/4,755 and ML-DSA 1,368/1,368.
`--audit-dsa` and harness audits check every one of the twelve HashML-DSA
verifiers, where NIST's sigVer vectors hold a valid signature for only three
per parameter set; a verifier that encodes SHA3-512's OID as SHA2-512's passes every NIST and
Wycheproof vector and fails only this check. The GitHub Action now installs
the pq-verify of its own release. The correction: the documentation said an
audited library is kept out of the memory where its verdict is decided. It
never was, and the README, SECURITY.md and LIMITS.md now say what the child
process does and does not protect (Fixed, below). No pinned vector, exit
code or vendor-library verdict changes.

### Added

- **Bouncy Castle's ML-KEM and ML-DSA are audited, and pinned in CI.** The
  audited jar is `bcprov-jdk18on` 1.86 from Maven Central, pinned by sha256.
  It is audited through pq-verify's own Crucible-protocol harness,
  `pq_verify/harness/bouncycastle/PqvBouncyCastle.java`. The harness ships in
  the package, so anyone can audit their own jar:
  `--audit-harness "java -cp bcprov.jar PqvBouncyCastle.java" SET`.
  - The harness feeds NIST's seeds and randomness through the API users
    call, and reads keys with Bouncy Castle's own constructors, so its
    FIPS 203 key checks are what the invalid keys meet.
  - It sends each ML-DSA M′ to the entry point that can express it:
    `MLDSASigner` with the context, `HashMLDSASigner` for SHA2-512, or
    `MLDSAEngine`'s internal functions. Its handshake names the jar it
    loaded, with its sha256.
  - ML-KEM-512/768/1024: 1,489, 1,500 and 1,766 checks, all passed, none not
    applicable.
  - ML-DSA-44/65/87: 422, 462 and 484 checks, all passed. The cases not
    applicable are external μ and the edge cases with a 256-byte context.
  - Five mutants are all caught. Each recompiles one class from Bouncy
    Castle's own 1.86 sources with a planted bug. One, HashML-DSA
    verification hashing zeros, passes every NIST and Wycheproof vector;
    only the pre-hash round trip catches it.
  - Crucible's own Bouncy Castle harness could not have served. It ignores
    the protocol's randomness, and it answers `valid` as `true` or `false`,
    which pq-verify cannot score.
- **Harness audits check every pre-hash function's verifier**
  (`preHashVerify`), as `--audit-dsa` does. A harness may send a HashML-DSA
  M′ to its library's own pre-hash code, so through a harness that takes M′,
  each of the twelve is signed and must verify. Through one that signs M with
  an empty context, the 12 checks are not applicable, so CIRCL's ML-DSA rows
  count 12 more per set. The reason given for edge cases a harness cannot be
  sent now names 256-byte contexts.
- **`tools/harness_audit.py` audits Java harnesses.**
  - The library jar is fetched from its pinned URL and checked against its
    pinned sha256 on every use.
  - A java row's mutants are rebuilt from its pinned sources jar, into a
    copy of the jar without its signature files.
  - CI runs them on the runner image's JDK 21.

- **`--audit-dsa` checks every pre-hash function's verifier**
  (`preHashVerify`), as `--audit-slhdsa` does. For each of the twelve
  pre-hash functions FIPS 204 approves, the library's own HashML-DSA
  verifier must accept a signature the library made with it.
  - NIST's ML-DSA sigVer vectors hold a valid pre-hash signature for only
    three of the twelve per parameter set, and five (SHA2-256, SHA2-512,
    SHA2-512/224, SHA3-384 and SHA3-512) have none in any set. So a verifier
    that encodes one of the other nine wrongly passes them all. Their sigGen
    vectors cover all twelve, so a wrong signer was already caught.
  - The check needs the library's own HashML-DSA verifier, as mldsa-native
    has. Where pq-verify reaches pre-hash verification only through
    `verify_internal`, it builds M′ itself, which NIST's sigVer vectors
    already check, so the check is not applicable, with the reason.
  - mldsa-native and both liboqs mldsa-native backends pass it, 12/12 per
    set: 1,542/1,542 and 1,548/1,548 each. pq-crystals ref, PQClean and
    liboqs's OQS API count 36 more checks not applicable.
  - A new mldsa-native mutant, verification encoding SHA3-512's OID as
    SHA2-512's, passes every NIST and Wycheproof vector; only this check
    fails it.
  - The JSON report names a failed round trip by its hash function, and
    AUDITS.md's ML-DSA table gains an "every pre-hash verifies" column.

### Changed

- **v2.16.0 has its own Zenodo deposit**,
  [10.5281/zenodo.24026070](https://doi.org/10.5281/zenodo.24026070).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.15.0's.
- **CI's reference dilithium-py is 1.5.1** (`constraints-reference.txt`),
  the release with the fix for 1.4.0's repeated-hint-index defect. The
  edge-case run against pq-verify's own references now reports no finding,
  and `tools/doctor.py` no longer warns. The 1.4.0 entry stays in
  `KNOWN_REFERENCE_DEFECTS`, which matches its own version only, so a run
  against 1.4.0 still names the defect. Five tests relied on the installed
  1.4.0. Four now make dilithium-py accept the three signatures 1.4.0
  accepted, so how a known reference defect is reported stays tested. The
  fifth, a Crucible harness audit, expects VERIFIED under 1.5.1, and the
  reference harness gains a `repeated-hint` fault that decodes hints as
  1.4.0 did, which the harness audit must catch. A new test holds the pinned
  version to every ML-DSA edge case.
- **The GitHub Action installs the pq-verify of its own release.** With
  `version` empty it installed the newest release on PyPI, so a workflow
  pinned to `@v2.16.0` ran whichever pq-verify was newest that day. It now
  reads the version from its own `pyproject.toml`, so a workflow pinned to a
  release of the Action runs that release's pq-verify. If the Action's own
  release cannot be installed, the step fails and says how to choose another.
  - **This starts with 2.17.0.** v2.16.0's Action, and every earlier one,
    still installs the newest release; on those, set `version` explicitly,
    for example `version: '2.16.0'`.
  - `version: latest` keeps the old behaviour, and its description now says
    what that costs: the code that audits your library can change at any run
    without your workflow changing.

### Fixed

- **The README, SECURITY.md and `pq_verify/isolate.py` said an audited
  library is kept out of the memory where its verdict is decided.** It never
  was. The child process runs the whole audit beside the library, scoring
  included, and the parent takes the verdict the child sends back. The child
  contains crashes and hangs, nothing more: a library that corrupts memory,
  or is built to deceive the audit, can change its own verdict. All three now
  say so, and that a binary you do not trust belongs in a container or a VM.
  SECURITY.md's list of the audits that run the vendor's code now names all
  nine, and `--audit-timeout`'s help says that with `--audit-harness` it
  limits each answer (default 60 seconds), not the whole audit.
  - The same warning now stands where an auditor starts: in the README above
    the first audit command, and in the Action's `library` input and the
    README's CI section. In CI the library runs with the job's permissions
    and secrets, so never audit a pull request's build under
    `pull_request_target`.
  - LIMITS.md says what this means for a result: a library written to
    deceive the audit can make it report a pass, in the JSON and the SARIF
    alike, and a container does not prevent that, since it protects the
    machine, not the verdict. What helps: `--audit-harness`, which scores in
    pq-verify's own process; a build from source you reviewed; or the
    prompt/response path, which runs none of the vendor's code.
- **The README's Bouncy Castle row read like failures.** "422 / 462 / 484"
  were three parameter sets' counts, where every other row's "/" means
  passed out of total. The row and AUDITS.md's summary now give the sums,
  4,755/4,755 for ML-KEM and 1,368/1,368 for ML-DSA. They also name what the
  harness protocol cannot carry: external μ and 256-byte contexts.
- **The README promised "deterministic output".** A report carries the time
  it is written, so no two are identical. The line now says what is pinned:
  the vectors, by SHA-256, and the audited library, which a report names by
  its SHA-256.
- **The README said every ML-DSA declassification's value is checked.** It
  is checked wherever the public key and signature determine it. Where they
  determine nothing, as for a rejection flag, it cannot be; the site, the
  length and the place in the attempt still are, as CONSTANT-TIME.md says.
  The paragraph now says so, and why memcheck and the declassification log
  need each other.

### Documentation

- **"Independent audits" is now "Implementations pq-verify has audited"**,
  as the README's section and AUDITS.md's title. The old title could be read
  as audits of pq-verify by third parties.
- **The README's "What you get" table** says the default run's 624 SLH-DSA
  vectors are keyGen and sigVer.

## [2.16.0] — 2026-11-07

A feature release: `--audit-slhdsa` audits an SLH-DSA library (FIPS 205)
through its own entry points. Every pinned NIST ACVP vector runs over the
internal, pure and pre-hash interfaces, and key generation runs seeded and
through the library's own random-bit generator. Each refusal is offered a
signature that one way of losing the check would accept, and each of the
twelve pre-hash verifiers must accept a signature made with it, which NIST's
vectors check for only two of the twelve. slhdsa-c, the implementation
PQClean's retirement notice names, passes 1,740/1,740, and liboqs 0.16.0's
SLH-DSA, through its public API, 2,088/2,088; both are pinned in CI with 21
planted bugs, each caught. The Action takes `audit: slhdsa`. The
constant-time report's division list now covers RISC-V and calls to the
compiler's division routines, and says when it could not be made. No pinned
vector, exit code or vendor-library verdict changes.

### Added

- **`pq-verify --audit-slhdsa PATH SET`: an SLH-DSA library (FIPS 205),
  through its own entry points** (`--slhdsa-symbol ROLE=SYMBOL`,
  `--symbol-prefix`; `pqverify_audit_slhdsa` in the Python API).
  - Every pinned NIST ACVP SLH-DSA vector for the set (ACVP-Server
    `112690e`). keyGen runs seeded, and again through the library's own
    random-bit-generator callback: NIST's seeds are served as one stream,
    and exactly 3n bytes must be drawn, however the requests are split.
    sigGen and sigVer run over the internal, pure and pre-hash interfaces,
    each through the library's entry point for it, byte-exact.
  - Each of the twelve pre-hash functions' verifiers must accept a
    signature the library made with it. NIST's sigVer vectors hold a valid
    pre-hash signature for only two of the twelve per parameter set, so a
    verifier hashing wrongly for the other ten passes them all.
  - The library must refuse a 256-byte context and an unknown pre-hash name,
    signing and verifying, and fail key generation when its generator
    fails. Each refused verification is offered a signature that one way of
    losing the check would accept, after the library has accepted it where
    it belongs, so a refusal is evidence and not a call that would have
    failed anyway.
  - liboqs's SLH-DSA is audited through its public API: the pure algorithm
    and the twelve HashSLH-DSA algorithms for the set (`OQS_SIG_slh_dsa_*`),
    with randomness through liboqs's own RNG hook, sizes through
    `OQS_SIG_new`, and the internal interface through the slhdsa-c functions
    liboqs exports. The convention is chosen from the library's exports.
  - A case the API cannot express is not applicable, never a pass, and an
    ambiguous entry point is never guessed. JSON
    (`pq-verify/slhdsa-audit-result`) and SARIF reports are bound to the
    library's sha256.
- **slhdsa-c, the SLH-DSA implementation PQClean's retirement notice names,
  is pinned and re-audited in CI** (`4745143`, 2026-11-04), all twelve
  parameter sets: 1,740/1,740, and thirteen planted bugs caught. One makes
  pure verification accept a 256-byte context, which slhdsa-c reads as "no
  context"; only an internal signature shows it. Another verifies SHA3-512
  messages with SHA3-384 and passes every NIST vector; only the pre-hash
  round trip fails it.
- **liboqs 0.16.0's SLH-DSA is pinned and re-audited in CI**, all twelve
  parameter sets through its public API: 2,088/2,088, and eight planted bugs
  caught, seven in liboqs's wrappers and one in its copy of slhdsa-c (which
  it vendors at `a0fc1ff`, 2025-07-22).
- **The GitHub Action's `audit` input takes `slhdsa`**, with `param-set`.
  It needs pq-verify 2.16.0 or later: with `version` set to an older
  release, an `slhdsa` audit fails with exit 2 and no report.

### Changed

- **v2.15.0 has its own Zenodo deposit**,
  [10.5281/zenodo.23633637](https://doi.org/10.5281/zenodo.23633637).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.13.0's.
- **The research and classical engines' documents move into `docs/`**:
  CFL.md, DQBF.md, ECC.md and SEA.md, with REPINNING.md. The root keeps the
  post-quantum documents. Links, the source distribution's manifest and the
  report text that names them follow.
- **README**: the section on paid audits moves below the technical ones.
- **The citation's title covers every track**: "pq-verify: Independent
  verification for post-quantum cryptography implementations", in
  CITATION.cff, the README's citation and its BibTeX entry, and as the
  command line's description. v2.15.0's Zenodo record carries the same title
  and the author's full name, Nicholas Clifford Maino, which CITATION.cff now
  gives too, so later deposits carry both.

### Fixed

- **CI's macOS job runs on `macos-15`.** GitHub retired the `macos-14` image
  on 2026-11-02; since then the job was cancelled before any runner took it, so
  nothing ran on macOS.
- **AUDITS.md's ML-KEM table mixed one parameter set with three.** Its
  NIST-vector columns showed one set's counts (80 checks), beside edge cases
  and accumulated checks counted over all three, so each result read
  80 + 4,320 + 3. NIST's vectors run in every set, and the columns now count
  all three, as the ML-DSA table's do: 240 + 4,320 + 3 for each library that
  passes. The summary rows and the README agree: mlkem-native passes
  240/240, and PQClean 210/240, accepting all 30 of NIST's invalid keys. The
  recorded counts, which CI checks, are unchanged.
- **"All 1566 pinned NIST ACVP vectors" left out 624.** SLH-DSA's sigGen
  vectors are pinned too, and pass, but run only with `--slhdsa-siggen`. The
  README and EVIDENCE.md now say 1,566 is the default run's count.
- **AUDITS.md says what its Result columns count**: the conformance checks
  over all three parameter sets. Constant time is judged beside them, and a
  row is VERIFIED only if it passes too, where it can be judged.
- **The demo notebook could not run.** DEMO.ipynb's cells had lost their
  line breaks, so its install cell was one line the shell could not parse,
  and its first Python cell a syntax error. The breaks are back, and a test
  checks that every cell keeps them and that every code cell compiles. Run
  end to end on Ubuntu 24.04 with pq-verify 2.15.0 from PyPI, the notebook
  gives what its comments say: 160/160, 1566/1566, 52/52, the reference
  Kyber verified, and its sabotaged copy rejected by two of the three checks.
- **The demo's negative control said a KEM test passes on the sabotaged
  Kyber.** Kyber's own test fails on it, and the cell now says so. The demo
  also pinned the Action to `@v1`, which the README says not to do, and said
  pq-verify does not check constant time. It now pins `@v2.15.0` and
  describes `--constant-time`.
- **The documented installs for the full self-suite left out
  CryptoMiniSat.** The README, the demo and core.py's usage notes installed
  Coq alone, which leaves one check skipped and the run degraded; CI's full
  profile installs both. The README's minimal install promised about 149
  checks, where CI's minimal profile runs 139, and QUICKSTART said `[full]`
  brings `sympy` for the parameter estimator: it is for Engine 6, and
  `[full]` brings `slh-dsa` too.
- **The README said every audited project verifies clean.** Its audit table
  names three with findings: PQClean's ML-KEM accepts NIST's invalid keys,
  xmss-reference has two key-state defects, and the HQC submitters' AVX2
  Reed–Muller decoder has two defects. The README now says so, and no longer
  counts the projects ("eight" was out of date). AUDITS.md's summary said
  its one finding was PQClean's; that holds for its table, and it now points
  to the other two further down.
- **dilithium-py's hint fix has been released.** The README said
  `--edge-cases` reports one finding, a defect "fixed upstream, not yet
  released". dilithium-py 1.5.1 contains the fix, and with it, the version
  `pip install "pq-verify[full]"` installs today, the run reports none. CI
  still pins 1.4.0, where the finding stands; the README and the report's
  note on the defect now name 1.5.1.
- **The constant-time report's division list missed divisions.** The list,
  a reviewer's check for the KyberSlash class that memcheck cannot see,
  matched x86's and ARM's division instructions only: on RISC-V it missed
  `divu`, `divuw` and the `rem` family, and it missed every call to the
  compiler's division routines (`__aeabi_idiv`, `__udivdi3`, ...), which
  stand in for a division instruction where the processor has none. It now
  matches by the library's architecture (x86, x86-64, ARM, AArch64 and
  RISC-V) and counts those calls. A list that could not be made (another
  architecture, no objdump, or objdump failing) printed nothing, as an empty
  one did; the report now says "none in the library's code", or "not listed"
  with the reason, which the JSON carries as `divisions_not_listed`.
  Rebuilt at their pinned commits, mlkem-native, PQClean's ML-KEM and
  mldsa-native's hooked build still have none, as AUDITS.md records.

### Documentation

- **The README's Action section lists every mode and input.** It left out
  the `fndsa` mode and the `slhdsa`, `sarif-file`, `json-file` and `version`
  inputs, all in v2.15.0. It now lists them, and the `slhdsa` mode, which
  needs v2.16.0 or later; a test now checks the table against action.yml.
  Its section on paid audits now says SLH-DSA libraries are audited through
  their own entry points, as ML-KEM and ML-DSA libraries are.
- **AUDITS.md records PQClean's retirement.** PQClean is archived at
  `0586a82`, the commit its rows are pinned to. For each maintained
  implementation its notice names, AUDITS.md says whether it is audited
  here: all but Thomas Pornin's FN-DSA and libmceliece are.
- **EVIDENCE.md lists runs reproduced outside CI**, each with its commit,
  machine, toolchain and result. The first is the ML-DSA vendor audits,
  liboqs included, rerun on a Google Colab machine (AMD EPYC 7B12,
  Python 3.13.18): every row, mutant and constant-time result as recorded.

## [2.15.0] — 2026-10-25

A feature release: `--audit-source` checks an ML-KEM or ML-DSA library's own
C source, with nothing in it annotated. CBMC proves the NTTs, the NTT-domain
multiplication and the polynomial reductions free of undefined behaviour on
every input the standard allows, each output within its bound, and exhaustive
tests check what can be enumerated. CBMC's self-test and each solver the
proofs use must catch planted defects, each harness's end must be shown
reachable, and each exhaustive comparison must catch its control, or the run
is CANNOT VERIFY. On PQClean's ML-KEM-512, 768 and 1024 and ML-DSA-44, 65 and
87 at the pinned commit, every check passes, and CI requires each of 19
mutants to be caught. EVIDENCE.md maps each claim pq-verify makes to the
command that reproduces it and the CI job that re-runs it. No pinned vector,
existing report field, exit code or vendor-library verdict changes.

### Added

- **`--audit-source DIR`: CBMC and exhaustive checks of an ML-KEM library's C
  source** ([SOURCE-AUDIT.md](SOURCE-AUDIT.md)). Nothing in the library is
  annotated: each harness states only what FIPS 203 fixes, and pq-verify
  reads the prefix the library's names carry off its own headers.
  - CBMC proves `poly_reduce`, `ntt`, `poly_basemul_montgomery` and
    `poly_frommsg` free of undefined behaviour on every input FIPS 203 allows
    them, each with its output bound. Every loop is unrolled completely.
  - It also proves `ntt` and `poly_basemul_montgomery` never store a
    coefficient in an int16 it does not fit. They are checked against
    contracts for the two reductions.
  - An exhaustive test proves those contracts of the library's compiled
    `barrett_reduce` (all 65,536 inputs) and `montgomery_reduce` (all
    218,169,344 its contract admits), and checks the zeta table against FIPS
    203's definition.
  - CBMC's own self-test, a reachability control on each harness and a
    control on each exhaustive comparison must each catch a planted defect,
    or the run is CANNOT VERIFY.
  - CBMC models the two things C leaves implementation-defined that the
    reductions rely on, a right shift of a negative value and a narrowing
    conversion, as GCC and Clang do. Its self-test pins that model, and the
    exhaustive test checks the compiler in use does the same. Either failing
    is CANNOT VERIFY.
  - A library that names a role otherwise is given the name with
    `--source-symbol ROLE=NAME`. One whose layout does not fit is CANNOT
    VERIFY, with what it lacks named.
  - Each CBMC run is limited to `--audit-timeout` seconds and 8 GB of address
    space, its solver capped the same.
  - A run that calls a function with no body in the files given is CANNOT
    VERIFY, naming it. CBMC takes such a call to do nothing, so an NTT
    defined elsewhere would keep its input's bounds and pass. A self-test
    control checks that CBMC still warns about such calls.
  - Nothing in the source may change what a harness means. CBMC directives
    and pragmas, the harnesses' reserved names, and inline assembly with an
    instruction in it, which CBMC skips without a warning, are each CANNOT
    VERIFY, with file and line. The screen reads every file the checks
    compile and every header those include. `params.h` must give FIPS 203's
    n, q and message length.
  - Findings carry file and line in the JSON report and in SARIF (rule
    PQV010).
  - On PQClean's ML-KEM-512, 768 and 1024 at the vendor audits' pinned
    commit, every check passes. One note: `barrett_reduce` relies on
    two's-complement wrapping, implementation-defined in C, for the 2,285
    inputs with |a| ≥ 31,626.
  - CI (`vendor-audits.yml`, `tools/source_audit.py`) re-runs the three sets
    and requires each of seven mutants to be caught: an out-of-bounds write,
    a butterfly without its reduction, an int32 overflow, a truncated
    reduction, a wrong zeta, `poly_frommsg` reading bits in the wrong order,
    and the NTT's body hidden, which must be refused.
- **`--audit-source` reads ML-DSA too** (FIPS 204), in PQClean's
  `crypto_sign/ml-dsa-*/clean` layout; the scheme is read off `params.h`.
  - CBMC proves `ntt`, `invntt_tomont`, `poly_pointwise_montgomery`,
    `poly_reduce` and `poly_chknorm` free of undefined behaviour and int32
    overflow on every input FIPS 204 gives them, the first four with their
    output bounds. That `poly_chknorm` decides exactly is not proved: none of
    the solvers tried (MiniSat, CaDiCaL, Z3) settled that equivalence over 256
    coefficients in reasonable time. The NTTs and the multiplication are
    checked against `montgomery_reduce`'s contract.
  - That contract is proved of the library's C. CBMC, with Z3, proves the
    bound on every input in {−2³¹q, …, 2³¹q − 1} and that
    f(a + 2³²) = f(a) + 1; the exhaustive test checks the congruence on every
    low word. Together they give it on every input.
  - The exhaustive test also checks `caddq` on all 2³² inputs and `reduce32`
    and `freeze` on every input their contract allows (2³² − 2²² of them),
    the zeta table against FIPS 204, and `power2round`, `decompose` and
    `use_hint` against FIPS 204's own algorithms on every r in [0, q).
  - The NTTs' proofs are split by property, each part its own sliced CBMC
    run, with every property checked against CBMC's own list so none is
    dropped. A multiplication whose operands' types bound it, such as an
    int32 by an int32 in int64, is decided from CBMC's typed program. Runs
    go side by side only as far as the machine's memory holds them.
  - CBMC's model pin also covers an int64 right shift and a uint64-to-int32
    narrowing.
  - On PQClean's ML-DSA-44, 65 and 87 at the pinned commit, every check
    passes. Its comments on `montgomery_reduce` and `reduce32` are each off
    by one at one end, as pq-verify's Coq proofs already show; no caller is
    affected.
  - CI runs one job per scheme and ML-DSA parameter set, and requires each of
    12 ML-DSA mutants to be caught. One, `montgomery_reduce` truncating t·q
    to 32 bits, keeps the bound and the shift property CBMC proves and breaks
    only the congruence, which the exhaustive test catches: neither half of
    that proof is enough alone.
- **The source audit's proofs run with Kissat and Z3, and each solver must
  catch a planted defect.**
  - The NTT and pointwise proofs, ML-KEM's NTT included, run with Kissat
    4.0.4: on the same six formulas it took 19 minutes where CaDiCaL took 38,
    in less than half the memory. `montgomery_reduce`'s proof runs with Z3,
    and the rest with CBMC's built-in MiniSat.
  - ML-DSA's audit needs Kissat and Z3, and is CANNOT VERIFY without them,
    before it runs anything. ML-KEM's runs its NTT with MiniSat when Kissat is
    missing. Each check in the report names the solver that ran.
  - The self-test runs a planted out-of-bounds write through Kissat and Z3,
    and each must report it; each harness's reach check runs with the job's
    own solver. A solver that cannot find a planted failure, such as one that
    always answers UNSAT, makes the run CANNOT VERIFY.
  - CI builds Kissat at the commit of its 4.0.4 release; Ubuntu does not
    package it.

### Documentation

- **[EVIDENCE.md](EVIDENCE.md): each claim and how to check it.** Every
  claim maps to the command that reproduces it, the CI job that re-runs it,
  what it is pinned to, and what it does not show. The documentation guards
  (every flag shown exists, every file named exists, every link resolves) now
  cover it and SOURCE-AUDIT.md too.
- **AUDITS.md's header was wrong.** It said every result came from pq-verify
  v2.6.4 on 2026-08-08, but only its first sections did: the symbol audits,
  the BoringSSL cross-check and the negative control, which CI does not
  re-run. The pinned vendor tables come from `tools/vendor_audit.py`, which
  CI re-runs with the current code on every change to the audit code and
  weekly.

## [2.14.0] — 2026-10-24

A feature release for the research and classical tracks, whose engines now
decide exactly and certify their answers. DQBF is decided exactly, and each
answer's certificate is checked. The CFL front end parses a real grammar and
decides its obligations through the DQBF stage. Elliptic-curve point counts
carry certificates, at any size for j = 0 and 1728 and up to 2³²⁰ for other
curves by Schoof–Elkies–Atkin, which counts P-256 to its published order.
Self-suite checks that passed whatever they found, post-quantum ones among
them, now fail when their claim is false; there are still 160. Native JSON
reports name the pq-verify that wrote them (schema 1.2), and gain fields but
lose none. No pinned vector or exit code changes, and no verdict on a vendor
library depended on the rebuilt engines.

### Added

- **Schoof–Elkies–Atkin point counting** (`pq_verify/sea.py`,
  [SEA.md](docs/SEA.md)). A general curve (j ≠ 0, 1728) from 2⁶⁴ to 2³²⁰ is now
  counted, where before it was CANNOT VERIFY. It uses Müller's canonical
  modular polynomials, computed mod p from q-expansions, and Elkies primes.
  For each Elkies prime l, the certificate holds a kernel polynomial and
  Frobenius' eigenvalue on it. `check_count` verifies that the polynomial
  divides the l-division polynomial and that Frobenius acts on its points as
  claimed, so t mod l follows from φ² − tφ + p = 0. A point separates the
  candidates left. The check uses nothing from the search.
  - Counted in pure Python, P-256 has its published order (58 s to count,
    14 s to check), and so do secp128r1, brainpoolP160r1, P-192 and P-224.
  - Elkies' formulas for the canonical polynomial are derived in docs/SEA.md, and
    were checked on 647 isogenies against Vélu's formulas.
  - Above 2³²⁰, a general curve is CANNOT VERIFY unless its order is
    published.
- **Every native JSON report names the pq-verify that wrote it**, as `tool`
  (its name and version) beside the schema, now `schema_version` 1.2. SARIF
  reports already did, in `tool.driver.version`.

### Changed

- **v2.13.0 has its own Zenodo deposit**,
  [10.5281/zenodo.23484320](https://doi.org/10.5281/zenodo.23484320).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.12.1's.
- The linear-algebra engines' pivot order was described as Markowitz. It is a
  static order by ascending column count, and the code now says so.
- **Engine 6's identity rows are named for what they check.** With Q
  defined as −(U′ + U²), Theorem 1 holds for any matrices U, U′ and U″
  (checked in exact arithmetic on unrelated random matrices), and so do
  Lemma 3 at rank 2 and Observation 4 for a companion-form U. Those six rows
  test the engine's arithmetic, not its periods, and are now named
  "Theorem 1 identity in the engine's arithmetic, rank 2 (10 samples)" and
  likewise at rank 4, rank-4 CY3 and rank 8, "Lemma 3 identity in the
  engine's arithmetic (rank 2)" and "Observation 4 identity in the engine's
  arithmetic (CY3, companion form)".
- Five self-suite rows are renamed for what they now check: 'Coq daemon
  startup' is 'Coq daemon rejects a false theorem', 'NTT Coq certificate
  emitted' is 'NTT Coq certificate rejects a wrong output', 'Coq certificate
  generation' is 'Coq batch certificate rejects a wrong zeta', 'Coq
  certificate generated' is 'Engine 6 Coq certificate rejects a wrong λ₂',
  and "Riccati U' = -U^2 - Q" is "Riccati inputs: U the Legendre periods'
  connection, U′ and U″ its derivatives". With the fixes above, 'B3:
  Near-singular curves' is 'B3: Small embedding degree', the SafeCurves case
  'near-singular mod 8380417' is 'embedding degree 6 mod 147457', and
  'Conjecture 7 + genus-2 residue theorem verified by coqc' is "Conjecture 7
  and Paper 7 Table 1 on this run's residues, verified by coqc". The two
  'Primitivity' rows are "Engine zetas are FIPS 203's: 17^BitRev7(i) mod q,
  17 of order 256" and "Engine zetas are FIPS 204's: 1753^BitRev8(i) mod q,
  1753 of order 512".

### Fixed

- **Elliptic-curve point counts were not always decided, and five curve rows
  could not fail.** The baby-step giant-step count did not use the quadratic
  twist, so some curves (j = 0 ones, among them) were left undecided. The
  curve audit's anomalous-trace rows passed whatever they found. Above
  p = 10¹⁴, a row passed that said only that SEA would be needed. The
  j-invariant, stability-margin and "Cubic analysis" rows passed
  unconditionally. `pq_verify/ec.py` now counts points exactly, each count
  with a certificate that `check_count` verifies from the curve alone
  ([ECC.md](docs/ECC.md)):
  - complex multiplication for j = 0 and 1728 at any size, which counts
    secp256k1 to its published order in a tenth of a second;
  - exact point orders on the curve and its twist (Mestre's method) for
    other curves below 2⁶⁴;
  - `verify_order` for a published order, P-256's for one.

  Other curves above 2⁶⁴ are counted by Schoof–Elkies–Atkin, up to 2³²⁰
  (under Added).
  Each curve's eight rows are now checks: the j-invariant against its
  definition, the point count and the twist's count, each certified, with
  #E + #E′ = 2p + 2, and the cubic count against complex multiplication.
  Point validation runs at every p, where before it ran only for p ≡ 3 mod 4.
  Anomalous curves are findings, as before; the near-singular finding is
  replaced by the embedding degree (below). The self-suite still has 160
  checks.
- **The cubic engine overflowed and accepted unreduced points.**
  - `cubic_solution_count` computed Sol₃ = p² + (p − 1)·B(a, b) in 64 bits,
    wrong past p ≈ 3 × 10⁹. It now computes in 128 bits and returns −2 when
    the count does not fit.
  - `find_decomp` searched √(p/3) values for p = a² + 3b²; it is now
    Cornacchia's algorithm, polylogarithmic, for any prime below 2⁶⁴.
  - Its integer square root returned wrong roots from (2³² − 1)², and near
    2⁶⁴ did not return.
  - `ecc_point_valid` accepted coordinates and coefficients outside [0, p),
    and an unreduced b gave the wrong right-hand side; it now rejects them.

  Its audit now checks B(a, b) against the Jacobi sum J(χ, χ) at 21 primes,
  and against complex multiplication at five primes of 41 to 63 bits. It
  checks kG against `pq_verify.ec` for k = 0 to 40; the old check only
  required 7G not to be the point at infinity.
- **The CFL front end checked nothing it named.** Its lexer dropped
  characters it did not know. Its parser ended a CONTEXT at REQUIRE's closing
  brace, so a DEFINE after a REQUIRE was lost, and raised IndexError on input
  that ended early. Its "prenex" step left nested quantifiers in place, so its
  QBFs were first-order formulas that nothing decided. Its router searched the
  whole formula for a field's name, and its dispatch solved five fixed systems
  whatever the specification said. Its six checks counted tokens, contexts
  and formulas. `pq_verify/cfl.py` now implements the language as
  [CFL.md](docs/CFL.md) defines it:
  - a lexer and a recursive-descent parser that report a line and column,
    and a checker that lists every problem;
  - each required property's obligation as a first-order formula with a
    correct prenex form, decided as a QBF by the DQBF stage, its certificate
    checked, and on the specification's model directly, which must agree;
  - routing by the parsed field, and dispatch to a check registered for each
    property, which must pass and must fail on an instance made wrong.

  Engine 6's CFL section runs the same stages, each Paper 7 property
  dispatched to its own check. The CFL benchmark passed unconditionally; it
  now checks that a hundred runs agree and that the AST survives a round
  trip, and the C build it can time (`PQV_CFL_SO`) is reported, not checked.
  The self-suite still has 160 checks.
- **The DQBF stage decided neither its clauses nor its quantifiers.** It
  turned each clause into an XOR equation with fresh variables that nothing
  else constrained, and solved for one assignment of every variable,
  universals included, so dependency sets played no part. Its answer of
  satisfiable said nothing about the formula. It gives that answer for
  ∀u ∃x(∅). x ⊕ u = 0 and for the four 2-clauses over two variables, both
  false, and it gave it for the Phase 4b module it checks, which is false
  too, while all seven of its checks passed. `pq_verify/dqbf.py` now decides
  a DQBF exactly, to the
  specification in [DQBF.md](docs/DQBF.md):
  - an XOR matrix by affine Skolem functions, which are complete there, from
    a linear system over GF(2) solved on `libpqv_gf2`;
  - one with clauses by universal expansion, each constraint instantiated
    over the universals it reads, and a CDCL solver, while the expansion has
    at most 2¹⁸ variables and clauses; beyond that it is CANNOT VERIFY,
    unless the XOR constraints alone refute it.

  Every answer carries a certificate that a checker apart from the solver
  verifies from the formula: Skolem functions checked against every
  constraint, equations of the Skolem system that sum to 0 = 1, or a RUP
  proof. An answer whose certificate fails is a CRITICAL finding, not a
  result. The module parser was a set of regular expressions: it took
  `parity="2"` (read as 0), skipped elements it did not know, accepted a
  dependency on an existential and stopped with a KeyError on a misspelled
  `deps`. It now parses the XML and refuses anything outside the format. The
  self-suite still has seven DQBF checks: `F2 linearizer`, `GF(2) solve` and
  `End-to-end pipeline` give way to `Phase 4b module decided`, `False
  formulas refuted` and `Tampered certificates rejected`, and `1000-var DQBF
  stress` decides a 1,000-variable formula planted to be true and checks
  its Skolem functions. The DQBF stage is on the research track, and no
  verdict on any library used it.
- **The self-suite's engine checks could pass without checking what their
  names claim.** None of this reached a verdict on a library:
  `--audit-so` judges an NTT with the known-answer and Freivalds checks, and
  the other audits through their own drivers. The self-suite still has 160
  checks, and all of them pass.
  - **Input the engines could not hold was dropped, not refused.**
    `zq_add_sparse` and `zq32_add_sparse` dropped a term whose variable was
    outside the system and added the rest of the row. No engine's init
    checked the variable count against what the engine holds, so a larger
    count wrote past its buffers. No caller read the code any init or add
    call returned. The engines now refuse both, and every init and add call
    raises `EngineInputError` on a refusal.
  - **An unsolvable answer counted as a pass.** The Kyber, Dilithium and
    twiddle butterfly checks counted a system the solver called
    unsatisfiable as no mismatch, so a solver that never found a solution
    passed all three. `10,000 keygen instances` skipped such an instance,
    though each of its systems has the secret as a solution. All four now
    fail on it.
  - **Three more checks could not fail on the case they name.**
    - `Deterministic output hash` reported the hash of 1,000 engine
      butterflies and passed whatever it was. It now has to equal the hash of
      the same butterflies computed in Python.
    - `B4: Anomalous-trace curves` passed as 0/0 when it found no anomalous
      curve. Each of its seven primes has one, so finding none now fails.
    - The cubic count was checked against itself. `cubic_solution_count`
      returns p² + (p−1)·B(a,b), `audit_cubic` compared it with that same
      formula, and `audit_curve`'s row passed whatever it was. Both now
      compare it with a count of x³ + y³ + z³ = 0 over F_p that does not use
      the formula: directly for small p, and through y² = x³ − 432, the curve
      the Fermat cubic is isomorphic to, for large p.
  - **The BSGS point count could be wrong, and its "cannot decide" was
    reported as a singular curve.** A point whose order was at most the
    number of baby steps left orders out of the candidates: over F₁₉ it
    counted 18 points on y² = x³ + 5, which has 27. When it could not decide,
    the curve audit reported "curve singular", passed, and dropped its Hasse
    check. `pq_verify/ec.py` replaces that count, with a certificate for
    every count (the elliptic-curve entry above).
  - **The ML-DSA full-NTT check was circular.** It compared 27 butterflies of
    pq-verify's own Python layer with the same formula, and sent one through
    the 32-bit engine. It now sends all 1,024 through that engine, 64 at a
    time since the engine holds 256 variables, as ML-KEM's 896 already go
    through the 16-bit one. A wrong output anywhere in any layer fails it.
    Its progress line said 7 layers and 896 butterflies, ML-KEM's numbers;
    it now says 8 and 1,024.
- **26 of the self-suite's 160 checks could not fail, 15 of them among the
  54 counted as post-quantum evidence.** A re-audit of every row found each
  passing whatever the code under it did. Each now fails when its claim is
  false, and for each a test breaks the code it is about and requires the
  row to fail, and fails on the code before this fix. There are still
  160.
  - **FIPS 205 sizes (12 rows)** checked the size table against arithmetic
    on itself (pk = 2n with n = pk/2, and sig > 10 pk). Each size is now
    checked against FIPS 205's formulas from Table 2's parameters, pinned
    separately, and against the lengths in NIST's ACVP keyGen vectors. With
    slh-dsa installed, its parameters must equal Table 2, and NIST's first
    keyGen vector of each set must come out byte-exact.
  - **All 3328 inverses in Z_3329** checked Python's own `pow(a, q - 2, q)`,
    which no defect in pq-verify could make fail. Every a now goes through
    the engine.
  - **The three Coq certificate rows** checked at most that a file
    pq-verify had just written existed. Each is now a control: the same
    certificate with one value wrong, which coqc must reject. The values are
    an NTT output, a zeta and λ₂. Without coqc the controls are skipped, as
    the certificates' verification already was, so a run without Coq passes
    three fewer.
  - **The Coq daemon wrote to coqtop and never read a reply.** 'Batch 16
    theorems' and 'Conjecture 7 via persistent Coq daemon' therefore
    accepted any theorem, true or false, and 'Coq daemon startup' was a
    hard-coded True. The daemon now reads coqtop's verdict on each theorem,
    up to a marker. A theorem counts only if coqtop proves it and finds it
    closed under the global context. The startup row is now a control that a
    false theorem is rejected, and the Conjecture 7 row has one too.
  - **CryptoMiniSat5 comparison** timed CMS5 on unit clauses and was a
    hard-coded True. CMS5 now decides the AES system and the first 100 of the
    GF(2) row's random systems, most of them unsatisfiable. Its verdicts
    must agree with the engine's, and each model is checked against every
    equation.
  - **Conformity rows.** 'Valid computation' checked the engine's valid
    flag, which is 0 only for ω = 0, on an input where it never is. The
    engine must now also refuse ω = 0. 'Conformity D(t)', one row per curve
    and three in the suite, checked that same flag. It now checks D against
    2u′ + 4u² with u = Δ′/(12Δ), from the discriminant itself.
  - **Riccati U′ = −U² − Q** (Engine 6, rank 2) counted a flag the engine
    sets to 1 unconditionally: the engine defines Q as −(U′ + U²). The row
    now checks what the equation rests on. The Legendre periods
    F(z) = ₂F₁(½, ½; 1; z) and F(1 − z) must satisfy (ω, ω′)′ = U(ω, ω′) with
    the engine's U, and the engine's U′ and U″ must equal central
    differences of its U and U′. The engine exports U, U′ and U″ for this
    (`period_legendre_connection`).
  - **Python CFL pipeline ×100** timed a deterministic function and
    repeated the parser's round trip. Each run now also takes a random
    one-character edit of the specification. The edit must be rejected with
    a line and column, or still be a specification that prints back to
    itself; anything else, a crash among them, fails the row. 40,000 random
    edits of the two specifications found nothing else.
- **Six more rows checked less than they said.**
  - 'GF(2) random systems' counted an "unsatisfiable" answer as verified
    without checking it, 874 of its 1000. 'Null-space enumeration' did the
    same, and compared the number of free variables only with the engine's
    own. Both now decide each system's consistency and rank by elimination
    apart from the engine, and check every assignment against every
    equation. 'Unique solution (full-rank)' now requires the pinned
    assignment.
  - 'NTT output matches FIPS 203 reference' and 'Dilithium NTT matches FIPS
    204 reference' compared two Python transforms that share one zeta table.
    Both must now also equal the NTT's definition, computed without
    butterflies or the table: f mod X² − ζ^(2·BitRev7(i)+1) for ML-KEM, and
    f(ζ^(2·BitRev8(i)+1)) for ML-DSA.
  - 'Correct NTT passes' (Freivalds) checked the engine's NTT only with a
    Freivalds check that shares its zeta table. The NTT must now also be
    FIPS 203's, by the definition.

- **The near-singular finding is gone.** It flagged a curve HIGH when
  |4a³ + 27b²|/p < 0.01, but over F_p a curve is singular or it is not, and
  that ratio depends on which integers stand for a and b. In its place the
  curve audit checks the embedding degree, SafeCurves' transfer criterion: a
  HIGH finding when the largest prime-order subgroup's k = ord_ℓ(p) is at
  most (ℓ − 1)/100, checked up to k = 100 (docs/ECC.md). 'B3: Near-singular
  curves' is now 'B3: Small embedding degree': ordinary curves with k = 1, 3,
  4 and 6, each found by search and counted with a certificate at run time,
  and two controls with k in the tens of thousands. The SafeCurves case
  'near-singular mod 8380417' is now 'embedding degree 6 mod 147457'. Where
  #E cannot be factored within a step limit, an INFO finding says the degree
  was not checked (`pq_verify.ec.largest_prime_factor`).
- **The Engine 6 Coq certificate stated integers fixed in this file,** and
  its "genus-2 residue theorem" was a + b − b − a = 0. It now states the
  residues this run computes exactly (SymPy). Conjecture 7 is stated on the
  mirror quintic's residues, and the genus-2 residues, computed from the
  engine's own M(z) with SymPy's exact derivative, must equal Paper 7's
  Table 1. The residue theorem stays, described for what it is: true of any
  connection of that shape. The daemon's Conjecture 7 row uses the same
  residues, and without SymPy the three rows are skipped.

- **The five zeta rows tested no implementation.** 'ζ^256 ≡ 1 mod q',
  'ζ^128 ≢ 1 mod q (primitive)' and '128 distinct twiddle factors' applied
  Python's pow to pq-verify's constant 17, and the two 'Primitivity' rows did
  the same for 17 and 1753. The 16-bit and 32-bit engines now export the
  zeta tables their NTTs and Freivalds checks use. The three twiddle rows
  check the 16-bit engine's: its root has order 256, and it holds each of the
  root's first 128 powers once. The two primitivity rows compare each
  engine's table with ζ^BitRev(i) mod q, computed apart from the engine for
  FIPS's ζ = 17 and ζ = 1753, and keep the order checks. That ties the tables
  to the standard's definition, given its ζ: a different root of the same
  order would leave every table consistently wrong, and only the standard's
  text says 17 and 1753.
- **A small trace was a HIGH finding where it carries no attack.**
  "Near-anomalous" fired for every |t| ≤ 2, and two of the self-suite's own
  curves were flagged for traces −1 and −2, which have no transfer attack. It
  is now a finding for trace 2 only (#E = p − 1, embedding degree 1). Trace 0
  is the supersingular finding, and trace 1 the anomalous one.

## [2.13.0] — 2026-10-19

A feature release. ML-DSA gains a constant-time check, judged against the
library's own declassifications, and HQC's Reed–Muller decoder is checked
against its own symmetries, with no reference decoder. Every constant-time
check now also sees a secret-indexed load whose value is discarded, which
memcheck missed before. No pinned vector or exit code changes. A verdict can:
the HQC audit has a new stage and the constant-time checks are stricter, so a
library that passed under 2.12.1 can fail under 2.13.0. Every recorded vendor
row and mutant reproduced. pq-verify's JSON reports gain fields and lose none.
`vendor_audit_template.py`, which had not worked since 2.8.1, now runs
`--audit-so` and writes its report.

### Added

- **Constant time for ML-DSA**: `--audit-dsa ... --constant-time` runs key
  generation and signing under Valgrind memcheck and judges them against the
  library's own declarations of what is public. Sign's rejection loop
  branches on secret-derived values by design, so a driver outside the
  library cannot tell those branches from a leak. The library is built with
  its declassifications compiled in and pq-verify's shim
  (`pq_verify/harness/ct`) in front of them, which logs each one with its call
  site and bytes. Every memcheck report fails. Every declassification must be
  at a site in the table for the pinned implementation, in its place in the
  attempt, and equal to the value the public key and signature determine
  wherever they do. On the accepting attempt that is the challenge, `w0`, `w1`
  and the signature; `w0` is recomputed as `Az − c·t1·2^d − 2γ2·w1`. A build
  without the declarations is CANNOT VERIFY, never a pass.
  [CONSTANT-TIME.md](CONSTANT-TIME.md) is the specification, revised where
  the proof of concept disagreed with it. mldsa-native `159509d` passes for
  all three sets. Six controls planted in it give exactly their specified
  results in the vendor audits. Every other pinned ML-DSA row records CANNOT
  VERIFY. The ML-DSA table in AUDITS.md gains a Constant time column.
- **HQC: the Reed–Muller decoder is checked against itself**, with no
  reference decoder (`--audit-hqc`, stage `rm-symmetry`). A maximum-likelihood
  decoder commutes with every symmetry of its code. So each built block is
  moved by eight random symmetries of the duplicated RM(1,7) code: an affine
  map of the seven position bits, a codeword added, the copies permuted. Each
  image must decode to the image of the block's own answer; ties are skipped.
  The idea is Lemma 5 of N. C. Maino, *Post-Selection Verification,
  Information Geometry, and Clifford Symmetries in Magic State Cultivation*
  (October 2026), there for a matching decoder's soft output. On its own it
  finds both defects in the submitters' AVX2 decoder (12, 8 and 8 blocks on
  HQC-1, -3 and -5) and three of PQClean's five Reed–Muller mutants, and it
  passes every correct decoder. It certifies symmetry, not correctness, and
  two mutants now hold its blind spots in CI through a new `passes` field:
  the tie rule, and a new tenth mutant whose every answer is the
  complementary codeword, a symmetric defect that rm-decode catches. The
  recorded HQC rows gain the stage; every earlier stage reproduced unchanged,
  and only the bounds counts grew, with the new calls.

### Fixed

- **`vendor_audit_template.py` had not worked since 2.8.1, and would have
  overclaimed if it had.** It called pq-verify's functions without importing
  them. They came from the standalone script its instructions said to
  `exec()`, and when 2.8.1 removed that instruction nothing replaced it. Run
  as documented, every audit stopped at "LOAD FAILED: name 'pqverify_load_so'
  is not defined", which blamed the library; from 2.10.0 its report also said
  2.9.0, whatever was installed. Importing them would not have been enough:
  three of its four checks ran pq-verify's own references (its native KEM
  pipeline, and NIST's vectors against kyber-py), in-process, and counted
  them toward the library's verdict. It is now a thin wrapper over
  `pq-verify --audit-so`: only the library's NTT is judged, in a child
  process with a timeout, and the JSON report is bound to the library's
  sha256. It refuses a library and symbol whose names `--audit-so` would
  read as the other scheme (ML-DSA's coefficients are int32, ML-KEM's
  int16). Tests run it against a C NTT, correct and corrupted.
  `sample_report.json`, its example output, was a 2.6.0 report in the old
  format; it is now 2.13.0's report for PQClean's ML-KEM-1024 NTT (3/3).
- **memcheck missed a secret-indexed load whose value is discarded**, in
  every constant-time check: ML-KEM's and Classic McEliece's too. By default
  Valgrind's translator deletes such a load before memcheck instruments it,
  though the processor still performs it, and it still leaks through the
  cache. ML-DSA's control 5 exposed it. Every run now commits each
  instruction's result (`--vex-iropt-register-updates=allregs-at-each-insn`),
  which keeps the load. Two weaker settings were rejected:
  `--vex-iropt-level=0` reported 7,527 false branches in liboqs's mlkem-native
  C backend, and `allregs-at-mem-access` keeps the load only while its
  register survives. The self-test now plants such a read and refuses a run
  that misses it. Every recorded ML-KEM and Classic McEliece row and leak
  mutant reproduced unchanged.
- **AUDITS.md misdescribed the AVX2 HQC decoder's `-O2` defect.** It does not
  return the wrong sign bit for every block: it sets the sign bit of every
  block it decodes, so it is wrong for every block whose answer has it clear
  (half of the 256 codewords; 0x00 decodes as 0x80). The defect, the fix and
  the KEM's failed round trips are as reported.
- The README's audit totals for mldsa-native, pq-crystals ref and PQClean
  ML-DSA predated the accumulated stage: 1,506, 1,338 and 1,068, as in
  AUDITS.md, not 1,503, 1,335 and 1,065.

### Changed

- **v2.12.1 has its own Zenodo deposit**,
  [10.5281/zenodo.23464836](https://doi.org/10.5281/zenodo.23464836).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.12.0's.
- **The all-versions DOI is given too**,
  [10.5281/zenodo.21739510](https://doi.org/10.5281/zenodo.21739510), for
  citing pq-verify rather than one release. It always resolves to the latest
  release, so it never lags. The README's citation section names it, and so
  do the project links in pyproject.toml; the link there that was labelled
  "Zenodo DOI" points to the companion paper, and is now labelled so.
  CITATION.cff only mentions it in a comment: cffconvert takes the first DOI
  under `identifiers` over the top-level `doi`, so listing it there would
  print this version beside a DOI that resolves to the latest release.
- SECURITY.md: 2.13.x is supported; 2.12.x joins 2.10.x and 2.11.x in getting
  security fixes only.

## [2.12.1] — 2026-10-19

A maintenance release. The release SBOM now describes the package, the CI
workflows are hardened, and the documentation is corrected. No check,
verdict, exit code or pinned vector changes. One JSON report label does:
`realigns_to` for the conformity gradient's checks, below.

### Security — the CI workflows

- **Every action in every workflow is pinned to a full commit SHA**, with its
  version in a comment. Before, only the release workflow and the Action
  were; a tag can be moved to someone else's code, a commit cannot.
  Dependabot keeps the pins current, now proposing a release only once it
  is seven days old.
- **No checkout leaves the job's token on disk** (`persist-credentials:
  false`), where any later step, a build dependency's install script
  included, could read it. The exception is the NIST vector watcher, which
  pushes its baseline; it says so explicitly.
- **Inputs reach scripts through the environment, never by template
  expansion**, which pastes them into the script before it runs. That
  covers the release workflow's version input. It also covers the vector
  watcher's report, which quotes NIST's upstream data and was pasted into
  JavaScript running with write access. The report's output delimiter is
  now random, so no line in it can end the report early.
- **No pip cache in the tests, release or SLH-DSA sigGen workflows.** Caches
  written on main were restored by the release run.
- The watcher's write permissions are its job's, not the whole workflow's.
  The vendor audits and the watcher limit concurrent runs.
- **A zizmor job** (pinned, 1.31.1) fails CI on any workflow finding, with
  its online audits on. Two unit tests hold the pins and the checkout
  settings in the regular suite too.
- **The release's SBOM step no longer runs an installer from syft's main
  branch.** anchore/sbom-action 0.24.3 pins syft's install script to the
  syft release it installs, 1.54.0; before 0.24.1 it fetched the script from
  main, inside the release job. The release's SBOM guard passes with syft
  1.54.0. The same update moved upload-artifact to 7.0.2, download-artifact
  to 8.0.2 and setup-go to 7.0.0.

### Changed

- **v2.12.0 has its own Zenodo deposit**,
  [10.5281/zenodo.23419951](https://doi.org/10.5281/zenodo.23419951).
  CITATION.cff, the README's DOI badge, its citation and its BibTeX entry
  name it, replacing v2.9.0's.
- The README's note on pinning the Action said `@v1` "is not maintained",
  which read as if `@v1` were the Action's tag. It now says to pin a full
  release tag or a commit SHA, and never `@v1`, which marks the first upload
  and does not move to new releases.
- SECURITY.md's supported versions stopped at 2.10.x, so 2.11 and 2.12 were
  not listed. 2.12.x is supported; 2.10.x and 2.11.x get security fixes only.
- The Action's SARIF upload uses github/codeql-action/upload-sarif 4.38.3
  (was 4.38.2).
- **The NTT side-channel direction moved to the PQC track.** The track table
  listed the research track's conformity-gradient engine as being realigned
  toward "correctness checks for NTT/FFT side-channel countermeasures", but
  that engine checks identities of D(t) in double precision and never runs
  an NTT. The direction now sits in the PQC row, beside the engines that
  verify the NTTs, and names its countermeasures: the masking and shuffling
  `--leakage` allocates. A masked NTT (run on each arithmetic share) and a
  shuffled one must still compute the FIPS 203/204 transform; nothing checks
  that yet. "FFT" is dropped: FN-DSA's FFT is used in signing, which
  pq-verify does not check. The conformity gradient now has no PQC target
  yet, as ARCHITECTURE.md's prose already said, and the JSON report's
  `realigns_to` for its checks says so.

### Fixed

- **The release SBOM was empty.** syft reads installed package metadata, not
  wheel archives, so the SBOM attached to 2.11.0 and 2.12.0, and attested,
  names a package "dist/" and nothing else. The release workflow now scans
  the unpacked wheel, so the SBOM names pq-verify at the released version,
  its licence and purl, and each file with its SHA-256. The workflow refuses
  an SBOM that does not.

## [2.12.0] — 2026-10-16

### Added — HQC's error-correcting code (HQC's standard is not final)

- **`pq-verify --hqc`**: pq-verify's own reference for HQC's code layer
  (`pq_verify/hqc.py`: GF(2⁸), the Reed–Solomon code and a Berlekamp–Massey /
  Forney decoder, the duplicated Reed–Muller RM(1,7) code and an exact
  maximum-likelihood decoder with the submitters' lowest-index tie rule),
  held to the generator polynomials the submitters publish and to their own
  reference decoders' answers on a fixed-seed suite of built vectors, pinned
  as digests (`tools/pin_hqc_vectors.py`): 61/61 in about 2 s. Two code
  profiles: v5 (HQC v5.0.0, whose code layer PQClean's 2023 submission
  shares, verified on the same suite) and next (the submitters' unreleased
  next-release branch: a new field polynomial, generator x + 1, and
  Reed–Muller bytes stored most-significant bit first).
- **`pq-verify --audit-hqc PATH SET`** (with `--hqc-profile`, `--hqc-symbol`,
  `--hqc-seed`, `--symbol-prefix`): a library's own encoder and decoder
  functions, called directly, because decapsulation's re-encryption hides
  the decoder from any KEM-level test. Every codeword; blocks between two
  codewords at every distance up to the inner radius; ties (including the
  GF(2⁷) inversion word, tied 14 ways); one exact copy outvoting noisy ones;
  Reed–Solomon error patterns whose leading Hankel minors vanish (the
  Berlekamp–Massey branch random patterns rarely reach); whole received
  words; guard bytes around every output. Each answer exact.
- **PQClean's HQC and the submitters' reference (v5.0.0 and next-release)
  are pinned and re-audited in CI**, HQC-1/3/5: 5,349/5,349, and nine planted
  decoder bugs are all caught. Three of them fail on 5–9% of random
  full-weight error patterns and on every Hankel-built one.
- **Two defects in the submitters' AVX2 Reed–Muller decoder** (v5.0.0, and
  next-release at 71090d4), recorded as pinned rows: its peak search starts
  from a width too small for HQC's odd multiplicities, so blocks inside the
  unique-decoding radius between two codewords can decode to the farther one
  (40 800 random and noisy blocks never triggered it; whole received words
  within both radii then decode to the wrong message); and its sign lookup reads an `__m256i`
  through a `uint16_t` pointer, so under GCC 13 at `-O2` every block's sign is
  wrong and the KEM fails every round trip (fine at the submitters' `-O3`).
- Its own track everywhere (`track: "hqc"`), never part of a FIPS 203/204/205
  verdict; the KEM around the code is not covered.

### Added — Classic McEliece (round 4; not a FIPS standard)

- **`pq-verify --mceliece`**: pq-verify's own Classic McEliece reference
  (`pq_verify/mceliece.py`: seeded key generation, encoding, the Goppa decoder,
  implicit rejection) held to the official KATs for all ten parameter sets.
  The KATs come from PQClean's NIST harness and match the `nistkat-sha256`
  PQClean publishes (`tools/pin_mceliece_vectors.py`). Their 0.26–1.36 MB
  public keys are not pinned: each is regenerated from the private key's seed,
  and the rebuilt KAT must hash to the published value. All ten sets in about
  15 s.
- **`pq-verify --audit-mceliece PATH SET`** (and `--mceliece-symbol`,
  `--symbol-prefix`): a vendor library's keys regenerated from the seed in
  their own private key (public key, pivots, Goppa polynomial and rejection
  string byte-exact, control bits encoding the permutation; for the f
  variants, a second key whose pivots are not trivial when the first key's
  are, since a key with trivial pivots stores what a library that never
  records them stores); its ciphertexts decoded; ciphertexts built against
  its key (weight t, t−1, t+1, zero, random, another key's) decapsulated to
  the exact expected key -- including errors through the support's zero
  element, where the locator's degree drops. A key whose
  support lacks 0 has those cases built on another of the library's keys
  whose support has it, regenerated from its seed first. They are never built
  on another element; if no key has 0, they are not applicable. For
  6960119, padding bits are refused as the submitters' reference does.
- **PQClean's Classic McEliece is pinned and re-audited in CI**, all ten sets:
  404/404, and eight planted bugs (a decoder accepting any weight, implicit
  rejection hashing the wrong string or prefix, a zero `s`, missing pivots,
  the wrong encapsulation prefix, padding ignored twice) are all caught.
- **liboqs 0.16.0's Classic McEliece is pinned too**, through its public API
  in two builds: the distribution build, whose API runs the AVX2 backend on
  CI's runner, and the portable one, which has only the clean backend (the
  backends' own entry points are not exported). 404/404 each, and nine planted
  bugs caught, two of them in liboqs's wrapper (it turns the backend's refusal
  of a padded ciphertext into success). `tools/vendor_audit.py` builds liboqs
  per configuration: the McEliece sets apart from the other rows, dist or
  generic.
- **`--audit-mceliece ... --constant-time`**: Decaps (the whole private key
  secret, a valid and a random ciphertext) and Encaps (its randomness secret)
  under Valgrind memcheck. The NIST API takes no coins, so the driver supplies
  the randomness (`randombytes()`, `PQCLEAN_randombytes()`, liboqs's custom
  RNG hook) and refuses an Encaps that draws none through it; keys and valid
  ciphertexts come from the library itself, outside Valgrind, so a set takes
  seconds. Reports inside the function that drew the randomness (the
  error-vector sampler, whose rejection checks the submitters declassify) are
  listed, not judged; everything else fails. PQClean and both liboqs builds:
  clean on all ten sets (60/60), and seven planted leaks are caught, among them
  a parity table indexed by the error vector in the syndrome, outside the
  sampler. Two reports inside liboqs's AVX2 sampler were traced to the
  instruction: GCC reuses the rejection flag's register as a loop counter,
  a memcheck false positive. Key generation is not checked (declassified
  retries, and minutes per key under memcheck).
- Its own track everywhere (`track: "classic-mceliece"`), never part of a FIPS
  203/204/205 verdict, and a check of correctness, not of the scheme's
  security (its cryptanalysis is active; deployment follows agency guidance).
  The native GF(2) engine is not used: it holds at most 2048 variables and
  returns solutions, not the reduced matrix a public key is.

### Changed — the README is for using pq-verify

- **README.md is cut from 851 to about 550 lines**, by moving what is not
  needed to run an audit into two new files; nothing was removed and no claim
  changed. **ARCHITECTURE.md**: the full "Proven" list, the engine tracks, the
  six field-native engines and the specification front-end, the pinned
  vectors, the Python API, the evidence model in depth (scope, fresh
  questions, LMS key reuse, coverage) and the side-channel report fields.
  **HYBRID.md**: RFC 10024 composition in full.
- "What a result is bound to" now follows the Quick start, so a reader meets
  what a result does and does not show before anything else.
- The documentation guards (documented flags exist, referenced files exist,
  links and anchors resolve, the 160-check and ACVP figures match what is
  measured, the RFC 10024 table matches the registry) cover both new files.
- **LIMITS.md**: everything pq-verify does not check, in one place — what a
  pass is bound to (an audit-aware library, the CPU's code path, the
  prompt/response path's `artifact: none`, hidden symbols), the schemes not
  covered, partial coverage within covered ones, constant-time scope (ML-KEM
  and Classic McEliece Encaps/Decaps only), parameter security, the verdict
  classes, and which paths are proved in Coq and which are only tested. Its
  estimator figures and its constant-time table are held to the code by tests.
- The README's estimator row asked "Are the parameters hard enough?"; it now
  asks what the estimator answers. ML-KEM's three sets report the
  lattice-estimator's pinned primal-uSVP values; the formula for custom
  parameters matches it at its calibration point (Kyber-512) and gives
  β = 624 and 874 on ML-KEM-768's and -1024's parameters, against 630 and 864.
  "Reproduces lattice-estimator exactly" is gone from README and
  ARCHITECTURE.md.
- ARCHITECTURE.md's package list names all 24 modules, `coq/`, `harness/`,
  `vectors/` and `tools/`; the `dist/` files it listed are release assets,
  not in the repository. AUDITS.md's scope no longer says no audit checks
  constant time.
- Engine 6's paper is cited with its DOI (Paper 7, 10.5281/zenodo.20129361),
  and Engine 5's (Paper 4, 10.5281/zenodo.19510026, whose Theorems 7.1, 10.1
  and 10.3 it checks), in ARCHITECTURE.md, `core.py` and CITATION.cff. The companion-commutator
  theorem (10.5281/zenodo.21857156) is cited for what it covers: the odd
  power-trace checks on the companion-form Legendre and mirror-quintic
  connections confirm it. The genus-2 and genus-4 connections are not
  companion matrices, so their checks, rank 8 included, remain evidence
  rather than consequences of it, and ARCHITECTURE.md and the rank-8
  audit's docstring say so.
- `CITATION.cff` names v2.9.0 again, the release its DOI resolves to. The
  2.11.0 release moved its version without a new Zenodo deposit, which the
  file's own rule forbids.

### Added — liboqs, audited per implementation

- **liboqs 0.16.0 is pinned and re-audited in CI** (`5a1a854`, built as
  distributions ship it: CMake, `OQS_DIST_BUILD`). Its public `OQS_*` API and
  each backend behind it are audited separately, because the public API runs
  only the backend the CPU selects. ML-KEM: 4,569/4,569 per implementation,
  constant time included. ML-DSA: 1,068/1,068 through the public API,
  1,512/1,512 through each mldsa-native backend. Falcon (draft track):
  227/227, padded and not. Nine planted bugs, in liboqs's wrappers and in
  each backend, are all caught. No defect was found in liboqs.
- **`--symbol-prefix PREFIX`** (with `--audit-kem`, `--audit-dsa`,
  `--audit-fndsa`; `prefix=` in the Python API) audits one implementation of
  a library that exports several. An ambiguous binding is still refused, and
  the refusal now lists the implementations to choose between.
- **liboqs's ML-DSA API** (`--dsa-abi oqs`, detected from the symbols bound):
  message-first verify, the `*_with_ctx_str` variants, and randomness through
  liboqs's own `OQS_randombytes_custom_algorithm` hook, so keyGen and pure
  sigGen are byte-exact with no special build, and a call drawing the wrong
  amount of randomness is a finding.
- **mldsa-native before 2.0.0** (`--dsa-abi mldsa-native-v1`, as liboqs
  vendors it), which passes signature lengths; told apart from 2.0.0 by the
  signed-message API 2.0.0 removed.
- The ML-KEM vendor table gains Constant time and Mutants caught columns.

### Fixed — found by auditing liboqs

- **mldsa-native's v1 backends crashed the ML-DSA audit**: pq-verify knew
  only 2.0.0's fixed-size convention. Reported CANNOT VERIFY, never passed.
- **Explicitly named `OQS_SIG_ml_dsa_*` symbols would have been called with
  mldsa-native's argument order.** The convention now follows the symbols
  bound, and a binding mixing liboqs's API with a backend's is refused.
- **An explicitly named `sign` or `verify` entry point was silently
  replaced** when a context-taking variant was also found. An explicit
  binding now always stands.
- **The ML-DSA audit left liboqs's RNG hook installed** when called from
  Python, so liboqs used afterwards in the same process drew zeros. The hook
  is now installed only while seeds are queued and handed back when the audit
  ends. The command line was never affected (each audit runs in a child
  process).

## [2.11.0] — 2026-10-07

### Fixed — supersingular curves, and engine targets that overclaimed

- **Every j = 0 and j = 1728 curve was reported supersingular.** The rule is
  exact only with the prime: for p > 3, j = 0 is supersingular iff
  p ≡ 2 mod 3 and j = 1728 iff p ≡ 3 mod 4 (Deuring); any other j only when
  the trace is 0, which the exact point count now decides. Three of the four
  "supersingular" curves in the adversarial suite's B2 were ordinary
  (y² = x³ + 1 mod 97 has 84 points; y² = x³ + x mod 17 and mod 97 have 16
  and 80), so B2 passed by sharing the check's mistake. B2 now holds six
  supersingular curves (including j = 8 mod 17, found only by the count, and
  j = 1728 mod a prime above 10¹⁵, decided by the rule alone) and must leave
  four ordinary j = 0 / 1728 controls unflagged.
- **SafeCurves' "ordinary curve" control could not fail**: it passed at any
  severity of at least OK. An OK expectation is now exact.
- **Engine targets no longer claim what they do not do.** The curve engines
  were listed as heading toward "the ECDH half of hybrid KEMs"; X25519 is
  neither j = 0 nor j = 1728, and hybrids are checked by `--verify-hybrid`,
  which does not use these engines. Engine 6 was listed as heading toward
  "mod-p Hasse–Witt test vectors for SQIsign", a route that does not exist.
  Both now say they have no PQC target.

### Added — exact FN-DSA key checks (`--audit-fndsa`, draft track)

- **keyGen checks that every secret key is a valid Falcon key**: G is
  recomputed (`g·F/f mod q`, centred, |G| ≤ 127) and `f·G − g·F = q` must
  hold in ℤ[x]/(xⁿ+1); both Gram–Schmidt norms must be below 1.17²·q:
  `‖(g, −f)‖²` and `q²·[1/(f f* + g g*)]₀`, the latter an exact rational
  through the field-norm tower. No floating point. The third polynomial in
  the secret key, decoded and discarded until now, is F (it was named G).
- A mutant whose key generator stores an F that does not solve the NTRU
  equation is caught; PQClean passes at both sets (keyGen 30/30).
- A library that refuses to sign with its own key is now a sign failure,
  not a crash of the audit.

### Added — constant-time audit (`--constant-time`)

- **`--audit-kem PATH SET --constant-time`** runs the vendor's own Encaps
  (m secret) and Decaps (the K-PKE secret key and z secret, on a valid and
  on a random ciphertext) under Valgrind memcheck with the secret bytes marked,
  and fails on every secret-dependent branch or memory address, naming the
  function. Stages `ct:encaps`, `ct:decaps`; the report's `side_channel`
  gains `constant_time_checked` with the exact scope.
- A self-test first: a deliberate branch on a marked secret must be
  reported, or the check is unavailable -- memcheck's silence is never read
  as a pass. Asked for and unable to run (no valgrind) fails the audit.
- What it does not see, stated in every report: instruction timing (a secret
  division, as in KyberSlash -- division instructions are listed for review
  instead), key generation (rho is derived from the secret seed and
  rejection-sampled; libraries declassify it internally), and anything
  physical.
- mlkem-native and PQClean pass at all three sets. Three leaks planted in
  PQClean, each leaving every output correct (a secret branch in
  `poly_frommsg`, the Clangover class; a secret-indexed table in
  `poly_tomsg`; `memcmp` in the FO re-encryption check), pass every
  correctness stage including the accumulated cases and are caught here. CI
  installs valgrind and requires all of it (`tools/vendor_audit.py`).

### Added — accumulated vectors

- **10 000 seeded random cases per audit**, hashed into one digest and
  compared with a pinned value: ML-KEM (keyGen, encaps, decaps of the right
  and of a random ciphertext) and ML-DSA (keyGen, deterministic signing,
  verification), the way Go and BoringSSL test themselves. On by default for
  `--audit-kem`, `--audit-dsa` and `--audit-harness`; `--accumulated N`
  chooses 100 or 10 000, `0` skips. A stage of its own (`accumulated`) in
  every report, with where its digest comes from.
- They reach what no fixed vector set does. A planted bug that returns a
  wrong shared key on about 1 ciphertext in 8 192 passes every NIST,
  Wycheproof and CCTV vector and is caught by the accumulated run (ML-KEM-512
  and -768; at 1024 its trigger never came up in 10 000 cases -- coverage is
  probabilistic, and the docs say so).
- **C2SP CCTV's published ML-KEM accumulated digests are the FIPS 203
  draft.** With the draft's K-PKE.KeyGen G(d) instead of the final
  G(d || k), pq-verify reproduces CCTV's ML-KEM-512 value exactly; no
  final-FIPS-203 implementation can match them, so every correct library
  would have failed. pq-verify uses Go's construction and Go's published
  ML-KEM-768 digests instead, and pins ML-KEM-512/1024 digests computed only
  where independent implementations agree (PQClean, kyber-py, CIRCL, Go),
  labelled as computed, not published. CCTV's ML-DSA digests are final FIPS
  204 and are used as published.
- Every pinned library passes: mlkem-native, PQClean (ML-KEM and ML-DSA),
  mldsa-native, the pq-crystals reference; through harnesses, Go
  `crypto/mlkem` and CIRCL. The vendor-audit tables gain the column.

### Added — audit any language through Crucible-protocol harnesses

- **`--audit-harness COMMAND PARAM_SET`** audits an ML-KEM or ML-DSA
  implementation through a harness speaking Crucible's JSON-line protocol
  (Go, Java, Rust, JS, Zig ...). Only the wire format is Crucible's: NIST's
  vectors and invalid keys and the Wycheproof/CCTV edge cases are scored by
  the same code as `--audit-kem` / `--audit-dsa`. JSON
  (`pq-verify/harness-audit-result`) and SARIF; the harness file is hashed.
- The harness is untrusted. A crash, hang or protocol violation is CANNOT
  VERIFY, never a refusal (as a refusal it would pass every invalid-input
  check). Determinism is tested: checks a harness cannot be held to are not
  applicable. Its ML-DSA message convention (M′, or M with an empty context)
  is settled against a NIST signature. It must accept its own fresh
  signature before its rejections are scored.
- Seed-form decapsulation keys (d ‖ z, FIPS 203 §7.1) are checked as such,
  not failed.
- `tools/harness_audit.py` rebuilds Crucible's Go `crypto/mlkem` and CIRCL
  harnesses at a pinned commit with Go 1.26.1 and requires their results in
  CI: Go ML-KEM-768/1024 and CIRCL ML-KEM-512/768/1024 and ML-DSA-44/65/87
  VERIFIED.
- `pq_verify.edge`: a backend may declare inputs it cannot be handed
  (`accepts`), counted as not applicable.

### Added — FN-DSA library audit, draft track (FIPS 206)

- **`--audit-fndsa PATH FN-DSA-512|FN-DSA-1024`** audits a vendor's FN-DSA
  (Falcon) library through its own entry points (NIST API / PQClean, or
  liboqs `OQS_SIG_falcon_*`, padded variants included; `--fndsa-symbol
  ROLE=SYMBOL` when a library exports more than one candidate). Report
  `pq-verify/fndsa-audit-result`, `track: "draft"`, JSON and SARIF, run in an
  isolated child process like every other audit.
- Stages: the pinned signatures verify and open; every malformed input is
  refused (including a public key with the wrong header); the library's
  keys are canonical and satisfy h·f = g mod q; its signatures verify under
  pq-verify's verifier and its own, are in range, and never reuse a nonce.
- **The public-key range check is now tested so only the decoder can catch
  it.** The case used to set a coefficient to 0x3FFF, which also changed the
  key mod q, so a verifier without the range check still rejected it at the
  norm check. A PQClean mutant with the check removed passed. The case now
  re-encodes a coefficient as `w + q`: the same key mod q.
- `tools/vendor_audit.py` pins PQClean's Falcon-512/1024 (225/225) and seven
  mutants, each failed by the audit in CI; AUDITS.md publishes the table.

## [2.10.0] — 2026-10-07

### Changed — read before upgrading

- **Failing results now fail the exit status by default.** `0` verified, `1` a
  task found problems or could not verify, `2` bad input. Before, every task
  exited 0 unless `--fail-on-finding` was passed; the GitHub Action did not
  pass it to `--acvp-all`, so a failed ACVP run published `verified=true`.
  `--no-fail` restores report-only behaviour; `--fail-on-finding` is accepted
  and changes nothing. A failed self-suite check now fails the exit status too
  (it never did, even with the flag).
- **`pqverify_acvp_all()` is not `verified` when a requested suite did not
  run.** A missing kyber-py dropped ML-KEM from both sides of the ratio and
  the API reported `verified: True`; the result now lists `not_run`. The
  per-suite functions are not verified at 0/0.
- **A modifier without its task is an input error** (exit 2):
  `--audit-hbs-full`, `--dsa-abi`, `--dsa-symbol`, `--kem-*`, `--fresh-*` and
  `--audit-timeout` used to be ignored silently.
- **`--emit-prompt` without `--fresh-key` says its answers are public.** Its
  questions are NIST's; so are the answers. The old claim that a matching
  response "proves the responder computes the standard" is withdrawn.

### Added — FN-DSA verification, draft track (FIPS 206)

- **`pq-verify --fndsa`** checks FN-DSA (Falcon) signature verification
  ahead of the final FIPS 206, in its own report (`pq-verify/fndsa-result`,
  `track: "draft"`). It is not part of the self-suite's 160 checks, the 1566
  ACVP vectors, or any FIPS 203/204/205 verdict.
- Vectors: Falcon-512/1024 outputs of PQClean's reference code at `0586a82`
  (its NIST KAT harness and deterministic generator), 30 signatures, each file
  pinned to the sha256 PQClean publishes in META.yml.
  `tools/pin_fndsa_vectors.py` regenerates them from a checkout and refuses
  output that does not match; `--check` and `tools/doctor.py` re-verify
  offline.
- For every detached signature, the encodings a verifier must refuse, each
  required to be refused for the right reason: a decoder that accepts `-0`
  would pass a norm check unchanged, so the suite distinguishes the two.
- The NTT mod 12289 (n = 512, 1024) against the negacyclic definition, and
  every butterfly through the native Z_q engine, unchanged.
- Signing is not checked: it needs the final standard's vectors.

### Added — engine tracks, macOS

- **Every self-suite check carries a track** — `pqc` (54), `harness` (13),
  `classical` (45), `research` (48) — printed per track in the summary and
  recorded in the JSON report with the post-quantum work each non-PQC engine
  is being realigned toward (FN-DSA's NTT, HQC, Classic McEliece, hybrid-KEM
  curves, isogeny test vectors). Only the PQC track is PQC evidence; a check
  without a track fails the test suite.
- **macOS (Apple silicon) is tested in CI**: Mach-O symbols (`nm -gU`), dyld's
  image list for the loaded-object binding, portable engine flags (`-lrt`
  dropped on macOS, `-march=native` retried as `-mcpu=native`
  before building untuned, with the flags each engine got recorded in
  `core.ENGINE_FLAGS`; C++ engines built as
  C++17). Engine 6 build failures are now DEGRADED with the compiler's
  message and their checks recorded as skipped, rather than vanishing from the
  count.
- **CI pinned to `ubuntu-24.04`** ahead of `ubuntu-latest` moving to
  Ubuntu 26; failing tests on the macOS job are reported as annotations.

### Added — LMS in the prompt/response path

- **LMS, fresh and pinned, for implementations that cannot be loaded.**
  `--emit-prompt LMS_SHA256_M32_H5/LMOTS_SHA256_N32_W1 --fresh-key K` (any
  SP 800-208 pairing) poses keyGen, sigGen and sigVer in NIST's LMS ACVP
  layout; NIST's own LMS prompts join the pinned path too. sigGen is answered
  as ACVP asks — the responder signs with its own key and reports it per
  group — so each signature is verified under that key, the key must be of
  the group's type, and **a leaf signing twice under one key anywhere in the
  response is a finding**: the key-state check, applied to a black box.
  Sets too large to build in Python (over 3M hash calls, e.g. height 20) get
  sigGen alone.

### Added — LMS/XMSS key state

- **LMS/XMSS key-state audit: a one-time key used twice is broken, and no
  vector can show it.** `pqv_hbs.h` gains three optional functions
  (`pqv_hbs_state_keygen`, `pqv_hbs_state_sign`, `pqv_hbs_state_skip`,
  capability `PQV_HBS_CAN_STATE`) through which the library manages its own
  key in a file. `--audit-hbs` adds a `<scheme> state` stage per sampled key:
  the key matches `pqv_hbs_keygen`; every issued signature verifies; no leaf
  is issued twice; after each signature a restart from the stored key never
  reissues a released leaf (state durable before release); and the key signs
  its last leaf, then refuses — reached by skipping ahead, so 2^40-leaf keys
  are checked. Sampling takes the cheapest key of each distinct tree height
  first. An adapter without the functions reports the stage not applicable,
  so the scope is partial. Both shipped adapters implement them.
- **Two defects found in xmss-reference** (upstream `master`, 171ccbd): the
  last leaf of every key returns success with an invalid signature (the key
  is wiped before signing), and XMSS^MT h = 40 keys never refuse once
  exhausted (the all-ones marker equals the last valid index; the index then
  wraps to 0). Pinned as known failing checks; hash-sigs passes every state
  check. Three new mutants (count never written back; index not advanced;
  exhaustion check removed) are caught by the state stage alone.

### Changed — vendor audit tooling

- `tools/vendor_audit.py` pins each LMS/XMSS row's failing checks by name
  (`failing`), and a mutant counts as caught only when it fails a check the
  library itself passes — a stage the library already fails no longer
  catches every mutant vacuously.
- A not-run count with several reasons (sampled, over budget) lists each,
  rather than the last one seen.

### Added

- **Fresh, unpublished ACVP questions** (`pq_verify/fresh.py`):
  `--emit-prompt SET --fresh-key K` derives every input from a 256-bit seed
  written only to `K` (0600, never overwritten) and writes the questions in
  NIST's ACVP layout, so an ACVP harness answers them unchanged;
  `--verify-response R --fresh-key K` re-derives them, checks the promptId and
  computes the answers then. ML-KEM (keyGen, encapsulation, decapsulation with
  implicit-rejection ciphertexts, both key checks), ML-DSA (keyGen; sigGen and
  sigVer over every interface, deterministic and hedged, boundary context
  lengths) and all twelve SLH-DSA sets (keyGen, sigGen, sigVer).
  `--fresh-count` sets tests per group. Replaying NIST's public answers scores
  nothing. The pinned prompt path gains SLH-DSA sigGen and sigVer.
- **Every vendor audit runs in a child process** (`pq_verify/isolate.py`,
  `--audit-timeout`). A crash or a hang is `CANNOT VERIFY` with the signal or
  the limit, and a report is still written. The artifact binding gains
  `loaded_objects` (every shared object the audit mapped, with sha256),
  `loader_environment` and `isolation`; a file that changes mid-audit is
  `CANNOT VERIFY`. `PQV_IN_PROCESS=1` runs in-process, for debugging.
- **`scope` on `--audit-dsa` and `--audit-hbs` reports**: checked, not
  applicable and not run, with a one-line statement. `--require-full-coverage`
  fails a partial scope.
- **`--check-no-harness PATH`**: exit 1 if a build carries the deterministic
  randombytes() harness or a pqv_hbs adapter.
- **GitHub Action**: `audit: kem | dsa | hbs | ntt` and `param-set` drive the
  vendor audits; every input reaches the shell through `env:`, closing a
  script-injection path through `library`, `symbol` and the file inputs; the
  ACVP step is gated and writes a JSON report; `verified` is derived from
  every task that ran.

### Security

- The release workflow and the Action pin every action to a commit SHA (the
  release job holds `contents: write` and the OIDC identity PyPI trusts).
  The release verify job also runs `doctor.py` and `--lms-xmss`.

### Added (LMS/XMSS)

- **`--audit-hbs`: a vendor's own LMS/HSS or XMSS/XMSS^MT library.**
  `pqverify_audit_hbs()` loads a library through a **pqv_hbs adapter**
  (`pq_verify/harness/hbs/pqv_hbs.h`, ABI 1): five C functions that map its
  API onto one encoding, since LMS and XMSS libraries share no C API.
  Adapters for cisco/hash-sigs and xmss-reference ship in the package.
  - Stages: **verify** (every pinned vector: NIST LMS, the pqc-kat LMS and
    XMSS sets, liboqs XMSS/XMSS^MT/HSS, RFC 8554), **keyGen** and **sigGen**
    byte-exact (LMS with the ACVP derivation), and **malformed**: signatures
    derived from valid ones, wrong in exactly one field (leaf index,
    typecodes, randomizer, chain values, authentication nodes, length,
    message, key), each confirmed invalid by pq-verify's own verifier.
  - What the library does not implement is not applicable; key generation
    and signing over the budget, or beyond two cases per parameter set,
    are not run (`--audit-hbs-full`). Neither counts as a pass.
  - JSON (`pq-verify/hbs-audit-result`) and SARIF (new rule PQV009).
- **LMS/XMSS vendor audits in CI, with mutants.** cisco/hash-sigs
  `44e6c7d` and xmss-reference `171ccbd` are pinned in
  `tools/vendor_audits.json` with their mutants, all caught (final counts,
  with the key-state stage, are under "LMS/XMSS key state" above). A verifier
  that ignores the LM-OTS typecode in the signature passes every published
  vector and is caught only by the malformed stage. Two candidate mutants
  were discarded as equivalent (no verdict changes), and AUDITS.md says
  which and why.

- **LMS/HSS and XMSS/XMSS^MT** (RFC 8554, RFC 8391, SP 800-208), the
  stateful hash-based signatures CNSA 2.0 requires for firmware signing.
  `pq_verify/hbs.py` implements both from the specifications, every
  SP 800-208 hash family (SHA-256, SHA-256/192, SHAKE256/256, SHAKE256/192)
  and RFC 8391's SHA-512 and SHAKE128 sets, with SP 800-208's pseudorandom
  key generation.
  - **NIST's 87 ACVP LMS vectors** (ACVP-Server `2972def`) are pinned with
    the other NIST files and run in `--acvp-all` and `--lms-acvp`: 9 keyGen
    byte-exact, 16 sigVer verdicts, and 62 sigGen signatures verified under
    their published keys (NIST's sigGen vectors carry no private key).
  - **`--lms-xmss`** runs every other pinned source (`hbs_vectors.json.gz`,
    `HBS_MANIFEST.json`, `tools/pin_hbs_vectors.py`), each labelled by origin:
    ACVP-format LMS and XMSS vectors for every family from
    post-quantum-cryptography/KAT, liboqs's XMSS^MT and HSS KATs, and
    RFC 8554 Appendix F's HSS test cases via cisco/hash-sigs. Every signature
    is verified; key generation and signing are byte-exact for each tree
    within a hash budget. The default budget takes about 10 s (1,921 checks);
    `--lms-xmss-full` builds every height-10 tree. A case over the budget is
    reported as not run with its cost, never as passed.
  - The doctor checks the new bundle's digests offline, and the watcher
    tracks NIST's five LMS directories.
- **`--audit-dsa`: a vendor's own ML-DSA, against every NIST vector.**
  `pqverify_audit_dsa()` drives a compiled library's key generation, signing
  and verification with all of NIST's ACVP ML-DSA vectors for a parameter set
  (25 keyGen, 120 sigGen, 60 sigVer) and Wycheproof's ML-DSA verify and sign
  vectors.
  - Every FIPS 204 interface is its own stage (internal, pure, pre-hash over
    twelve hashes, external μ). Each goes through the most public entry
    point the library has for it, and the report names that symbol.
    Interfaces the API lacks are reported as not applicable with the
    reason, never as passes.
  - The pq-crystals/PQClean and mldsa-native calling conventions are
    detected from symbol names; `--dsa-abi` and `--dsa-symbol ROLE=SYM`
    override. An ambiguous symbol is refused, not guessed.
  - **Randomness harness** (`pq_verify/harness/pqv_randombytes.c`, shipped
    in the package). Linked in place of `randombytes()`, it lets pq-verify
    serve NIST's seed and `rnd`, so the randomised `keypair()` and
    `signature()` that users call are audited byte-exactly, not only the
    seed-taking internals. A call that draws more or less randomness than
    FIPS 204 calls for is a finding.
  - JSON (`pq-verify/dsa-audit-result`) and SARIF (new rule PQV008) reports
    name the first failing NIST tcId or Wycheproof case.
- **ML-DSA vendor audits in CI, with mutants.** `tools/vendor_audits.json`
  pins mldsa-native `159509d`, pq-crystals dilithium ref `d35ba3f` and
  PQClean `0586a82`, all three parameter sets each. All three are byte-exact
  on every interface they expose: 1,503, 1,335 and 1,065 checks. Each row
  carries mutants, one planted bug each, and CI requires the audit to fail
  every one; all ten are caught. Two of them, a hint decoder that accepts a
  repeated index and a verifier that skips the ‖z‖ bound, pass every NIST
  sigVer vector and are caught only by Wycheproof. AUDITS.md publishes both
  tables, and tests hold them equal to the pinned file.

- **SLH-DSA signatures, against every NIST ACVP vector** (FIPS 205, all 12
  parameter sets). Until now pq-verify checked SLH-DSA key generation only.
  - **sigVer, 504 vectors, on by default.** Every verdict must match NIST's
    `testPassed`: valid signatures, and ones with a modified message, R, FORS
    or hypertree part, or one byte too short or too long.
  - **sigGen, 624 vectors, opt-in** (`--slhdsa-siggen`,
    `pqverify_slhdsa_acvp(siggen=True)`). Every signature must be byte-exact
    with NIST's, deterministic and with NIST's `additionalRandomness`.
    Signing an 's' parameter set takes seconds per signature, so the full run
    takes about 30 minutes; a weekly workflow runs it with one job per
    parameter set, and on changes to the code, the vectors or the reference.
  - Both cover the internal interface and the external pure and pre-hash
    ones, the latter over all twelve approved hash functions. pq-verify builds
    M′ itself (domain separator, context, DER OID, digest) rather than calling
    the reference's wrappers, so those encodings are checked against NIST too.
    The reference's `sign()` cannot take injected randomness, so signing uses
    FIPS 205 Algorithm 19 written over its FORS and hypertree primitives.
  - Negative controls: a verifier that always accepts or always rejects
    fails exactly 432 or 72 vectors; dropping the context from M′ fails every
    valid external signature with a non-empty one; a signer that ignores
    `additionalRandomness` misses every randomised case.
- **`--slhdsa-acvp`** runs the SLH-DSA suite on its own (keyGen and sigVer);
  `param_sets=` limits it to chosen parameter sets.

### Changed

- The Wycheproof edge-case runner counts ML-DSA cases a backend cannot
  express as not applicable. They used to be skipped without a count.

- **`--acvp-all` and `pqverify_acvp_all()` include SLH-DSA keyGen and
  sigVer (624) and NIST's LMS vectors (87): 1566 vectors, up from 855.** The run takes about
  a minute. `pqverify_acvp_all(slhdsa=False, lms=False)` gives the previous 855; the
  `slh-dsa` reference was already part of `pq-verify[full]`. If it is missing,
  the SLH-DSA suite is reported as not run instead of being left out of the
  report.
- **The SLH-DSA signature vectors ship in a second archive,**
  `pq_verify/vectors/slhdsa_sig_vectors.json.gz` (39 MB). It holds NIST's
  files verbatim (ACVP-Server `112690e`) and is opened only when an SLH-DSA
  signature suite runs. The doctor checks each entry's sha256 offline, the
  watcher tracks all four files, and `--apply` rewrites only the archive that
  changed. The wheel grows from about 15 MB to about 54 MB.
- The watcher's structural fingerprint tells signature groups apart by
  interface (`signatureInterface`/`preHash`/`deterministic`), so a change
  report no longer merges the six groups that share a parameter set.

### Fixed

- **SARIF filed some findings under the wrong rule.** Rules were chosen by
  the first matching keyword, and "malformed" (CannotVerify) matched before
  a scheme's own prefix, so a finding about malformed signatures being
  accepted would have been reported as "could not verify". Scheme prefixes
  are now matched first.
- **The GitHub Action's `slhdsa` input did nothing.** It was declared but
  never read. SLH-DSA keyGen and sigVer now run with the ACVP suites, and
  `slhdsa: siggen` adds sigGen.
- **An ACVP report was VERIFIED when a requested suite could not run.** Only
  the suites that ran were counted, so with kyber-py and dilithium-py missing,
  `--acvp-all --fail-on-finding` would pass on SLH-DSA's 624/624 alone. A
  suite that did not run now makes the report CANNOT VERIFY and is listed
  under `summary.not_run`.
- **Nothing in CI ran the SLH-DSA ACVP suite.** The documented keyGen
  120/120 was never checked on a push. CI and the release workflow now
  install `slh-dsa` and fail unless all three ACVP suites ran, because
  `--fail-on-finding` alone passes a suite that could not run.

## [2.9.0] — 2026-10-01

### Fixed

- **A response answering one question twice could verify.** A second answer
  to the same tcId replaced the first, so a response carrying a wrong answer
  followed by the right one reported VERIFIED. Any question answered more
  than once is now a finding, whatever the answers say.
- **A truncated `.json.gz` response crashed the CLI** with `EOFError` instead
  of reporting CANNOT VERIFY.
- **Readers bound their input.** A response larger than 64 MiB (measured
  after decompression, so a gzip bomb cannot expand in memory) or a hybrid
  transcript larger than 1 MiB is CANNOT VERIFY, and at most one byte past
  the limit is read. The largest genuine documents are about 3.3 MB and 8 KB.
- **Freivalds used published seeds.** Every Freivalds check drew its random
  vector from a constant in the source (42, `trial + 1`, ...), so anyone could
  compute it and build an NTT output that is wrong in several coefficients
  yet passes. The seed is now drawn from the OS once per run and printed;
  `PQV_FREIVALDS_SEED=0x...` replays a run.
- **The Hasse check rejected genuine curves.** It used `2*isqrt(p)`, which is
  one short of ⌊2√p⌋ for p = 7, 13, ..., and reported y² = x³ + 3 over F₇
  (t = −5) as CRITICAL. The bound is now `isqrt(4p)`. Since no curve can
  exceed it, a violation is now reported as a defect in pq-verify's point
  count, not the curve's, and the "near-extreme trace" MEDIUM finding, which
  is not a known weakness, is gone.
- **Two self-suite checks could not fail.** "100,000 NTT butterflies"
  compared `(a + w*b) % q` with itself; it now runs every butterfly through
  the engine's Montgomery multiply and compares with integer arithmetic.
  "Freivalds throughput" passed unconditionally; it now requires every
  correct NTT to be accepted. The self-suite is still 160 checks.
- **The Coq certificates proved almost nothing about the run.** The "Full
  Kyber-768 NTT" certificate contained one layer-0 butterfly, and the batch
  certificate proved sums of random numbers drawn for the purpose. See Changed.

### Changed

- **`--verify-hybrid` recomputes the ML-KEM half, or does not say VERIFIED.**
  Nothing tied the ciphertext in the server share to the ML-KEM secret in the
  combined secret, so a transcript with a corrupted ciphertext was reported
  VERIFIED. A transcript may now carry the client's ephemeral ML-KEM
  decapsulation key (`clientMlkemDecapsulationKey`, optional, like the ECDHE
  private scalars): pq-verify checks it against the client share and FIPS 203
  §7.3, decapsulates the ciphertext and compares the result byte-for-byte.
  Without the key that check is NOT CHECKED and the result is **PARTIAL**, so
  transcripts that verified before without it now report PARTIAL.
- **Coq certificates are real, and checked for axioms.** The NTT certificate
  defines the FIPS 203 forward NTT and zeta table in Coq and proves
  `ntt input = output` for all 256 coefficients (896 butterflies), plus
  17¹²⁸ ≡ −1 (mod 3329). The batch certificate proves pq-verify's ML-KEM and
  ML-DSA zeta tables are root^brv(i) mod q as FIPS 203/204 define them. A
  certificate passes only if coqc accepts it **and** `Print Assumptions`
  reports every theorem closed, so an `Admitted` proof (which coqc accepts)
  or an added axiom fails. The "Coq-certified" tagline is replaced by what
  is actually proved.

### Added

- **General proofs, `pq-verify --proofs`.** `pq_verify/coq/` now holds
  theorems that quantify over every input, checked by coqc with every theorem
  required to be closed (no axioms, no `Admitted`):
  - `NTT.v`: the FIPS 203 (ML-KEM) and FIPS 204 (ML-DSA) forward NTT equal
    the Chinese-remainder map they are defined to compute, for every
    256-coefficient input. The transform is written once, generic over its
    arithmetic; a map that preserves the arithmetic commutes with it, so
    running it once on symbolic linear forms gives its matrix, which Coq
    checks entry by entry against the CRT matrix.
  - `Reduce.v`: `montgomery_reduce` (ML-KEM, ML-DSA), `barrett_reduce`
    (ML-KEM, all 65,536 int16 inputs) and `reduce32` (ML-DSA) are congruent
    to their input and within bound for every input in range, with no
    intermediate overflow.
  - Per-run NTT certificates now emit `NTT.v`'s transform verbatim, so they
    are about the proved definition.
- **Finding: two documented bounds in pq-crystals/dilithium `ref/reduce.c`
  are off by one.** `montgomery_reduce` documents `-Q < r < Q` for
  `-2^31 Q <= a <= Q 2^31`, but `a = Q 2^31` returns `Q`; `reduce32`
  documents `r >= -6283008`, but `a = -255·2^23 - 2^22` returns `-6283009`.
  The code is right and no ML-DSA input comes near either point; the comments
  overstate it. The proofs state the true bounds, and both witnesses are
  checked theorems. (ML-KEM's comment excludes its corresponding point and is
  exact.)

- **Wycheproof and CCTV edge-case vectors, pinned.** 24 files from C2SP
  Wycheproof (`3fa63dd`) and CCTV (`50a8ecf`) ship in
  `pq_verify/vectors/edge_vectors.json.gz`, each with its upstream sha256 in
  `EDGE_MANIFEST.json`; `tools/pin_edge_vectors.py` re-pins them
  deterministically. They cover what NIST's ACVP vectors mostly do not:
  `strcmp`-trap ciphertexts, unlucky XOF sampling, every coefficient value
  q…4095 at every position of an encapsulation key, corrupted decapsulation
  keys, malleated ciphertexts, and ML-DSA hint, norm-bound and context edges.
  - `--audit-kem` runs them against the vendor library as three new stages,
    `edgeValid`, `edgeEk`, `edgeDk` (`edge=False` to skip). The pinned vendor
    table records them: mlkem-native 4,320/4,320; PQClean accepts all 2,931
    invalid encapsulation keys and all 6 invalid decapsulation keys while
    every valid output is byte-exact.
  - `pq-verify --edge-cases [SET]` runs them against pq-verify's own
    references (kyber-py, dilithium-py), with `--json` and `--fail-on-finding`.
  - The doctor checks the bundle's digests offline and runs the vectors
    against the installed references (`--fast` skips that run): a failure not
    in `KNOWN_REFERENCE_DEFECTS` BLOCKs.
- **Finding: dilithium-py 1.4.0 accepts a repeated hint index.** FIPS 204
  Algorithm 21 (HintBitUnpack) requires strictly increasing indices;
  dilithium-py compares with `<` instead of `<=`, so Wycheproof's "repeated
  hint" signature verifies for ML-DSA-44/65/87. It is fixed upstream
  (GiacomoPope/dilithium-py `bd9b552`) but in no release. pq-verify grades
  third-party signatures against NIST's expected results, not dilithium-py's
  verdict, so no third-party result changes; `--edge-cases` reports the
  reference as FINDINGS PRESENT until a fixed release can be pinned.

- **`tests/fuzz_readers.py`** — a structure-aware fuzzer for the readers that
  take files from outside parties. It mutates genuine responses and
  transcripts ~25 ways (type confusion, truncation, deep nesting, oversized
  and gzipped input, flipped hex digits, duplicate entries) and requires, for
  every case, no exception, an honest status, prompt termination, a CLI exit
  of 0/1/2, and no VERIFIED for a document that differs from a genuine one.
  It found all three bugs above and the hybrid gap. A seeded slice runs in
  the test suite.

## [2.8.2] — 2026-09-29

### Fixed

- **`--vector-dir` was ignored for every bundled file.** The loader consulted
  the pinned bundle first by file name, so a caller-supplied vector directory
  was never read for any file pq-verify also ships, while the report named that
  directory as the source. A directory with a corrupted expected answer
  reported 240/240; it now reports 239/240. The same loader serves
  `prompt_dir` and the prompt/response path. The bundle now answers only for
  pq-verify's own vectors directory, and a file missing from a supplied
  directory is an error rather than a silent fallback to the bundle.

### Added

- **Vendor audits run in CI, pinned.** `tools/vendor_audits.json` pins each
  audited third-party ML-KEM library to an exact commit with the result
  pq-verify must reproduce; `tools/vendor_audit.py` rebuilds every row and
  re-runs `--audit-kem` on each change to pq-verify and weekly. With the
  library, the vectors and the reference implementations all pinned, a
  failure can only mean pq-verify changed. Reintroducing the 2.8.0
  symbol-resolution bug fails it on all three mlkem-native rows. Rows are
  only added, so the table records when a library's behaviour changes, and a
  test holds AUDITS.md equal to it.
- **Results name the reference implementation that computed them.** Next to
  the pinned vector revision, each ACVP run prints and records the version of
  the library that answered it (`reference: kyber-py 1.2.0`), in the console
  and in the JSON report's `suites`. The vectors were pinned; the software
  answering them was whatever happened to be installed, and nothing said which.
- **CI pins those versions** (`constraints-reference.txt`), so a CI result
  changes only when pq-verify's code does. Bumping one is its own PR. Users are
  not held to the pins, and `tools/doctor.py` warns when an environment differs
  from them.

- **`tools/doctor.py` — the checks a NIST re-pin must pass.** In the style
  of the syndicate-genesis and Dharmapala doctors: statuses ok / DECIDE /
  WARN / BLOCK, each finding with a `next:` command, `--json` for agents, and
  a token hashing what was examined and found. Offline it checks that the
  pinned bundle is sound: manifest coverage, NIST commit per file, watcher
  coverage, and FIPS 203 length of every key-check key. With `--candidate`
  it fetches NIST's changed files and runs, side by side with the pinned
  bundle: the same length checks, a negative control (a length-only checker
  must be fooled by every invalid key), every ACVP suite, a 14-day stability
  rule and provenance. `--apply` re-pins deterministically (byte-identical to
  the 2.8.1 re-pin done by hand) and is refused while the candidate BLOCKs.
  Replayed on history, it BLOCKs the vectors 2.8.0 shipped, which the ACVP
  suite scored 240/240.
- **`docs/REPINNING.md`** — the procedure from watcher alert to release. The
  watcher's issue now names the doctor commands, and CI runs the doctor
  offline on every change.

## [2.8.1] — 2026-09-28

### Fixed

- **`--audit-kem` with an unknown parameter set exited 1.** A typo such as
  `ML-KEM-999` raised a traceback and exited 1, which a CI gate reads as
  "this library has findings". It now names the valid sets and exits 2, like
  every other input error.
- **`--audit-so` named the wrong parameter set.** An NTT is shared by every
  parameter set of its scheme, but the scan labelled every ML-KEM NTT
  "ML-KEM-1024" and every ML-DSA NTT "ML-DSA-87", including a 768 or 65
  library's. It now reports `ML-KEM-512/768/1024` / `ML-DSA-44/65/87`.
- **ACVP prompts cited every pinned NIST commit.** An ML-KEM prompt's
  `vectorSource` listed the ML-DSA and SLH-DSA commits too; it now cites only
  the suites it was built from.
- **Install hints no longer advise `--break-system-packages`.** They point to
  `pip install "pq-verify[full]"`.
- The CLI printed the integrity verdict twice after a self-suite run; it now
  prints once and still applies `--require-full-coverage`.

- **`--audit-kem` bound the wrong function on mlkem-native.** Symbols were
  picked by substring, taking the first name containing `keypair` and
  `derand`. On mlkem-native that is the internal `indcpa_keypair_derand`, so
  a correct, formally verified library was reported as FINDINGS PRESENT
  (35/60). Its decaps (`_dec`, not `kem_dec`) was not found at all, so from
  the CLI it could not be audited. Symbols are now matched by exact suffix
  across PQClean, mlkem-native and liboqs naming, internal K-PKE routines are
  excluded, a library exporting several parameter sets resolves to the one
  asked for, and an ambiguous match is refused instead of guessed.

- **Pinned NIST vectors re-cut to NIST's corrected files.** The bundle shipped
  two files from before NIST fixed them:

  | Files | Was | Now | NIST's fix |
  |---|---|---|---|
  | `ML-KEM-encapDecap-FIPS203` (3) | `c924096` | `ad33b3d` | "corrects ML-KEM encapDecap tests that included `ek` that were longer than intended" |
  | `ML-DSA-sigVer-FIPS204` (2) | `2972def` | `a7f283c` | "corrects ML-DSA sigVer FIPS204 sample json files for issue with ModifyZ disposition" |

  In the old encapDecap file every invalid encapsulation key was 416 bytes
  over length, so it was rejected on length alone and the FIPS 203 §7.2
  modulus check never saw an invalid key. A checker with no modulus check
  scored 30/30 on it; on the corrected vectors it scores 15/30. pq-verify's
  own checks agree with all 60 key-check labels in the corrected file. Counts
  are unchanged: ML-KEM 240/240, ML-DSA 615/615, SLH-DSA 120/120, offline.

  **ML-KEM and ML-DSA prompt IDs change** (SLH-DSA's do not). A prompt from
  `--emit-prompt` under 2.8.0 for those sets was generated from the old
  questions. Re-issue it before verifying a response;
  2.8.0 still reproduces the old results.

- **The NIST watcher now checks the shipped bundle.** It compared upstream only
  to its own baseline. The baseline was advanced to NIST's fixes but the
  bundle was not, so every weekly run reported "no change". It now also
  compares upstream to `MANIFEST.json` and reports files the bundle lags, and
  it adds to one open issue instead of opening a new one each week.

### Added

- **`--audit-kem` negative testing.** The audit now feeds the library NIST's
  invalid keys: `ekCheck` (5 encapsulation keys with a coefficient ≥ q,
  FIPS 203 §7.2) and `dkCheck` (5 decapsulation keys with a corrupted H(ek),
  §7.3). Each must be refused with a nonzero return while the valid ones are
  accepted. A full audit is now 80 checks. mlkem-native passes 80/80 at all
  three parameter sets; PQClean's `clean` ML-KEM accepts all ten invalid
  keys (70/80): its API has no rejection path, so the check falls to every
  caller. Details in AUDITS.md.
- `--kem-keypair` / `--kem-encaps` / `--kem-decaps` name the entry points
  when auto-detection finds none or several.
- Reports name the vector revision, e.g. `vectors: pinned (NIST ACVP-Server
  ad33b3d)`, and ACVP / `--audit-kem` results carry it as `vectors`.
  `MANIFEST.json` records each file's NIST commit and now covers the two
  SLH-DSA files it omitted.
- Tests: every bundled key-check key has its parameter set's exact length
  (fails on the old bundle), the manifest covers the whole bundle, and the
  watcher flags a lagging bundle.

## [2.8.0] — 2026-09-20

### Added

- **`--verify-hybrid` / `--emit-hybrid-prompt` — RFC 10024 hybrid key
  agreement.** Nothing in production negotiates bare ML-KEM; every deployment
  that has turned post-quantum TLS on runs a hybrid group. The ML-KEM half is
  covered by `--acvp` and `--audit-kem`. The *composition* was not, and the
  composition is where the bugs are, because RFC 10024 does not use one order:

  | Group | Codepoint | Key share | Shared secret |
  |---|---|---|---|
  | `X25519MLKEM768` | `0x11EC` | ML-KEM ‖ ECDHE | ML-KEM ‖ ECDHE |
  | `SecP256r1MLKEM768` | `0x11EB` | ECDHE ‖ ML-KEM | ECDHE ‖ ML-KEM |
  | `SecP384r1MLKEM1024` | `0x11ED` | ECDHE ‖ ML-KEM | ECDHE ‖ ML-KEM |

  The first row is reversed relative to its own name — the RFC says so and
  calls it historical. An implementation can pass **every ACVP vector
  byte-for-byte** and still be wrong, because ACVP never sees the
  concatenation, and the failure is silent: two peers that make the same
  mistake interoperate with each other and with nobody else.

  From one handshake's wire bytes, `--verify-hybrid` checks the lengths, the
  component split, the FIPS 203 §7.2 encapsulation key check the RFC makes a
  MUST, ECDHE point validity (RFC 9846 §4.3.8.2), the X25519 all-zero check,
  and — given an ephemeral private scalar — the ECDHE shared secret
  recomputed and compared byte-for-byte at the pinned offset.

  When a check fails it tests the other order explicitly and says so: *"there
  is no valid encapsulation key at offset 0, but there IS one at the offset
  the other order gives"*. That is a root cause rather than a mismatch, and
  it is sound rather than heuristic — random bytes pass the FIPS 203 §7.2 check
  with probability below 2⁻¹⁴⁰.

  New rule `PQV007` (`HybridCompositionMismatch`). The report is
  `artifact: none — vendor-supplied transcript`, on the same terms as
  `--verify-response`. No private KEM key is ever requested.

- **`side_channel` on every machine-readable report.** Functional conformance
  and leakage are independent properties, and this tool only measures the
  first. KyberSlash and Clangover were byte-exact correct against every
  vector and still recovered secret material through timing; a tool that
  checked only what pq-verify checks would have passed both. Rather than
  leave that to be inferred, every native report and the SARIF output now
  carry `"measured": false` with the reason. Native report schemas move to
  `schema_version` 1.1.

### Changed

- **`--leakage` is described as what it is.** It was presented as
  "side-channel leakage analysis", which a reader hears as a measurement. It
  is an *algebraic protection allocation*: it computes, from the NTT's
  structure, how much of the secret each butterfly layer would determine if
  that layer's intermediates were exposed. Nothing is executed under
  observation and no trace is collected. The computation is unchanged; the
  claim around it now matches it.

### Fixed

- **QUICKSTART documented a file that has not existed since this became a pip
  package.** It told readers to `exec(open('pq_verify_v2_6_1.py').read())`,
  listed "eight public functions", and gave the floor as Python 3.8 — below
  the declared `requires-python`. Rewritten against what the tool actually
  does, and three guards added: every flag shown on a `pq-verify` command line
  must be one the parser accepts, every file the docs name must exist, and a
  documented Python floor must equal `requires-python`. All three were
  confirmed by reintroducing the exact defects.
- A stale line count in `pq_verify/__init__.py` ("the real 5451-line stack"),
  deleted rather than corrected — a number nothing computes will drift again.

### Verification

- 49 new tests (83 → 141), green on 3.9, 3.12 and 3.13.
- The ECDH and X25519 reference is checked against RFC 7748 §5.2/§6.1 and the
  NIST CAVS 14.1 ECC CDH vectors before it is used to judge any transcript; a
  verifier whose own arithmetic is wrong would score a correct transcript as
  broken.
- The curve parameters are self-validating at import (base point on the curve,
  n·G at infinity), so a mistyped constant cannot reach a verdict.
- The FIPS 203 §7.2 check agrees with all 20 of NIST's own labelled
  `encapsulationKeyCheck` cases for ML-KEM-768 and ML-KEM-1024.
- 14 mutations were applied to the new guards — reversed orders, a disabled
  modulus bound, each wrong-order diagnostic removed, skips counted as passes,
  the side-channel field dropped. All 14 were caught. One initially survived:
  the swapped-shared-secret test asserted over the findings as a whole, so the
  ML-KEM diagnostic covered for the disabled ECDHE one. The test now asserts
  per check.

## [2.7.0] — 2026-09-19

### Security

Both issues were found by auditing this repository against its own standards,
and both are demonstrated by regression tests so they cannot return. See
[SECURITY.md](SECURITY.md) for details.

- **Untrusted library load (CWE-426).** The CFL benchmark loaded
  `./libgf2_cfl.so` from the working directory, and `/tmp/libgf2_cfl.so`, if
  either existed. `ctypes.CDLL` runs a library's constructors, so this was
  arbitrary code execution inside the verifying process for anyone who could
  write the directory pq-verify ran in — routinely a vendor build tree — or, via
  `/tmp`, any local user. The library is now opt-in by absolute path through
  `PQV_CFL_SO` and is never discovered implicitly.
- **Symlink-following writes (CWE-59).** Generated C and Coq sources went to
  fixed paths such as `/tmp/pqv_gf2.c`; `open(path, 'w')` follows symlinks, so a
  local user who pre-created one as a symlink got an arbitrary file overwrite
  with the running user's privileges. All generated files now go to a
  per-process `mkdtemp` directory with mode `0700`.

Users of 2.6.7 or earlier on shared or multi-user hosts should upgrade.

### Fixed

- **2.6.7 could not be imported on any Python below 3.12.** Six f-strings in
  `core.py` carried a backslash inside the expression part — PEP 701 syntax —
  while `requires-python` advertised `>=3.8`. pip installed it cleanly on 3.8
  through 3.11 and every import raised `SyntaxError`.
- **`requires-python` is now `>=3.9`**, the floor that is actually exercised.
  `pq-verify[full]` cannot resolve below it: `kyber-py` and `dilithium-py` both
  require `>=3.9`.
- **`--audit-kem --fail-on-finding` always exited 0.** It assigned a variable
  nothing read, so a library with faults — or one that could not be audited
  at all — passed a CI gate.
- **`--json` and `--sarif` were silently ignored** by every task except
  `--audit-so`. ACVP and KEM runs now emit reports; a task with none says so
  instead of leaving an empty path.
- **A target the dynamic linker could not load raised a traceback** out of
  the CLI instead of being reported as cannot-verify.
- **Two report-producing tasks in one invocation** overwrote each other's
  `--json` file without saying so.
- Compiler diagnostics are no longer discarded to `/dev/null`, where a broken
  build looked identical to a missing compiler. Engine compilation no longer
  goes through a shell.

### Changed

- **The self-suite now distinguishes a check that could not run from one that
  ran and failed.** A missing `coqc` was recorded as a *failed* test, so the
  headline read `151/158` — seven broken checks — when nothing was broken.
  Worse, none of those ten sites registered with `integrity_report()`, so a run
  without coq and sympy still announced *"full coverage: every engine built,
  every dependency present"* while seven checks had silently not run. That is
  the hole the whole `DEGRADED` mechanism exists to close, in the one codebase
  it was never pointed at.

  `AuditResult.add_skip()` adds the third state. Skipped checks are excluded
  from the ratio, print as `⊘` rather than `❌`, and register their missing
  dependency. The same run now reports `151/151 passed (7 SKIPPED)` and names
  all four absent dependencies — `coq`, `cryptominisat`, `slh-dsa`, `sympy` —
  where it previously named two.

  This is the `PQV000` / `PQV006` distinction — cannot-verify versus
  verified-and-failed — applied to pq-verify's own suite, which had it for
  everyone else's code and not its own. A tool that ran and rejected a
  certificate is still a failure; only absence, timeout and startup failure
  became skips.

- **`main()` returns its results**, so the self-suite can be asserted rather
  than merely run. It printed a tally nothing checked, which is how seven
  skipped checks read as failures for as long as they did.

### Added

- **`--emit-prompt <paramset>` / `--verify-response <file>`** — verification for
  implementations that cannot be `dlopen`ed: HSMs, sealed vendor binaries,
  builds with the transform inlined. `--emit-prompt` writes the ACVP questions
  for a parameter set from the pinned bundle, with no answers in the file;
  `--verify-response` checks each answer byte-exact against the pinned values.
  All 18 parameter sets across ML-KEM, ML-DSA and SLH-DSA. Raw ACVP response
  documents are accepted alongside pq-verify's own schema.
  - A question is only asked if the bundle holds an answer for it, so no
    response can be scored against a blank.
  - Unanswered questions are counted. A response covering 3 of 205 reports
    `3 of 205 asked` and `INCOMPLETE`, never `3/3 PASS`. Groups nobody answered
    print `NOT RUN`, not `FAIL`.
- **`artifact` on every report** — `sha256 <hash>` where a file was loaded,
  `none — <reason>` where none was. Binding is recorded independently of the
  verdict: a library exposing no derandomised entry points reports its hash
  (the file was read) with status `CANNOT VERIFY` (no vector was driven through
  it). In SARIF the hash lands in `runs[].artifacts[].hashes."sha-256"`.
- **`PQV000`** (warning, an absent check) as distinct from **`PQV006`** (error,
  an answer that is genuinely wrong).
- **CI** — the full suite, the self-suite and all 855 ACVP vectors on Python
  3.9, 3.10, 3.11, 3.12 and 3.13, plus a job that installs the built wheel in a
  clean environment at the declared floor and checks the pinned vectors shipped
  inside it. The matrix covers the entire range `requires-python` declares.
- **A release workflow** (`.github/workflows/release.yml`) that re-runs the full
  matrix at the commit being released, builds at the declared floor, emits
  **SLSA build provenance** and an attested **SPDX SBOM**, creates the tag and
  release, and publishes to PyPI via Trusted Publishing — no API token stored
  anywhere. Provenance cannot be retrofitted, so artifacts built outside this
  workflow can never carry it. Guards refuse to release if `pyproject.toml`,
  `__version__` and the requested version disagree, if the tag already exists,
  or if `CHANGELOG.md` has no section for the version.
- **SECURITY.md**, including the trust boundary that was never written down:
  auditing an untrusted library executes it, by design.
- Guards that hold metadata and code together: every module must parse at the
  declared floor, the floor may not be widened below what is exercised, and no
  backslash may appear inside an f-string expression.

### Compatibility

`to_json()`'s `artifact` argument is optional and output without it is
byte-identical to 2.6.7, so existing consumers of `--audit-so` JSON are
unaffected.

## [2.6.7] — 2026-08-16

Earlier releases are described at
<https://github.com/bigDSanalyst/pq-verify/releases>.
