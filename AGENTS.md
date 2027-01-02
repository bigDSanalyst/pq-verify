# AGENTS.md

For coding agents. The README is the reference; this page is what an agent
most often gets wrong. `tests/test_agent_docs.py` holds it to the code.

## Using pq-verify

- **Exit status.** 0 verified; 1 a task found problems or could not verify;
  2 bad input. Gate on the exit status, not on the text.
- **PQV000 and PQV015 are never a pass.** PQV000 (CannotVerify): the run could
  not verify. PQV015 (VerificationUnavailable): a check the run was asked for
  did not run. Report either as not verified, never as clean.
- **One implementation per audit.** When a library holds several (liboqs: its
  public API and each backend), name one with `--symbol-prefix PREFIX`, for
  example `OQS_KEM_ml_kem_768_` or `PQCP_MLKEM_NATIVE_MLKEM768_X86_64_`.
- **Never audit under `pull_request_target`.** The library runs inside the job,
  with its permissions and secrets, and can make the audit report a pass it
  did not earn. Audit only a build the job would run anyway.
- **Not a sandbox.** Neither the audit child nor `--audit-contained` is one.
  The child scores in the library's own process, so the library can change
  its verdict. The contained worker keeps the verdict away from it, but its
  filter refuses only the system calls known to be dangerous, with no limit
  on memory or CPU. Audit a binary you do not trust in a container or a VM.
- **Release jobs** run `pq-verify --check-no-harness PATH`: it exits 1 if PATH
  holds pq-verify's deterministic randombytes() harness or a pqv_hbs adapter,
  test scaffolding that must never ship.
- **What a result is about.** The report binds it to the bytes that ran:
  `artifact.sha256` (the audited file, hashed before and after the run),
  `artifact.loaded_objects` (the shared objects loaded with it and kept, but
  not one that Python had loaded before, often the system's libcrypto) and
  `artifact.loader_environment` (any `LD_PRELOAD` or `LD_LIBRARY_PATH`).
  Check these, not the file name.
- **Prompts.** Always `pq-verify --emit-prompt SET --fresh-key FILE`. Without
  `--fresh-key` the questions are NIST's published ones, whose answers are
  public: a matching response shows they were obtained, not computed.

## Developing pq-verify

- **Tests.** `python -m pytest tests/ -q` from the repo root is what CI runs,
  about 25 min on 2 cores. Run the test files you touched first.
- **Never read `pq_verify/core.py` or `tests/test_pqverify.py` whole** (about
  100k and 190k tokens). `git grep`, then read the lines you need.
- **What must move together.** The tests named here fail when one half moves:
  - a new rule: `report.RULES` and the README's rule table
    (`tests/test_structural_routing.py`);
  - a new Action input: the README's input table
    (`test_readme_documents_every_action_input_and_audit_mode`);
  - a toolchain pin: its EVIDENCE.md row (`tests/test_toolchain_assertions.py`);
  - a Python version: `tests.yml`'s and `release.yml`'s matrices, the
    classifiers, README.md and ARCHITECTURE.md
    (`tests/test_python_versions.py`);
  - a condition in `pq_verify/verdict.py`, or in response.py's `_compare` or
    `_score_lms_siggen`: its unit test in `tests/test_scoring_units.py`
    (`tests/test_inward_mutation.py`).
- **Workflows.** Actions are pinned by commit SHA, and Action inputs reach shell
  steps through `env:`, never inline. The zizmor job checks both.
- **Every new check or claim** ships a negative control that fails on its
  parent commit, and an EVIDENCE.md row.
- **Vendor audits.** The rows and their mutants live in
  `tools/vendor_audits.json`; re-run one scheme with
  `python3 tools/vendor_audit.py --only <scheme>`.
- **NIST vectors** are re-pinned only with `tools/doctor.py`
  (docs/REPINNING.md), on stock zlib: there the archives it writes reproduce
  the shipped ones byte for byte.
