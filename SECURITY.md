# Security Policy

## Reporting a vulnerability

Report privately through GitHub's **[Report a vulnerability]** button on the
[Security tab](https://github.com/bigDSanalyst/pq-verify/security/advisories/new).
Please do not open a public issue for a security problem.

Expect an acknowledgement within 7 days. If you have not heard back in that
time, escalate by opening a public issue that says only that you sent a private
report and have not had a reply — no details.

## Supported versions

| Version | Supported |
|---------|-----------|
| 2.24.x  | yes |
| 2.10.x, 2.11.x, 2.12.x, 2.13.x, 2.14.x, 2.15.x, 2.16.x, 2.17.x, 2.18.x, 2.19.x, 2.20.x, 2.21.x, 2.22.x, 2.23.x | security fixes only |
| 2.9.x   | security fixes only — upgrade: its failing results exit 0 unless `--fail-on-finding` is passed |
| < 2.9   | no — upgrade |

## What pq-verify does on purpose

**Auditing an untrusted library executes it.**
- `--audit-so`, `--audit-kem`, `--audit-dsa`, `--audit-slhdsa`,
  `--audit-fndsa`, `--audit-mceliece`, `--audit-hqc` and `--audit-hbs` call
  `dlopen` on the path you give them. Loading a shared object runs its
  initialisers before pq-verify calls anything.
- `--audit-contained` loads the library too, in a worker described below.
- `--audit-harness` runs the command you give it.
- `--audit-source` compiles the C source you give it. CBMC only analyses that
  code; the exhaustive test runs it. It links the vendor's `reduce.c` with
  `ntt.c` (ML-KEM) or `rounding.c` (ML-DSA) into a test program, which runs
  with your user's privileges like any other audit.

That is not a flaw — driving the vendor's own code with NIST's vectors is the
entire point — but it means:

> **Treat every `--audit-*` as running the vendor's code, because that is what
> it does.** Audit unfamiliar binaries inside a container, a VM, or a throwaway
> user account, not on a build host with credentials on it.

Since 2.10.0 each audit of a library runs in a separate child process with a
timeout. That contains crashes and hangs, so the report is still written. It
does not keep the library away from its verdict: the child scores the results
in the same process as the library, and the parent takes the verdict the child
sends back. So a library that corrupts memory, or is built to deceive the
audit, can change its own verdict. The child is **not a sandbox** either: it
has your user's privileges, your filesystem and your network. Isolation from a
hostile binary is the container's job.

The child leads a process group of its own, and pq-verify stops the group (the
child and every process the library started that is still in it) at the
deadline, after a crash, and when the audit ends. A process that leaves the
group, as a daemon does by starting a session of its own, is out of
pq-verify's reach; in a container, it stops when the container does.
pq-verify sets no limit on memory, processes or CPU while the audit runs: a
library can use all three until `--audit-timeout`. Those limits are the
container's job too. For example, with the library mounted read-only, which
also means nothing can change the file during the run:

```bash
docker run --rm --memory 4g --pids-limit 256 --cpus 2 \
  -v "$PWD/build:/audit:ro" python:3.12 sh -c \
  'pip install -q "pq-verify[full]" && pq-verify --audit-kem /audit/libmlkem768.so ML-KEM-768'
```

The install needs the network; in an image with pq-verify already installed,
add `--network none`, since the audit itself needs none.

**The contained worker (`--audit-contained`) keeps a library away from its
verdict. It is not a sandbox either.** It runs an ML-KEM library in a worker
process that is sent inputs and returns what the library wrote; the vectors,
the expected answers and the scoring stay in pq-verify's own process. What
that gives you, and what it does not:

- **The verdict.** A library that corrupts memory corrupts the worker's, not
  the scorer's. For the length of the audit pq-verify's process is not
  dumpable, so the worker cannot open its memory, its environment or its open
  files through `/proc`. Its command line stays readable.
- **The file.** The library is loaded from a sealed in-memory copy, hashed as
  it was copied from one open descriptor. Replacing the file on disk during
  the audit changes neither what runs nor what the report names. pq-verify
  reads the copy's symbol table itself, so on this path no other program
  (`nm`, on the other paths) is run on the file outside the worker.
- **What the library may do.** Before the library is mapped, the worker sets
  its core-dump limit to zero, drops its capabilities, sets `no_new_privs`
  and installs a seccomp filter. pq-verify confirms all four in
  `/proc/<pid>/status` and `/proc/<pid>/limits`, and that the library is not
  mapped yet, before it tells the worker to load it. Once it is loaded, and
  again when the audit ends, pq-verify looks for the sealed copy in the
  worker's memory map; a library that makes the map unreadable is not
  verified. The filter is a deny-list. On it: starting a process, running
  another program, a new session or process group; sockets; opening a file for
  writing, creating, renaming, removing or truncating one, changing its mode,
  owner, times or attributes; signalling, tracing or reading another process;
  io_uring; mounts and namespaces; keyrings, System V IPC and POSIX message
  queues. The worker prints it (`pqv_worker --policy`), and a test makes every
  call on it. A library that makes one is killed by the kernel, and the audit
  reports a finding (`ISO-SECCOMP-VIOLATION`). A process still there when the
  audit ends is stopped and reported (`ISO-ESCAPEE`), wherever it has ended
  up: pq-verify adopts what the worker's tree orphans.
- **What it can still do: read any file your user can read.** Your SSH keys,
  your cloud credentials, and NIST's expected answers, which are published
  and which this package ships (`pq_verify/vectors/acvp_vectors.json.gz`).
  The worker is never *sent* an expected answer, but on NIST's vectors it can
  look one up. That is why a contained audit also asks fresh questions, from
  a seed drawn for the run and kept in pq-verify's memory until the worker is
  gone: a library with nothing but a table of published answers fails them.
  They need kyber-py; without it none is asked, and the run says so
  (LIMITS.md).
  A seed you supply with `--fresh-seed` is on the command line, where the
  worker can read it, so that run reproduces a result and asks nothing new.
  The worker can also use CPU and memory until it is stopped, and make any
  system call that is not on the list: the list names what pq-verify knows to
  be dangerous, and proves nothing about the rest.
- **What it does not address.** A library that computes correctly while it is
  being audited and differently when it is not. No test of behaviour does.

So the rule above holds here too: run a binary you do not trust in a container
or a VM. The worker runs on x86-64 Linux; anywhere else, and wherever the
filter cannot be installed or confirmed, the result is `CANNOT VERIFY`.

**Audit builds must never ship.** The randomness harness
(`pq_verify/harness/pqv_randombytes.c`) replaces `randombytes()` with a queue
of caller-chosen bytes, and a pqv_hbs adapter signs at any leaf index it is
given with no one-time-use state. Both are correct for an audit and
catastrophic in production. `pq-verify --check-no-harness lib.so` exits 1 if
either is present; run it on release artifacts.

The prompt/response path (`--emit-prompt` / `--verify-response`) exists partly
for this reason: it never loads anything, so it carries none of this risk. The
report says which applies to each run, in the `artifact` field.

Pose **fresh** questions on that path (`--emit-prompt SET --fresh-key K`).
Without `--fresh-key` the questions are NIST's published ones, whose answers
are public — a matching response then shows only that the answers were
obtained. Keep `K` private: it is the seed the questions were derived from.

Other things that are deliberate, not bugs:

- **The C engines are compiled at runtime** with `gcc` and `g++`, from source
  shipped in the package (`pq_verify/core.py` and `pq_verify/engines/`), into
  a private `0700` directory created per process.
  Where no compiler is available the affected checks are reported as skipped
  rather than passed.
- **`PQV_CFL_SO`**, if set, is `dlopen`ed. It must be an absolute path, it is
  never discovered implicitly, and it is only an optional benchmark.
- **Vectors are pinned and offline by default.** `--live` opts in to fetching
  from NIST's GitHub; only then does the tool make a network request.

## Out of scope

- Findings that require an attacker who can already write the files you are
  asking pq-verify to audit, or the package's own installed files.
- Optional dependencies (`kyber-py`, `dilithium-py`, `sympy`, `coq`,
  `cryptominisat`) — report those upstream.
- The parameter estimator producing a different security estimate than another
  estimator. That is a modelling disagreement; open a normal issue with the
  parameters so it can be compared.

## Fixed in 2.17.3

Found by asking what a vendor's own files can do to the person reading the
result. Tests in `tests/test_pqverify.py` feed each path such a file.

- **Vendor text acting on the terminal and the CI log (CWE-150, CWE-117).**
  `--verify-response`, `--verify-hybrid` and `--audit-harness` print strings
  the vendor wrote: the implementation it names, the hash it asserts, an
  identifier that did not match. An escape sequence in one could erase a line,
  print `RESULT: VERIFIED` and hide the real verdict; a line break followed by
  `::`, or `##[` anywhere in a line (the runner's older form, which it still
  obeys), became a GitHub Actions workflow command: an error annotation, a
  mask over the verdict in the log, an output of the step. The exit status
  and the JSON and SARIF reports were not affected, and the Action writes its
  outputs after pq-verify has run, which replaces any set this way, unless
  its step stops early, with exit 2, on a configuration error. Those strings
  are now printed with their control characters escaped and `##[` written
  `##\x5b`, and everything pq-verify prints passes through a filter that
  does the same to whatever reaches it anyway and keeps any line from
  starting with `::`. What a library the audit loads writes itself does not
  ([LIMITS.md](LIMITS.md#what-a-pass-is-about)).

## Fixed in 2.7.0

Both were found by auditing this repository against its own standards, and both
are demonstrated by tests in `tests/test_pqverify.py` so they cannot return.

- **Untrusted library load (CWE-426).** The CFL benchmark loaded
  `./libgf2_cfl.so` from the current working directory and `/tmp/libgf2_cfl.so`
  if either existed. `ctypes.CDLL` runs a library's constructors, so anyone who
  could write the directory pq-verify ran in — routinely a vendor build tree or
  an extracted tarball — or any local user, via `/tmp`, got arbitrary code
  execution inside the verifying process. The library is now opt-in by absolute
  path via `PQV_CFL_SO` and is never discovered implicitly.
- **Symlink-following writes to predictable paths (CWE-59).** Generated C and
  Coq sources were written to fixed paths such as `/tmp/pqv_gf2.c`.
  `open(path, 'w')` follows symlinks, so a local user who pre-created one of
  those paths as a symlink caused an arbitrary file overwrite with the running
  user's privileges. All generated files now go to a per-process `mkdtemp`
  directory with mode `0700`.

Users of 2.6.7 and earlier on shared or multi-user hosts should upgrade.
