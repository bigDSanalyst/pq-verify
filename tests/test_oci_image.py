"""The OCI image: pq-verify's release wheel, in a container CI builds.

pq-verify had no container image. One is built here from the wheel a release
ships (the attested bytes, not a rebuild from source), on a base image pinned
by digest, running as a user that is not root. A release alone publishes it,
to GHCR; a pull request builds and runs it and pushes nothing.

(a) The Dockerfile pins every base image by digest. It installs pq-verify
    from the wheel in its build context, with the extras pinned by
    constraints-reference.txt, and never by name from an index or from
    source. .dockerignore keeps the context to the wheel and that file. The
    image runs as a user that is not root, with ENTRYPOINT ["pq-verify"].
(b) oci-image.yml builds the image on a pull request and runs it, holding no
    registry login and no permission to write packages. Only one job pushes:
    release.yml's, which waits for the build job and builds from the `dist`
    artifact that job made and attested. It checks that artifact against
    SHA256SUMS.txt, rebuilds nothing, pushes to GHCR and attests the image.
    Both workflows pin their actions by commit and give their scripts every
    input through `env:`.
(c) The README documents the image: where it is, how to run it, how to check
    it, and that releases up to v2.23.0 have none.

Read as text, as test_pqverify.py reads action.yml: CI need not have a YAML
parser.
"""
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
WORKFLOWS = ROOT / ".github" / "workflows"
IMAGE = "ghcr.io/bigdsanalyst/pq-verify"


def _read(path):
    assert path.exists(), f"{path.relative_to(ROOT)} does not exist"
    return path.read_text()


def _instructions():
    """The Dockerfile's instructions, as (INSTRUCTION, arguments), each with
    its continuation lines joined and comment lines dropped."""
    out, cur = [], ""
    for line in _read(ROOT / "Dockerfile").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        cur = f"{cur} {s}" if cur else s
        if cur.endswith("\\"):
            cur = cur[:-1].rstrip()
            continue
        word, _, rest = cur.partition(" ")
        out.append((word.upper(), rest.strip()))
        cur = ""
    return out


def _code(text):
    """A workflow's text without its comment lines."""
    return "\n".join(l for l in text.splitlines() if not l.lstrip().startswith("#"))


def _top(text, key):
    """The block of a workflow's top-level `key:`, up to the next top-level key."""
    m = re.search(rf"(?ms)^{key}:[ \t]*\n(.*?)(?=^\S|\Z)", _code(text) + "\n")
    assert m, f"no top-level {key}:"
    return m.group(1)


def _jobs(text):
    """{job id: its text}, from a workflow's `jobs:` mapping."""
    parts = re.split(r"(?m)^  ([A-Za-z0-9_-]+):[ \t]*\n", text.split("\njobs:\n", 1)[1])
    return dict(zip(parts[1::2], parts[2::2]))


def _scripts(text):
    """Every `run` script in a workflow or a job's text: the block under
    `run: |`, indented past the key, or a one-line `run:`'s value."""
    lines, out = text.splitlines(), []
    for i, line in enumerate(lines):
        m = re.match(r"^(\s*)(?:- )?run:[ \t]*(.*)$", line)
        if not m:
            continue
        if m.group(2) and m.group(2)[0] not in "|>":
            out.append(m.group(2))
            continue
        body = []
        for nxt in lines[i + 1:]:
            if nxt.strip() and len(nxt) - len(nxt.lstrip()) <= len(m.group(1)):
                break
            body.append(nxt)
        out.append("\n".join(body))
    return out


# -- (a) the Dockerfile -----------------------------------------------------------

def test_a_every_base_image_is_pinned_by_digest():
    """A tag can be moved to other bytes; a digest cannot."""
    froms = [next(t for t in args.split() if not t.startswith("--"))
             for word, args in _instructions() if word == "FROM"]
    assert froms, "the Dockerfile has no FROM"
    assert [f for f in froms if not re.search(r"@sha256:[0-9a-f]{64}$", f)] == [], froms


def test_a_pq_verify_comes_from_the_wheel_in_the_build_context():
    """From the wheel copied in, its extras at the versions
    constraints-reference.txt pins; never `pip install pq-verify` from an
    index, never from source (`.`, -e). .dockerignore keeps the build context
    to the wheel and the constraints file, so the source is not there to use."""
    ins = _instructions()
    pips = [a for w, a in ins if w == "RUN" and re.search(r"\bpip3?\s+install\b", a)]
    assert pips, "the Dockerfile installs nothing with pip"
    assert [a for w, a in ins if w in ("COPY", "ADD") and re.match(r"(--\S+\s+)*dist/", a)], \
        "the Dockerfile copies no wheel from dist/"
    for run in pips:
        assert ".whl" in run, run
        assert "-c /tmp/constraints-reference.txt" in run or "--constraint" in run, run
        for command in re.findall(r"pip3?\s+install\b[^;&|]*", run):
            assert not re.search(r"""\spq[-_]verify(\[|\s|$|=|<|>|'|")""", command), command
            assert not re.search(r"\s(-e|--editable)\s|\s\.(/\S*)?(\s|$)", command), command
    patterns = [l.strip() for l in _read(ROOT / ".dockerignore").splitlines()
                if l.strip() and not l.strip().startswith("#")]
    assert patterns[:1] == ["*"], patterns
    assert sorted(patterns[1:]) == ["!constraints-reference.txt", "!dist/*.whl"], patterns


def test_a_the_image_runs_as_a_user_that_is_not_root():
    ins = _instructions()
    last = max(i for i, (w, _) in enumerate(ins) if w == "FROM")
    users = [a for w, a in ins[last:] if w == "USER"]
    assert users, "the image runs as root: no USER after its last FROM"
    assert users[-1].split(":")[0] not in ("root", "0"), users


def test_a_the_entrypoint_is_pq_verify():
    entry = [a for w, a in _instructions() if w == "ENTRYPOINT"]
    assert entry and entry[-1] == '["pq-verify"]', entry


# -- (b) the workflows that build and publish it ----------------------------------

def test_b_a_pull_request_builds_and_runs_the_image_and_pushes_nothing():
    text = _read(WORKFLOWS / "oci-image.yml")
    assert re.search(r"(?m)^  pull_request:", _top(text, "on")), _top(text, "on")
    code = _code(text)
    for word in ("docker push", "docker login", "packages: write", "id-token: write", "ghcr.io"):
        assert word not in code, word
    scripts = "\n".join(_scripts(text))
    assert "python -m build" in scripts and "docker build" in scripts, scripts
    assert re.search(r"docker run --rm \S+ --version", scripts), scripts


def test_b_only_a_release_pushes_and_from_its_attested_wheel():
    text = _read(WORKFLOWS / "release.yml")
    assert re.findall(r"(?m)^  ([a-z_]+):", _top(text, "on")) == ["workflow_dispatch"]
    jobs = _jobs(text)
    pushing = sorted(n for n, body in jobs.items() if "docker push" in _code(body))
    assert len(pushing) == 1, f"jobs that push an image: {pushing}"
    job = _code(jobs[pushing[0]])
    assert re.search(r"(?m)^    needs:\s*\[?\s*build\b", job), "it does not wait for the build"
    assert "if: ${{ !inputs.publish_only }}" in job, job
    assert "packages: write" in job and "attestations: write" in job, job
    assert re.search(r"uses: actions/download-artifact@[0-9a-f]{40}", job), job
    assert re.search(r"(?m)^\s+name: dist\s*$", job), "not the build job's dist artifact"
    scripts = "\n".join(_scripts(job))
    assert "sha256sum -c SHA256SUMS.txt" in scripts, scripts
    assert not re.search(r"python -m build|pip wheel|setup\.py", scripts), scripts
    assert re.search(r"ghcr\.io/\$\{GITHUB_REPOSITORY,,\}", scripts), scripts
    assert re.search(r"uses: actions/attest-build-provenance@[0-9a-f]{40}", job), job
    # and the build job made that artifact, after attesting it
    build = _code(jobs["build"])
    assert build.index("actions/attest-build-provenance@") < build.index(
        "actions/upload-artifact@"), "the dist artifact is uploaded before it is attested"


def test_b_actions_are_pinned_and_inputs_reach_scripts_through_env():
    """A template in a script is pasted in before the shell reads it, so an
    input there is code; every action is pinned to a commit."""
    for name in ("oci-image.yml", "release.yml"):
        text = _read(WORKFLOWS / name)
        for line in _code(text).splitlines():
            m = re.search(r"\buses:\s*(\S+)", line)
            if m and not m.group(1).startswith("./"):
                assert re.fullmatch(r"[\w.-]+/[\w./-]+@[0-9a-f]{40}", m.group(1)), (name, line)
        assert [s for s in _scripts(text) if "${{" in s] == [], name


# -- (c) the README --------------------------------------------------------------

def test_c_the_readme_documents_the_image():
    readme = _read(ROOT / "README.md")
    m = re.search(r"(?ms)^## Container image\n(.*?)(?=^## |\Z)", readme)
    assert m, "the README has no Container image section"
    section = m.group(1)
    for word in ("docker run --rm", IMAGE, f"gh attestation verify oci://{IMAGE}",
                 "release.yml", "not root", "v2.23.0"):
        assert word in section, (word, section[:600])
