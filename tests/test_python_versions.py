"""The Pythons pq-verify names are the ones its test suite runs on.

tests.yml runs the whole suite on every Python in its matrix. The package's
classifiers, the release workflow and the documents name those versions too,
and the workflows, the Action, the container image and the container command in
SECURITY.md each run pq-verify on one of them. Only the lowest was held to
anything: the image moved to Python 3.15, which the suite had never run on,
with every check green.

(a) The matrix is every version from requires-python up, with none left out.
(b) The classifiers, the release workflow (the versions it tests before a
    release, and the notes it writes), README.md and ARCHITECTURE.md name
    exactly those versions.
(c) Each Python that a workflow, the Action, the Dockerfile or SECURITY.md's
    command picks is one of them.

Read as text, as test_oci_image.py does: CI need not have a YAML parser.
"""
import pathlib
import re

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
TESTS = ".github/workflows/tests.yml"
RELEASE = ".github/workflows/release.yml"


def _read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def _matrix(path):
    """The versions in a workflow's one `python: [...]` matrix, in order."""
    found = re.findall(r"(?m)^\s+python:\s*\[(.*)\]\s*$", _read(path))
    assert len(found) == 1, f"{path} has {len(found)} Python matrices, not one"
    return re.findall(r'"(3\.\d+)"', found[0])


def _minor(version):
    return int(version.split(".")[1])


# -- (a) the matrix ---------------------------------------------------------------

def test_a_the_suite_runs_on_every_version_from_the_floor_up():
    floor = re.search(r'(?m)^requires-python\s*=\s*">=(3\.\d+)"', _read("pyproject.toml"))
    assert floor, "pyproject.toml has no requires-python of the form >=3.N"
    versions = _matrix(TESTS)
    assert versions == [f"3.{m}" for m in range(_minor(floor.group(1)), _minor(versions[-1]) + 1)]


# -- (b) what names the versions --------------------------------------------------

def test_b_the_classifiers_are_the_versions_the_suite_runs_on():
    named = re.findall(r'"Programming Language :: Python :: (3\.\d+)"', _read("pyproject.toml"))
    assert named == _matrix(TESTS)


def test_b_a_release_is_tested_on_the_same_versions():
    assert _matrix(RELEASE) == _matrix(TESTS)


@pytest.mark.parametrize("path", ["README.md", "ARCHITECTURE.md", RELEASE])
def test_b_a_range_of_versions_is_the_one_the_suite_runs_on(path):
    versions = _matrix(TESTS)
    named = re.findall(r"\b(3\.\d+)(?:\s+through\s+|-)(3\.\d+)\b", _read(path))
    assert named, f"{path} no longer names the range: drop it from this test"
    assert set(named) == {(versions[0], versions[-1])}


def test_b_the_readme_lists_each_version():
    named = re.findall(r"\((3\.\d+(?:,\s+3\.\d+)+)\)", _read("README.md"))
    assert [re.split(r",\s+", n) for n in named] == [_matrix(TESTS)]


# -- (c) what picks one -----------------------------------------------------------

def _set_up(path):
    """The versions that a workflow or the Action sets up, a matrix's included.
    Any other expression is returned as it stands: it is no version."""
    text = _read(path)
    named = [v.strip("\"'") for v in
             re.findall(r"(?m)^\s+python-version:\s*(\$\{\{.*?\}\}|\S+)", text)]
    assert len(named) == text.count("uses: actions/setup-python@"), \
        f"{path} sets up a Python without naming its version"
    return [v for name in named
            for v in (_matrix(path) if name == "${{ matrix.python }}" else [name])]


def test_c_whatever_picks_a_python_picks_one_the_suite_runs_on():
    """What the workflows and the Action set up, and the python images that the
    Dockerfile builds on and SECURITY.md's command runs in."""
    files = [str(f.relative_to(ROOT)) for f in sorted((ROOT / ".github/workflows").glob("*.yml"))]
    picked = {path: _set_up(path) for path in files + ["action.yml"]}
    assert picked[TESTS] and picked["action.yml"], "nothing sets up a Python"
    for path, image in (("Dockerfile", r"(?m)^FROM\s+(?:\S*/)?python:(\d+\.\d+)"),
                        ("SECURITY.md", r"\spython:(\d+\.\d+)")):
        picked[path] = re.findall(image, _read(path))
        assert picked[path], f"{path} names no python image with a version"
    versions = _matrix(TESTS)
    assert {where: got for where, got in picked.items() if set(got) - set(versions)} == {}
