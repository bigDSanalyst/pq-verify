"""What a contained audit knows of the files its worker has mapped.

pq-verify reads the worker's memory map from /proc three times: before the
library is loaded, when the sealed copy must not be in it; once it is loaded,
when the copy must be; and when the audit ends, when it must still be.
artifact.loaded_objects is what the last two showed. The last tests hold what
LIMITS.md says is not in it, for the other library audits too.

Two files with one inode number cannot be had on demand without mounting
filesystems, so the tests that need them change the numbers in the map's text
on its way from /proc, to what the kernel writes when they are the same.
"""
import hashlib
import io
import json
import os
import pathlib
import shutil
import signal
import subprocess

import pytest

from tests.test_pqverify import (_cli, _contained, _contained_or_skip, _failing,
                                 _worker_preload)

ROOT = pathlib.Path(__file__).resolve().parent.parent
SEALED = "/memfd:pqv-library (deleted)"                # the sealed copy's path in a map
UNCONFIRMED = "containment could not be confirmed once the library was loaded: "
UNREADABLE = (UNCONFIRMED + "the worker's memory map can no longer be read (Permission "
              "denied), so what it runs cannot be listed")
NOT_THERE = UNCONFIRMED + "the sealed copy is not among the files the worker has mapped"


def _build(out, source, *more):
    src = out.with_suffix(".c")
    src.write_text(source)
    subprocess.run([shutil.which("cc") or "gcc", "-std=gnu11", "-O1", "-fPIC", "-shared",
                    "-o", str(out), str(src), *map(str, more)],
                   check=True, capture_output=True)
    return out


def _kem(tmp_path, source="", *more):
    """A correct ML-KEM-512 library with `source` compiled into it."""
    _contained_or_skip()
    return str(_build(tmp_path / "libkem.so", source, "-DK=2",
                      ROOT / "tests" / "data" / "mlkem_ref.c", *more, "-ldl"))


def _second(tmp_path):
    """Another library, for the first to use."""
    _contained_or_skip()
    return _build(tmp_path / "libsecond.so", "int pqv_second(void) { return 7; }\n")


_USES_SECOND = "int pqv_second(void);\nint pqv_uses(void) { return pqv_second(); }\n"


def _sha256(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def _listed(objects):
    return {o["path"]: o["sha256"] for o in objects}


def _maps_through(monkeypatch, edit):
    """Let edit(reading, pid, lines) change each memory map the contained
    audit reads; `reading` counts them from 1. Returns the list of readings."""
    C, real, readings = _contained_or_skip(), open, []

    def opened(path, *a, **kw):
        fh = real(path, *a, **kw)
        if not (str(path).startswith("/proc/") and str(path).endswith("/maps")):
            return fh
        with fh:
            lines = fh.readlines()
        readings.append(str(path))
        return io.StringIO("".join(edit(len(readings), int(path.split("/")[2]), lines)))
    monkeypatch.setattr(C, "open", opened, raising=False)
    return readings


def _renumbered(monkeypatch, files):
    """files(device, number), called with the sealed copy's, says which device
    and number the map is to give for other paths: {path: (device, number)}."""
    C = _contained_or_skip()
    pins, pin = [], C.pin
    monkeypatch.setattr(C, "pin", lambda path: pins.append(pin(path)) or pins[-1])

    def edit(_reading, _pid, lines):
        st = os.fstat(pins[-1].fd)
        given = files(f"{os.major(st.st_dev):02x}:{os.minor(st.st_dev):02x}", st.st_ino)
        out = []
        for line in lines:
            parts = line.split(None, 5)
            if len(parts) == 6 and parts[5].rstrip("\n") in given:
                parts[3:5] = map(str, given[parts[5].rstrip("\n")])
                line = " ".join(parts)
            out.append(line)
        return out
    _maps_through(monkeypatch, edit)


# ----------------------------------------------------------------------
# which file is which
# ----------------------------------------------------------------------

@pytest.mark.parametrize("shared", ["number", "device"])
def test_a_file_that_shares_one_with_the_sealed_copy_is_not_the_library(
        tmp_path, monkeypatch, shared):
    """The sealed copy was looked for by its inode number alone. Memory files
    are numbered from the start of the machine, and files on the disk have
    numbers of their own: on a machine that had just started, the 38th audit
    of one correct library got the number of the dynamic loader's file, and
    was CANNOT VERIFY, "the library was mapped before pq-verify asked for
    it". Here the worker's own program has the sealed copy's number, or is on
    its device, as every other memory file is."""
    exe, so = _contained_or_skip().worker()[0], _kem(tmp_path)
    _renumbered(monkeypatch, lambda device, number: {
        exe: ("00:fe", number) if shared == "number" else (device, number + 1)})
    r = _contained(so)
    assert r["status"] == "VERIFIED", r.get("reason")
    assert r["containment"]["library_mapped_before_asked"] is False
    assert _listed(r["loaded_objects"]) == {SEALED: _sha256(so)}


@pytest.mark.parametrize("shared", [
    "its number with the worker's program", "its number and device with the worker's program",
    "its number with the sealed copy", "its device with the sealed copy"])
def test_a_mapped_file_is_listed_as_what_it_is(tmp_path, monkeypatch, shared):
    """A library the audited one needs was left out of
    artifact.loaded_objects, and the audit VERIFIED, if its inode number was
    that of a file the worker had mapped before. Its filesystem can be
    another one; or both files are in an overlay whose layers are on two, and
    the map gives the overlay's device for both. If its number was the sealed
    copy's, it could be listed as the sealed copy, with the audited library's
    sha256: the system's libtasn1 was, when the numbers met."""
    exe, second = _contained_or_skip().worker()[0], str(_second(tmp_path))
    so, own = _kem(tmp_path, _USES_SECOND, second), os.stat(second).st_ino
    _renumbered(monkeypatch, lambda device, number: {
        "its number with the worker's program": {exe: ("00:fd", own), second: ("00:fe", own)},
        "its number and device with the worker's program": {exe: ("00:fe", own),
                                                            second: ("00:fe", own)},
        "its number with the sealed copy": {second: ("00:fe", number)},
        "its device with the sealed copy": {second: (device, own)}}[shared])
    r = _contained(so)
    assert r["status"] == "VERIFIED", r.get("reason")
    # No hash where the map was given a number that the file does not have.
    digest = None if shared == "its number with the sealed copy" else _sha256(second)
    assert _listed(r["loaded_objects"]) == {second: digest, SEALED: _sha256(so)}
    assert [o["path"] for o in r["loaded_objects"] if o.get("sealed_copy_of")] == [SEALED]


def test_a_file_replaced_since_it_was_mapped_has_no_hash(tmp_path, monkeypatch):
    """What has its name by then is not what ran."""
    second = _second(tmp_path)
    so = _kem(tmp_path, _USES_SECOND, second)

    def replaced(reading, _pid, lines):
        if reading == 2:
            (tmp_path / "another").write_bytes(b"another file")
            os.replace(tmp_path / "another", second)
        return lines
    _maps_through(monkeypatch, replaced)
    r = _contained(so)
    assert r["status"] == "VERIFIED", r.get("reason")
    assert _listed(r["loaded_objects"]) == {str(second): None, SEALED: _sha256(so)}


def test_a_file_deleted_during_the_audit_keeps_its_place(tmp_path, monkeypatch):
    """The map then marks its path "(deleted)". That must not make the
    worker's own program a file the library loaded, or list a library the
    worker had loaded by then a second time."""
    C = _contained_or_skip()
    (exe, built), mine = C.worker(), tmp_path / "pqv_worker"
    shutil.copy2(exe, mine)
    monkeypatch.setattr(C, "worker", lambda: (str(mine), built))
    second = _second(tmp_path)
    so, digest, maps = _kem(tmp_path, _USES_SECOND, second), _sha256(second), []
    real = C.ContainedHarness.close

    def close(self):
        if not self._closed:
            mine.unlink()
            second.unlink()
            maps.append(pathlib.Path(f"/proc/{self.proc.pid}/maps").read_text())
        real(self)
    monkeypatch.setattr(C.ContainedHarness, "close", close)
    r = _contained(so)
    assert f"{mine} (deleted)\n" in maps[0] and f"{second} (deleted)\n" in maps[0]
    assert r["status"] == "VERIFIED", r.get("reason")
    assert [(o["path"], o["sha256"]) for o in sorted(r["loaded_objects"],
                                                     key=lambda o: o["path"])] == \
        sorted([(str(second), digest), (SEALED, _sha256(so))])


# ----------------------------------------------------------------------
# not mapped before the load, mapped after it
# ----------------------------------------------------------------------

def test_a_library_mapped_before_it_was_asked_for_cannot_verify(tmp_path, monkeypatch):
    """Nothing tested that pq-verify notices: a look that never found the
    library would have passed every test. Here the worker really maps the
    sealed copy as it starts."""
    so = _kem(tmp_path)
    _worker_preload(monkeypatch, _build(tmp_path / "libearly.so", """
#include <stdlib.h>
#include <sys/mman.h>
__attribute__((constructor)) static void early(int argc, char **argv)
{
    if (argc < 2 || mmap(0, 4096, PROT_READ, MAP_PRIVATE, atoi(argv[1]), 0) == MAP_FAILED)
        abort();
}
"""))
    r = _contained(so)
    assert (r["status"], r["verified"], r["total"]) == ("CANNOT VERIFY", False, 0)
    assert r["reason"] == ("containment could not be confirmed: the library was mapped "
                           "before pq-verify asked for it")
    assert r["containment"]["library_mapped_before_asked"] is True
    assert r["loaded_objects"] == []


@pytest.mark.parametrize("reading", [2, 3], ids=["once loaded", "when the audit ends"])
@pytest.mark.parametrize("shown, why", [("nothing", UNREADABLE), ("the rest", NOT_THERE)],
                         ids=["unreadable", "without the library"])
def test_the_sealed_copy_must_be_seen_once_it_is_loaded(tmp_path, monkeypatch, reading,
                                                        shown, why):
    """That the library was not mapped before the load is known from a look
    at the worker's map that did not find it. The same look has to find it
    afterwards, or it says nothing. An audit that could not read the map
    then, or did not find the library there, was VERIFIED."""
    so = _kem(tmp_path)

    def edit(n, _pid, lines):
        if n < reading:
            return lines
        if shown == "nothing":
            raise PermissionError(13, "Permission denied")
        return [l for l in lines if not l.endswith(f" {SEALED}\n")]
    readings = _maps_through(monkeypatch, edit)
    r = _contained(so)
    assert (r["status"], r["verified"], r.get("reason")) == ("CANNOT VERIFY", False, why)
    assert len(readings) == reading                     # not looked at again after that
    assert bool(r["total"]) is (reading == 3)           # nor asked anything, if at the start


def _sees_every_map():
    """Whether this process has CAP_SYS_PTRACE, as root outside a container."""
    with open("/proc/self/status") as fh:
        caps = next(int(l.split()[1], 16) for l in fh if l.startswith("CapEff"))
    return bool(caps >> 19 & 1)


@pytest.mark.parametrize("when", ["loaded", "called"])
def test_a_library_that_hides_the_workers_map_cannot_be_verified(tmp_path, when):
    """prctl(PR_SET_DUMPABLE, 0) is not on the filter's list, and after it
    /proc shows the worker's map only to a process with CAP_SYS_PTRACE. The
    audit was VERIFIED, exit 0, with no list of what ran and no word about
    it. To a process that has the capability, nothing is hidden."""
    attribute, define = (("__attribute__((constructor)) ", ()) if when == "loaded" else
                         ("", ("-DPQV_HOOK=pqv_hide",)))
    so = _kem(tmp_path, f"#include <sys/prctl.h>\n{attribute}void pqv_hide(void)\n"
                        "{ prctl(PR_SET_DUMPABLE, 0L, 0L, 0L, 0L); }\n", *define)
    out = tmp_path / "r.json"
    code, text = _cli("--audit-contained", so, "ML-KEM-512", "--accumulated", "0",
                      "--json", str(out))
    doc = json.loads(out.read_text())
    listed = _listed(doc["artifact"].get("loaded_objects") or [])
    if _sees_every_map():
        assert (doc["status"], listed) == ("VERIFIED", {SEALED: _sha256(so)}), text
        return
    assert (code, doc["status"], doc["verified"]) == (1, "CANNOT VERIFY", False), text
    assert [f for f in doc["findings"] if UNREADABLE in f], doc["findings"]
    assert listed == ({} if when == "loaded" else {SEALED: _sha256(so)})
    assert bool(doc["summary"]["checks_total"]) is (when == "called")


def test_wrong_answers_stand_beside_a_map_that_cannot_be_read(tmp_path, monkeypatch):
    """CANNOT VERIFY in their place would hide them."""
    so = _kem(tmp_path, "", "-DMUT_NO_REJECT")

    def edit(n, _pid, lines):
        if n == 3:
            raise PermissionError(13, "Permission denied")
        return lines
    _maps_through(monkeypatch, edit)
    r = _contained(so)
    assert (r["status"], r["verified"], _failing(r)) == ("FINDINGS PRESENT", False, {"decaps"})
    assert UNREADABLE in r["harness_notes"]


def test_a_worker_that_died_is_not_one_that_hid(tmp_path, monkeypatch):
    """A process that is exiting has an empty map. The reason is its death."""
    so = _kem(tmp_path)

    def edit(n, pid, lines):
        if n < 2:
            return lines
        os.kill(pid, signal.SIGKILL)
        return []
    _maps_through(monkeypatch, edit)
    r = _contained(so)
    assert r["status"] == "CANNOT VERIFY" and UNCONFIRMED not in r["reason"]
    assert r["reason"].startswith("the worker was killed by SIGKILL: "), r["reason"]


# ----------------------------------------------------------------------
# what is not in artifact.loaded_objects
# ----------------------------------------------------------------------

def _loaded_objects(tmp_path, route, so):
    out = tmp_path / "r.json"
    _, text = _cli(route, so, "ML-KEM-512", "--accumulated", "0", "--json", str(out))
    doc = json.loads(out.read_text())
    assert doc["status"] == "VERIFIED", text
    return _listed(doc["artifact"]["loaded_objects"])


@pytest.mark.parametrize("route", ["--audit-kem", "--audit-contained"])
def test_a_library_unloaded_again_is_not_listed(tmp_path, route):
    """The list was said to hold every shared object that ran. It is read
    from the memory map, where a library that was unloaded no longer is:
    LIMITS.md says so. If an audit ever learns to list one, this fails, and
    LIMITS.md has to say what is listed instead."""
    second = _second(tmp_path)
    for then, listed in (("", True), ("dlclose(h);", False)):
        so = _kem(tmp_path, f"""
#include <dlfcn.h>
#include <stdlib.h>
__attribute__((constructor)) static void use(void)
{{
    void *h = dlopen("{second}", RTLD_NOW);
    if (!h || ((int (*)(void))dlsym(h, "pqv_second"))() != 7) abort();
    {then}
}}
""")
        assert (str(second) in _loaded_objects(tmp_path, route, so)) is listed, then


@pytest.mark.parametrize("route, listed", [("--audit-kem", False), ("--audit-contained", True)])
def test_a_library_the_process_had_already_is_not_listed(tmp_path, monkeypatch, route, listed):
    """README named a libcrypto as its example of what is listed. --audit-kem
    and its like run in a Python process, which often has the system's
    libcrypto loaded: a library that uses it is VERIFIED without it in the
    list. LD_PRELOAD loads the second library into that process as it starts;
    the contained worker has an environment of its own."""
    second = _second(tmp_path)
    so = _kem(tmp_path, _USES_SECOND, second)
    assert str(second) in _loaded_objects(tmp_path, route, so)      # unless it had it
    monkeypatch.setenv("LD_PRELOAD", str(second))
    assert (str(second) in _loaded_objects(tmp_path, route, so)) is listed


def test_limits_says_what_is_not_listed():
    text = (ROOT / "LIMITS.md").read_text(encoding="utf-8")
    about = text.split("\n## What a pass is about\n", 1)[1].split("\n## ", 1)[0]
    item = next((i for i in about.split("\n- ")
                 if i.startswith("**Not every library that ran.**")), None)
    assert item, "LIMITS.md does not say what artifact.loaded_objects leaves out"
    flat = " ".join(item.split())
    assert "- a library that was loaded and unloaded again in between;" in flat
    assert "- a library that the process had loaded already." in flat
