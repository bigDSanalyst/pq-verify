"""tools/harness_audit.py's pinned jar downloads.

A java row's library jar and sources jar are fetched from the URL the row
pins and held to its sha256. Maven Central limits requests by the address it
sees, and a CI runner shares its address with other jobs: the harness job
failed when Maven Central answered 429 to all four of its tries. A host that
refuses the file is now left for a mirror of it, each copy held to the same
sha256, and the server's Retry-After is honoured. These tests stand in for
the network: no request leaves the machine.
"""
import email.message
import hashlib
import io
import sys
import urllib.error
from pathlib import Path

import pytest

TOOLS = Path(__file__).resolve().parent.parent / "tools"

PRIMARY = ("https://repo1.maven.org/maven2/org/bouncycastle/bcprov-jdk18on/1.86/"
           "bcprov-jdk18on-1.86.jar")
MIRROR = ("https://maven-central.storage-download.googleapis.com/maven2/org/"
          "bouncycastle/bcprov-jdk18on/1.86/bcprov-jdk18on-1.86.jar")
JAR = b"the pinned jar's bytes"
SPEC = {"url": PRIMARY, "sha256": hashlib.sha256(JAR).hexdigest()}


@pytest.fixture
def ha(monkeypatch):
    """tools/harness_audit.py, imported as the tool imports it, with time.sleep
    recorded instead of slept."""
    monkeypatch.syspath_prepend(str(TOOLS))
    import harness_audit
    slept = []
    monkeypatch.setattr(harness_audit.time, "sleep", slept.append)
    harness_audit.slept = slept
    return harness_audit


class _Body(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()


def _refusal(url, code, retry_after=None):
    headers = email.message.Message()
    if retry_after is not None:
        headers["Retry-After"] = retry_after
    return urllib.error.HTTPError(url, code, "refused", headers, None)


def _network(monkeypatch, ha, answers):
    """urlopen answers each URL from `answers`: a list per URL, consumed in
    order, of bytes to serve or an exception to raise. Returns the calls."""
    calls = []

    def urlopen(url, timeout=None):
        calls.append(url)
        answer = answers[url].pop(0)
        if isinstance(answer, BaseException):
            raise answer
        return _Body(answer)

    monkeypatch.setattr(ha.urllib.request, "urlopen", urlopen)
    return calls


def test_a_maven_central_url_has_googles_mirror_as_its_second_copy(ha):
    assert ha._copies(PRIMARY) == [PRIMARY, MIRROR]
    other = "https://github.com/symbolicsoft/crucible/archive/x.zip"
    assert ha._copies(other) == [other]


def test_a_host_that_keeps_answering_429_is_left_for_the_mirror(ha, monkeypatch, tmp_path, capsys):
    calls = _network(monkeypatch, ha, {
        PRIMARY: [_refusal(PRIMARY, 429)] * 4,
        MIRROR: [JAR]})
    dest = ha.pinned(SPEC, tmp_path)
    assert dest.read_bytes() == JAR
    assert calls == [PRIMARY] * 4 + [MIRROR]
    assert ha.slept == [5, 10, 20]
    note = capsys.readouterr().out
    assert "429" in note and PRIMARY in note and f"fetched from {MIRROR}" in note


def test_retry_after_is_waited_for_up_to_a_minute(ha, monkeypatch, tmp_path):
    _network(monkeypatch, ha, {
        PRIMARY: [_refusal(PRIMARY, 429, "30"), _refusal(PRIMARY, 503, "600"),
                  _refusal(PRIMARY, 429, "Wed, 21 Oct 2026 07:28:00 GMT"), JAR]})
    assert ha.pinned(SPEC, tmp_path).read_bytes() == JAR
    # seconds as given, capped at 60; a date is not seconds, so the backoff
    assert ha.slept == [30, 60, 20]


def test_a_refusal_that_is_not_a_rate_limit_or_an_outage_is_not_retried(ha, monkeypatch, tmp_path):
    calls = _network(monkeypatch, ha, {
        PRIMARY: [_refusal(PRIMARY, 404)],
        MIRROR: [JAR]})
    assert ha.pinned(SPEC, tmp_path).read_bytes() == JAR
    assert calls == [PRIMARY, MIRROR] and ha.slept == []


def test_a_mirrors_copy_is_held_to_the_same_sha256(ha, monkeypatch, tmp_path):
    _network(monkeypatch, ha, {
        PRIMARY: [_refusal(PRIMARY, 429)] * 4,
        MIRROR: [b"another file"]})
    with pytest.raises(RuntimeError, match="sha256"):
        ha.pinned(SPEC, tmp_path)


def test_with_no_host_serving_the_file_every_refusal_is_named(ha, monkeypatch, tmp_path):
    _network(monkeypatch, ha, {
        PRIMARY: [_refusal(PRIMARY, 429)] * 4,
        MIRROR: [urllib.error.URLError("no route to host")] * 4})
    with pytest.raises(RuntimeError) as e:
        ha.pinned(SPEC, tmp_path)
    assert PRIMARY in str(e.value) and "429" in str(e.value)
    assert MIRROR in str(e.value) and "no route to host" in str(e.value)


def test_a_file_already_fetched_is_not_fetched_again(ha, monkeypatch, tmp_path):
    calls = _network(monkeypatch, ha, {PRIMARY: [JAR]})
    first = ha.pinned(SPEC, tmp_path)
    assert ha.pinned(SPEC, tmp_path) == first and calls == [PRIMARY]


def test_the_mirror_holds_the_pinned_jars_path_for_path():
    """Every jar a java row pins is under Maven Central's base, so it has a
    mirror; the mirror's copies were checked against the pinned sha256 when
    the mirror was added (both jars of the Bouncy Castle row, 2026-12-10)."""
    import json
    rows = json.loads((TOOLS / "harness_audits.json").read_text())["harnesses"]
    jars = [row[k]["url"] for row in rows for k in ("jar", "sources") if k in row]
    assert jars, "no java row pins a jar"
    sys.path.insert(0, str(TOOLS))
    try:
        import harness_audit
        assert all(len(harness_audit._copies(u)) == 2 for u in jars), jars
    finally:
        sys.path.remove(str(TOOLS))
