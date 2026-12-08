"""SARIF fingerprints: one finding, one identity (pqVerifyFinding/v2).

Under pqVerifyFinding/v1 a finding's fingerprint was its result's name up to
the first colon and its rule, "lib.so:PQV014", with the line added for a
source finding. Distinct findings shared one: every failing stage of a KEM
audit, every mismatched case of a response, both leaks of a constant-time
run. Two libraries with one file name shared every fingerprint and location,
the same library named two ways shared none, and a source finding's
fingerprint moved with its line. A response or hybrid finding was located at
its parameter set or group, not at its file.

These tests pin the replacement. A finding's fingerprint is a hash of what
was audited (the file's path and the subject in it), its rule and its key:
what the finding is about, never what it measured. A finding is located at
the file that was audited or, for the source audit, at its own file and line.
"""

import ast
import contextlib
import io
import json
import os
import pathlib
import shutil
import subprocess

import pytest

from pq_verify import report
from pq_verify import source_audit as sa

_ROOT = pathlib.Path(__file__).resolve().parent.parent
FP = report.FINGERPRINT_KEY


@pytest.fixture(autouse=True)
def _degraded_restored():
    """A run that degrades notes it in core.DEGRADED, which is module-global:
    each test here leaves it as it found it."""
    from tests.test_pqverify import _isolated_degraded
    with _isolated_degraded():
        yield


def _result(target="build/lib.so", subject="ML-KEM-768", findings=(),
            label="parameter set", **extra):
    """A result as cli.py hands it to to_sarif; `findings` holds (rule, key, text)."""
    return dict({"target": target, "subject": subject, "subject_label": label,
                 "findings": [f[2] for f in findings],
                 "finding_rules": [f[0] for f in findings],
                 "finding_keys": [f[1] for f in findings]}, **extra)


def _run(*results, **kw):
    doc = report.to_sarif(list(results), tool_version="t", **kw)
    return json.loads(json.dumps(doc))["runs"][0]


def _fps(run):
    return [r["partialFingerprints"][FP] for r in run["results"]]


def _where(res):
    loc = res["locations"][0]["physicalLocation"]
    return loc["artifactLocation"]["uri"], (loc.get("region") or {}).get("startLine")


def _uri(path):
    return pathlib.Path(os.path.abspath(path)).as_uri()


def _of(doc, **extra):
    """The SARIF run for a report's findings, rendered as cli.py renders them."""
    return _run(_result(findings=list(zip(doc["finding_rules"], doc["finding_keys"],
                                          doc["findings"])), **extra))


# -- the identity --------------------------------------------------------------

def test_each_finding_carries_its_identity_where_code_scanning_reads_it():
    """GitHub code scanning reads one partial fingerprint, primaryLocationLineHash,
    and its upload action computes one only for a result with a line in a
    file of the checkout: a library audit's finding, located at the .so,
    got none, and code scanning never read pqVerifyFinding/v1 or /v2. The
    identity is written under both keys now, with one value."""
    notes = [{"rule": "PQV012", "fn": "poly_compress", "text": "a"}]
    run = _run(_result(findings=[("PQV001", "stage:keyGen", "stage keyGen: 15/25")],
                       notes_sarif=notes))
    assert [r["ruleId"] for r in run["results"]] == ["PQV001", "PQV012"]
    for res in run["results"]:
        fps = res["partialFingerprints"]
        assert set(fps) == {FP, "primaryLocationLineHash"} and FP == "pqVerifyFinding/v2"
        assert fps["primaryLocationLineHash"] == fps[FP]
        assert len(fps[FP]) == 32 and int(fps[FP], 16) >= 0
    assert report.GITHUB_FINGERPRINT_KEY == "primaryLocationLineHash"


def test_distinct_findings_have_distinct_fingerprints():
    """Two failing stages of one audit: one rule, two findings, two
    identities. Under v1 both were "build/lib.so:PQV001"."""
    run = _run(_result(findings=[("PQV001", "stage:keyGen", "stage keyGen: 15/25"),
                                 ("PQV001", "stage:encaps", "stage encaps: 15/25")]))
    a, b = _fps(run)
    assert a != b


def test_a_finding_keeps_its_fingerprint_when_another_is_fixed():
    """Fixing one finding leaves the others' fingerprints as they were: a
    finding is its key, not its place among the findings of its rule."""
    both = _run(_result(findings=[("PQV001", "stage:keyGen", "a"),
                                  ("PQV001", "stage:encaps", "b")]))
    one = _run(_result(findings=[("PQV001", "stage:encaps", "b")]))
    assert _fps(one) == _fps(both)[1:]


def test_a_finding_keeps_its_fingerprint_when_its_numbers_and_words_change():
    one = _run(_result(findings=[("PQV001", "stage:keyGen",
                                  "stage keyGen: 15/25 outputs match NIST")]))
    two = _run(_result(findings=[("PQV001", "stage:keyGen",
                                  "stage keyGen: 3/25 outputs match NIST; first: tcId 4")]))
    assert _fps(one) == _fps(two)


def test_each_part_of_the_identity_counts():
    base = dict(target="build/lib.so", subject="ML-KEM-768",
                findings=[("PQV001", "stage:keyGen", "x")])
    seen = {_fps(_run(_result(**base)))[0]}
    for change in ({"target": "build/other.so"}, {"subject": "ML-KEM-512"},
                   {"findings": [("PQV004", "stage:keyGen", "x")]},
                   {"findings": [("PQV001", "stage:decaps", "x")]}):
        fp = _fps(_run(_result(**dict(base, **change))))[0]
        assert fp not in seen, change
        seen.add(fp)


def test_the_parts_cannot_run_into_each_other():
    """The parts are hashed as a JSON array, so no string split two ways
    across two parts reads as the other split."""
    f = report._fingerprint
    assert f("a", "b:c", "PQV001", "k") != f("a:b", "c", "PQV001", "k")
    assert f("a", "b\x1fc", "PQV001", "k") != f("a\x1fb", "c", "PQV001", "k")
    assert f("a", None, "PQV001", "k") == f("a", "", "PQV001", "k")
    assert f("a", "s", "PQV001", "k") != f("a", "s", "PQV001", "k", 2)


def test_two_findings_with_one_identity_are_told_apart_by_their_order():
    """Two findings in one run with one target, subject, rule and key are
    two alerts: each after the first takes its place among them into its
    fingerprint, the same place in the same order from run to run."""
    twice = [("PQV007", "check:x", "first"), ("PQV007", "check:x", "second")]
    run = _run(_result(findings=twice))
    assert len(set(_fps(run))) == 2
    assert _fps(_run(_result(findings=twice))) == _fps(run)
    # the first keeps the fingerprint it has alone
    assert _fps(run)[0] == _fps(_run(_result(findings=twice[:1])))[0]
    # and two results of one run are counted together, a subject of None as ""
    one = _result(findings=[("PQV001", "stage:keyGen", "x")])
    assert len(set(_fps(_run(one, dict(one))))) == 2
    assert len(set(_fps(_run(dict(one, subject=None), dict(one, subject=""))))) == 2


def test_review_notes_are_keyed_by_their_function():
    notes = [{"rule": "PQV012", "fn": "poly_compress", "text": "a"},
             {"rule": "PQV012", "fn": "rej_uniform", "text": "b"}]
    run = _run(_result(findings=[("PQV001", "stage:decaps", "x")], notes_sarif=notes))
    assert [r["ruleId"] for r in run["results"]] == ["PQV001", "PQV012", "PQV012"]
    assert len(set(_fps(run))) == 3
    again = _run(_result(findings=[("PQV001", "stage:decaps", "y")],
                         notes_sarif=[dict(n, text="z") for n in notes]))
    assert _fps(again) == _fps(run)
    # a note keeps its fingerprint when the one before it goes
    alone = _run(_result(findings=[("PQV001", "stage:decaps", "x")], notes_sarif=notes[1:]))
    assert _fps(alone) == [_fps(run)[0], _fps(run)[2]]


# -- the target, and where a finding is ----------------------------------------

def test_one_file_named_three_ways_is_one_target(tmp_path, monkeypatch):
    lib = tmp_path / "build" / "lib.so"
    lib.parent.mkdir()
    lib.write_bytes(b"\x7fELF")
    monkeypatch.chdir(tmp_path)
    runs = [_run(_result(target=t, findings=[("PQV001", "stage:keyGen", "x")]))
            for t in ("build/lib.so", "./build/lib.so", str(lib))]
    assert {_where(r["results"][0]) for r in runs} == {("build/lib.so", None)}
    assert len({tuple(_fps(r)) for r in runs}) == 1


def test_two_libraries_with_one_name_are_two_targets(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    finding = [("PQV001", "stage:keyGen", "x")]
    a, b = (_run(_result(target=f"{d}/libpqc.so", findings=finding)) for d in "ab")
    assert _where(a["results"][0]) == ("a/libpqc.so", None)
    assert _where(b["results"][0]) == ("b/libpqc.so", None)
    assert not set(_fps(a)) & set(_fps(b))


def test_a_target_outside_the_working_directory_is_named_by_its_absolute_path(
        tmp_path, monkeypatch):
    (tmp_path / "work").mkdir()
    monkeypatch.chdir(tmp_path / "work")
    lib = tmp_path / "elsewhere" / "lib.so"
    for named in (str(lib), os.path.join("..", "elsewhere", "lib.so")):
        run = _run(_result(target=named, findings=[("PQV001", "stage:keyGen", "x")]))
        art = run["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]
        assert art == {"uri": _uri(lib)}


def test_a_moved_source_finding_keeps_its_fingerprint(tmp_path, monkeypatch):
    """The line is where the finding is shown, not part of what it is.
    Under v1 the same defect at ntt.c:89 and ntt.c:90 had two fingerprints."""
    monkeypatch.chdir(tmp_path)

    def at(line):
        return _run(_result(target="ref", subject=None, label=None,
                            findings=[("PQV010", "cbmc:ntt:ub:undefined:ntt.c:index",
                                       f"source: ntt.c:{line}: undefined behaviour")],
                            finding_locations=[{"path": "ref/ntt.c", "line": line}]))
    a, b = at(89), at(90)
    assert _where(a["results"][0]) == ("ref/ntt.c", 89)
    assert _where(b["results"][0]) == ("ref/ntt.c", 90)
    assert _fps(a) == _fps(b)


def test_source_root_is_declared_where_it_is_used(tmp_path):
    root = tmp_path / "repo"
    inside, outside = root / "build" / "lib.so", tmp_path / "other" / "lib.so"
    run = _run(_result(target=str(inside), findings=[("PQV001", "stage:keyGen", "x")]),
               _result(target=str(outside), findings=[("PQV001", "stage:keyGen", "x")]),
               source_root=str(root))
    a, b = (r["locations"][0]["physicalLocation"]["artifactLocation"]
            for r in run["results"])
    assert a == {"uri": "build/lib.so", "uriBaseId": "%SRCROOT%"}
    assert b == {"uri": _uri(outside)}
    assert run["originalUriBaseIds"] == {"%SRCROOT%": {"uri": _uri(root) + "/"}}
    # without one, no base is named and none is declared
    plain = _run(_result(target=str(inside), findings=[("PQV001", "stage:keyGen", "x")]))
    assert "originalUriBaseIds" not in plain
    assert "uriBaseId" not in plain["results"][0]["locations"][0]["physicalLocation"][
        "artifactLocation"]


def test_a_result_without_a_target_is_located_by_its_name():
    """The form every caller used before, "target:subject" in `name`, is
    still read, so a caller outside this repository keeps working."""
    run = _run({"name": "lib.so:ntt", "findings": ["NTT: layer 3 mismatch"],
                "finding_rules": ["PQV001"], "finding_keys": ["ntt"]})
    [res] = run["results"]
    assert _where(res) == ("lib.so", None)
    assert res["message"]["text"] == "NTT: layer 3 mismatch  (symbol: ntt)"


def test_the_message_names_the_subject_by_what_it_is():
    """Under v1 every subject was a "symbol": "(symbol: ML-KEM-768)"."""
    for label, subject, tail in (("parameter set", "ML-KEM-768", "  (parameter set: ML-KEM-768)"),
                                 ("symbol", "ntt", "  (symbol: ntt)"),
                                 ("group", "X25519MLKEM768", "  (group: X25519MLKEM768)"),
                                 ("group", None, "")):
        run = _run(_result(subject=subject, label=label, findings=[("PQV001", "k", "words")]))
        assert run["results"][0]["message"]["text"] == "words" + tail


def test_to_sarif_refuses_locations_that_do_not_match_the_findings():
    with pytest.raises(ValueError):
        _run(_result(findings=[("PQV010", "k", "x")], finding_locations=[]))
    run = _run(_result(findings=[("PQV010", "k", "x")], finding_locations=[None]))
    assert _where(run["results"][0]) == ("build/lib.so", None)


# -- what each report keys its findings by ------------------------------------

def _kem(detail, **extra):
    return report.to_json_kem(
        dict({"verified": False, "status": "FINDINGS PRESENT",
              "passed": sum(v[0] for v in detail.values()),
              "total": sum(v[1] for v in detail.values()), "detail": detail}, **extra),
        param_set="ML-KEM-768", library="build/libmlkem.so")


def test_kem_report_keys_each_failing_stage():
    doc = _kem({"keyGen": (15, 25), "encaps": (15, 25), "decaps": (10, 10)})
    assert doc["finding_rules"] == ["PQV001", "PQV001"]
    assert doc["finding_keys"] == ["stage:keyGen", "stage:encaps"]
    assert len(set(_fps(_of(doc)))) == 2


def _division(fn, offset):
    from pq_verify.ct_audit import DIVISION_KIND
    return {"kind": DIVISION_KIND, "function": fn, "count": 3, "checked": 10,
            "site": f"{fn}+{offset:#x}", "operand": "dividend"}


def test_kem_report_keys_a_division_by_its_function_not_its_offset():
    """A secret-operand division's site is fn+offset, which moves whenever
    the function is rebuilt. Its finding is keyed by the function."""
    def doc(*leaks):
        ct = {"stages": {"decaps": (0, 1)}, "leaks": {"decaps": list(leaks)},
              "failed": {}, "tool": "valgrind-3.22.0", "division_check": {"checked": True}}
        return _kem({"keyGen": (25, 25), "encaps": (25, 25), "decaps": (10, 10),
                     "ct:decaps": (0, 1)}, constant_time=ct)
    before, after = doc(_division("poly_compress", 0x1a)), doc(_division("poly_compress", 0x2c))
    assert before["finding_rules"] == ["PQV013"]
    assert before["finding_keys"] == after["finding_keys"] == ["ct:decaps:division:poly_compress"]
    assert before["findings"] != after["findings"]          # the site is still in the words
    assert _fps(_of(before)) == _fps(_of(after))
    two = doc(_division("poly_compress", 0x1a), _division("poly_tomsg", 0x40))
    assert two["finding_keys"] == ["ct:decaps:division:poly_compress",
                                   "ct:decaps:division:poly_tomsg"]


def test_dsa_report_keys_each_signature_verification_stage():
    """sigVerPure, sigVerPreHash and sigVerInternal failing: three PQV008
    findings. Under v1 all three were "<library>:PQV008"."""
    stages = {"sigVerPure": (14, 15), "sigVerPreHash": (14, 15), "sigVerInternal": (14, 15)}
    doc = report.to_json_dsa({"verified": False, "status": "FINDINGS PRESENT",
                              "passed": 42, "total": 45, "detail": stages},
                             param_set="ML-DSA-65", library="build/libmldsa.so")
    assert doc["finding_rules"] == ["PQV008"] * 3
    assert doc["finding_keys"] == [f"stage:{s}" for s in stages]
    assert len(set(_fps(_of(doc, subject="ML-DSA-65")))) == 3


def test_dsa_randomness_is_keyed_by_the_operation_not_the_byte_count():
    def doc(text, **extra):
        return report.to_json_dsa(dict({"verified": False, "status": "FINDINGS PRESENT",
                                        "passed": 0, "total": 0, "detail": {},
                                        "rng": [text]}, **extra), param_set="ML-DSA-65")
    recorded = doc("keypair: drew 33 random byte(s), FIPS 204 calls for 32",
                   rng_keys=["keypair"])
    read = doc("keypair: drew 40 random byte(s), FIPS 204 calls for 32")
    assert recorded["finding_keys"] == read["finding_keys"] == ["randomness:keypair"]


def test_source_judge_keys_each_check_and_locates_it_at_its_file(tmp_path):
    """barrett_reduce and montgomery_reduce wrong: two findings, both in
    reduce.c, which SCHEMES names without a line. Under v1 both were
    "reduce.c:PQV010"."""
    from tests.test_pqverify import _SA_EX_OK
    src = str(_library(tmp_path / "lib"))
    wrong = dict(_SA_EX_OK, checks=dict(
        _SA_EX_OK["checks"], barrett_reduce={"cases": 9, "wrong": 2, "first": "a = 7"},
        montgomery_reduce={"cases": 9, "wrong": 1, "first": "a = 3"}))
    findings, keys, locations = _judge(src, [], wrong)
    assert keys == ["exhaustive:barrett_reduce", "exhaustive:montgomery_reduce"]
    assert locations == [{"path": os.path.join(src, "reduce.c"), "line": None}] * 2
    run = _run(_result(target=src, subject=None, label=None,
                       findings=list(zip(["PQV010"] * 2, keys, findings)),
                       finding_locations=locations))
    assert len(set(_fps(run))) == 2
    assert {_where(r) for r in run["results"]} == {(_uri(os.path.join(src, "reduce.c")), None)}


# -- the source audit: each finding at its own file and line -----------------

def _library(root):
    root.mkdir(parents=True)
    for name in ("ntt.c", "reduce.c", "poly.c"):
        (root / name).write_text("/* a stand-in: judge only looks the file up */\n")
    return root


def _cbmc(fn, file, line, text="array index out of bounds"):
    from tests.test_pqverify import _sa_check
    return _sa_check(fn, "ub", "FAILED", [{"file": file, "line": line, "text": text}])


def _judge(src, checks, ex=None):
    from tests.test_pqverify import _SA_EX_OK
    keys, locations = [], []
    findings, _, _ = sa.judge(src, checks, ex or _SA_EX_OK, keys=keys, locations=locations)
    assert len(keys) == len(locations) == len(findings)
    return findings, keys, locations


def test_a_cbmc_failure_is_located_at_the_file_cbmc_names(tmp_path, monkeypatch):
    """CBMC names a file as it was given it, the source directory joined to
    its name, so for a relative directory the name is already a path from
    the working directory and must not be joined to it a second time."""
    _library(tmp_path / "vendor" / "lib")
    monkeypatch.chdir(tmp_path)
    src = os.path.join("vendor", "lib")
    seen = set()
    for named in (os.path.join(src, "ntt.c"), str(tmp_path / src / "ntt.c"), "ntt.c"):
        findings, keys, locations = _judge(src, [_cbmc("ntt", named, 89)])
        assert findings == ["source: ntt.c:89: undefined behaviour or a broken bound in "
                            "ntt: array index out of bounds"]
        [where] = locations
        assert os.path.abspath(where["path"]) == str(tmp_path / src / "ntt.c"), named
        assert where["line"] == 89
        run = _run(_result(target=src, subject=None, label=None,
                           findings=list(zip(["PQV010"], keys, findings)),
                           finding_locations=locations))
        assert _where(run["results"][0]) == ("vendor/lib/ntt.c", 89)
        seen.add((tuple(keys), tuple(_fps(run))))
    assert len(seen) == 1                       # one finding, however CBMC spelled it


def test_a_failure_outside_the_library_is_located_at_the_library(tmp_path):
    """A failure CBMC places in pq-verify's own harness, or in a file that
    is not there, is shown at the directory audited, with no line: a line
    of another file is not a line of it."""
    src = str(_library(tmp_path / "lib"))
    harness = str(next(pathlib.Path(sa.HARNESS).rglob("*.c")))
    for named in (harness, "gone.c"):
        _, keys, locations = _judge(src, [_cbmc("ntt", named, 42)])
        assert locations == [{"path": src, "line": None}], named
        assert keys == [f"cbmc:ntt:ub:undefined behaviour or a false property:"
                        f"{os.path.basename(named)}:array index out of bounds"]


def test_a_ubsan_report_is_located_at_the_file_and_line_it_names(tmp_path):
    from tests.test_pqverify import _SA_EX_OK
    src = str(_library(tmp_path / "lib"))
    ex = dict(_SA_EX_OK, ubsan_report="/build/x/ntt.c:89:5: runtime error: signed "
                                      "integer overflow")
    findings, keys, locations = _judge(src, [], ex)
    assert findings[0].startswith("source: ntt.c:89: UBSan reported")
    assert keys == ["ubsan"]
    assert locations == [{"path": os.path.join(src, "ntt.c"), "line": 89}]
    _, _, nowhere = _judge(src, [], dict(_SA_EX_OK, ubsan_report="no file named"))
    assert nowhere == [{"path": src, "line": None}]


def test_a_source_finding_keeps_its_key_when_its_line_moves(tmp_path):
    src = str(_library(tmp_path / "lib"))
    (_, k89, _), (_, k90, _) = (_judge(src, [_cbmc("ntt", "ntt.c", line)])
                                for line in (89, 90))
    assert k89 == k90


def test_two_source_trees_with_one_file_name_are_two_targets(tmp_path, monkeypatch):
    """clean/ntt.c:89 and avx2/ntt.c:89, the same words in each. Under v1
    both were located at "ntt.c", fingerprint "ntt.c:PQV010:89"."""
    monkeypatch.chdir(tmp_path)
    runs = []
    for tree in ("clean", "avx2"):
        _library(tmp_path / tree)
        findings, keys, locations = _judge(tree, [_cbmc("ntt", os.path.join(tree, "ntt.c"), 89)])
        runs.append(_run(_result(target=tree, subject=None, label=None,
                                 findings=list(zip(["PQV010"], keys, findings)),
                                 finding_locations=locations)))
    assert [_where(r["results"][0]) for r in runs] == [("clean/ntt.c", 89), ("avx2/ntt.c", 89)]
    assert _fps(runs[0]) != _fps(runs[1])


# -- through the CLI -----------------------------------------------------------

def _ntt_library(where, corrupt, cc):
    from tests.test_pqverify import _TEMPLATE_NTT_C
    where.mkdir(parents=True)
    src = where / "ntt.c"
    src.write_text(_TEMPLATE_NTT_C.replace("@CORRUPT@", corrupt))
    lib = where / "libpqc.so"
    subprocess.run([cc, "-O2", "-fPIC", "-shared", "-o", str(lib), str(src)],
                   check=True, capture_output=True)
    return lib


def test_audit_so_tells_two_libraries_with_one_name_apart(tmp_path):
    """Two different libraries, a/libpqc.so and b/libpqc.so, each with its
    own bug. Under v1 both were located at "ntt_libpqc.so", a file that is
    nowhere, and every fingerprint of one was a fingerprint of the other."""
    from tests.test_pqverify import _cli
    cc = shutil.which("cc") or shutil.which("gcc")
    if not cc:
        pytest.skip("no C compiler")
    a = _ntt_library(tmp_path / "a", "f[0] = (int16_t)((f[0] + 1) % 3329);", cc)
    b = _ntt_library(tmp_path / "b", "f[255] = 0;", cc)
    runs = {}
    for name, lib in (("a", str(a)), ("b", str(b)), ("a, relative", os.path.relpath(a)),
                      ("a, dotted", str(tmp_path / "a" / "." / "libpqc.so"))):
        out = tmp_path / "out.sarif"
        code, text = _cli("--audit-so", lib, "ntt", "--sarif", str(out))
        assert code == 1, (name, text[-800:])
        runs[name] = json.loads(out.read_text())["runs"][0]
        assert runs[name]["results"], name
    assert {_where(r) for r in runs["a"]["results"]} == {(_uri(a), None)}
    assert {_where(r) for r in runs["b"]["results"]} == {(_uri(b), None)}
    assert not set(_fps(runs["a"])) & set(_fps(runs["b"]))
    assert len(set(_fps(runs["a"]))) == len(runs["a"]["results"])
    for name in ("a, relative", "a, dotted"):
        assert _fps(runs[name]) == _fps(runs["a"]), name
        assert [_where(r) for r in runs[name]["results"]] == \
            [_where(r) for r in runs["a"]["results"]], name
    assert all(r["message"]["text"].endswith("  (symbol: ntt)") for r in runs["a"]["results"])
    # located at the .so with no line, so the upload action computes no
    # primaryLocationLineHash for them: the one each carries is pq-verify's
    for run in runs.values():
        for r in run["results"]:
            assert "region" not in r["locations"][0]["physicalLocation"], r
            fps = r["partialFingerprints"]
            assert fps["primaryLocationLineHash"] == fps[FP], fps


def _seed_response():
    pytest.importorskip("kyber_py")
    from tests.test_pqverify import _fuzz_module
    return _fuzz_module().seed_response()


def test_response_findings_are_keyed_by_case_and_located_at_the_file(tmp_path, monkeypatch):
    """Two wrong answers and one question left unanswered. Under v1 the two
    mismatches were both "ML-KEM-512:PQV006", located at "ML-KEM-512",
    whichever vendor's file they came from."""
    from tests.test_pqverify import _cli
    resp = _seed_response()
    enc = next(g for s in resp["suites"] for g in s["testGroups"] if "c" in g["tests"][0])
    for t in enc["tests"][:2]:
        t["k"] = ("ff" if t["k"][:2] != "ff" else "00") + t["k"][2:]
    dec = next(g for s in resp["suites"] for g in s["testGroups"]
               if sorted(g["tests"][0]) == ["k", "tcId"])
    dec["tests"].pop(0)
    (tmp_path / "r.json").write_text(json.dumps(resp))
    monkeypatch.chdir(tmp_path)
    code, out = _cli("--verify-response", "r.json", "--json", "rep.json",
                     "--sarif", "r.sarif", "--fail-on-finding")
    assert code == 1, out[-800:]
    doc = json.loads((tmp_path / "rep.json").read_text())
    tc = [t["tcId"] for t in enc["tests"][:2]]
    label = "ML-KEM-encapDecap-FIPS203/encapsulation"
    assert doc["finding_keys"] == [f"case:{label}:{tc[0]}:field:k",
                                   f"case:{label}:{tc[1]}:field:k", "coverage:unanswered"]
    run = json.loads((tmp_path / "r.sarif").read_text())["runs"][0]
    assert [r["ruleId"] for r in run["results"]] == ["PQV006", "PQV006", "PQV000"]
    assert len(set(_fps(run))) == 3
    assert {_where(r) for r in run["results"]} == {("r.json", None)}
    assert all(r["message"]["text"].endswith("  (parameter set: ML-KEM-512)")
               for r in run["results"])


def test_hybrid_findings_are_keyed_by_check_and_located_at_the_file(tmp_path, monkeypatch):
    """Three faults in one transcript, five checks failing. Under v1 every one
    was "X25519MLKEM768:PQV007", located at "X25519MLKEM768". Each is keyed
    by its check: fixing two faults leaves the findings that remain with the
    fingerprints they had."""
    from tests.test_pqverify import _cli, _kem_vectors, _transcript
    genuine = _transcript("X25519MLKEM768", _kem_vectors())
    monkeypatch.chdir(tmp_path)

    def audit(*faults):
        t = dict(genuine)
        if "short ML-KEM secret" in faults:
            t["mlkemSharedSecret"] = t["mlkemSharedSecret"][:-2]
        if "short private scalar" in faults:
            t["clientEcdhPrivate"] = t["clientEcdhPrivate"][:-2]
        if "zero secret" in faults:
            t["sharedSecret"] = "00" * (len(t["sharedSecret"]) // 2)
        (tmp_path / "t.json").write_text(json.dumps(t))
        code, out = _cli("--verify-hybrid", "t.json", "--json", "t.out.json",
                         "--sarif", "t.sarif", "--fail-on-finding")
        assert code == 1, out[-800:]
        return (json.loads((tmp_path / "t.out.json").read_text()),
                json.loads((tmp_path / "t.sarif").read_text())["runs"][0])

    doc, run = audit("short ML-KEM secret", "short private scalar", "zero secret")
    assert len(run["results"]) >= 3
    assert {r["ruleId"] for r in run["results"]} == {"PQV007"}
    assert doc["finding_keys"] == [f"check:{c['name']}" for c in doc["checks"]
                                   if c["result"] == "fail"]
    assert len(set(doc["finding_keys"])) == len(set(_fps(run))) == len(run["results"])
    assert {_where(r) for r in run["results"]} == {("t.json", None)}
    assert all(r["message"]["text"].endswith("  (group: X25519MLKEM768)")
               for r in run["results"])
    fewer, after = audit("short ML-KEM secret")
    assert 0 < len(fewer["finding_keys"]) < len(doc["finding_keys"])
    had = dict(zip(doc["finding_keys"], _fps(run)))
    assert [had[k] for k in fewer["finding_keys"]] == _fps(after)


def test_a_hybrid_self_test_failure_is_keyed_by_its_vector_not_its_output(
        tmp_path, monkeypatch):
    """pq-verify's own X25519 or ECDH failing its published vectors: the
    finding names the wrong value it gave, the key only the vector."""
    from pq_verify import hybrid
    from tests.test_pqverify import _kem_vectors, _transcript
    (tmp_path / "t.json").write_text(json.dumps(_transcript("X25519MLKEM768", _kem_vectors())))
    keys = []
    for got in ("1a2b3c4d5e6f7081", "ffffffffffffffff"):
        bad = [f"RFC 7748 §5.2 scalarmult: got {got}…", f"CAVS ECC CDH P-256: got {got}…"]
        monkeypatch.setattr(hybrid, "selftest", lambda bad=bad: (0, 2, bad))
        with contextlib.redirect_stdout(io.StringIO()):
            r = hybrid.verify_hybrid(str(tmp_path / "t.json"), verbose=False)
        assert all(any(b in f for f in r["findings"]) for b in bad), r["findings"]
        keys.append([k for k in r["finding_keys"] if k.startswith("selftest:")])
    assert keys[0] == keys[1] == ["selftest:RFC 7748 §5.2 scalarmult",
                                  "selftest:CAVS ECC CDH P-256"]


@pytest.mark.parametrize("flag", ["--verify-response", "--verify-hybrid"])
def test_a_file_that_cannot_be_read_is_located_at_the_file(tmp_path, monkeypatch, flag):
    """Under v1 it was located at "None": the parameter set, or the group,
    the file never got to name."""
    from tests.test_pqverify import _cli
    (tmp_path / "in.json").write_text("not json")
    monkeypatch.chdir(tmp_path)
    code, out = _cli(flag, "in.json", "--sarif", "out.sarif", "--fail-on-finding")
    assert code == 1, out[-800:]
    run = json.loads((tmp_path / "out.sarif").read_text())["runs"][0]
    assert run["results"]
    assert {_where(r) for r in run["results"]} == {("in.json", None)}
    assert not any("None)" in r["message"]["text"] for r in run["results"])


def test_a_source_audit_that_cannot_run_is_located_at_the_directory(tmp_path, monkeypatch):
    """Under v1 it was located at "source"."""
    from tests.test_pqverify import _cli
    monkeypatch.chdir(tmp_path)
    code, out = _cli("--audit-source", "absent", "--sarif", "s.sarif")
    assert code == 1, out[-800:]
    run = json.loads((tmp_path / "s.sarif").read_text())["runs"][0]
    assert [(r["ruleId"], _where(r)) for r in run["results"]] == [("PQV000", ("absent", None))]


# -- every producer files a key ------------------------------------------------

def _package():
    for path in sorted((_ROOT / "pq_verify").rglob("*.py")):
        yield path, ast.parse(path.read_text(encoding="utf-8"), filename=str(path))


def test_every_add_finding_call_files_a_key():
    """add_finding refuses a missing key only when its line runs; a call on a
    path no test takes would raise in a user's audit instead. Every call of
    report.add_finding passes six arguments, the fifth a key. (core.py's
    engine results have an add_finding method of their own, called through
    an attribute: not this one.)"""
    calls, problems = 0, []
    for path, tree in _package():
        for node in ast.walk(tree):
            if not (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                    and node.func.id == "add_finding"):
                continue
            calls += 1
            if len(node.args) != 6 or node.keywords:
                problems.append(f"{path.name}:{node.lineno}")
            elif isinstance(node.args[4], ast.Constant) and not (
                    isinstance(node.args[4].value, str) and node.args[4].value):
                problems.append(f"{path.name}:{node.lineno}: key {node.args[4].value!r}")
    assert calls > 50, f"only {calls} calls found: the scan is broken"
    assert not problems, problems


def test_every_report_that_carries_rules_carries_keys():
    """A result or report written as a literal with finding_rules has
    finding_keys beside them, and a function that sets a report's
    finding_rules sets its finding_keys."""
    problems = []
    for path, tree in _package():
        for node in ast.walk(tree):
            if isinstance(node, ast.Dict):
                keys = {k.value for k in node.keys if isinstance(k, ast.Constant)}
                if "finding_rules" in keys and "finding_keys" not in keys:
                    problems.append(f"{path.name}:{node.lineno}: a dict")
            elif isinstance(node, ast.Call):
                words = {k.arg for k in node.keywords}
                if "finding_rules" in words and "finding_keys" not in words:
                    problems.append(f"{path.name}:{node.lineno}: a call")
            elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                stored = set()
                for n in ast.walk(node):
                    targets = (n.targets if isinstance(n, ast.Assign) else
                               [n.target] if isinstance(n, (ast.AugAssign, ast.AnnAssign))
                               else [])
                    for t in targets:
                        stored |= {e.slice.value for e in ast.walk(t)
                                   if isinstance(e, ast.Subscript)
                                   and isinstance(e.slice, ast.Constant)}
                if "finding_rules" in stored and "finding_keys" not in stored:
                    problems.append(f"{path.name}:{node.lineno}: {node.name}")
    assert not problems, problems


def test_every_result_the_cli_hands_to_sarif_names_its_target():
    """Each result cli.py writes for to_sarif names the file it audited and
    carries its findings' keys. The scan's results get theirs after the
    scan (test_audit_so_tells_two_libraries_with_one_name_apart)."""
    tree = ast.parse((_ROOT / "pq_verify" / "cli.py").read_text(encoding="utf-8"))
    literal = []
    for node in ast.walk(tree):
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id == "to_sarif" and isinstance(node.args[0], ast.List)):
            for item in node.args[0].elts:
                assert isinstance(item, ast.Dict), node.lineno
                keys = {k.value for k in item.keys if isinstance(k, ast.Constant)}
                assert {"target", "finding_keys"} <= keys, (node.lineno, sorted(keys))
                literal.append(node.lineno)
    assert len(literal) >= 12, literal
