"""
pq-verify test suite.

Covers the import surface, the pure-Python public APIs (parameter
estimator, leakage analysis), and calibration anchors that must not drift.
Tests requiring compiled C engines or kyber-py are marked and skip cleanly
when those are unavailable.
"""
import io
import math
import contextlib
import pathlib

import pytest

import pq_verify
from pq_verify import (
    pqverify_params,
    pqverify_leakage,
    pqverify_kat,
)
from tests.audit_results import as_audited


# ----------------------------------------------------------------------
# Import surface
# ----------------------------------------------------------------------

def test_version():
    """One version, everywhere a report or a wheel states it."""
    import re
    from pq_verify.core import VERSION
    assert pq_verify.__version__ == VERSION == "2.24.0"
    toml = (pathlib.Path(__file__).resolve().parent.parent / "pyproject.toml")
    if toml.exists():
        assert re.search(r'^version = "([^"]+)"', toml.read_text(), re.M).group(1) == VERSION


def test_public_api_present():
    for name in ("main", "pqverify_kat", "pqverify_kem", "pqverify_acvp",
                 "pqverify_mldsa_acvp", "pqverify_params", "pqverify_leakage",
                 "pqverify_load_so", "pqverify_scan"):
        assert hasattr(pq_verify, name), f"missing public API: {name}"


def test_mldsa_acvp_live():
    """ML-DSA ACVP must return 615/615 against live NIST vectors (needs dilithium-py + network)."""
    pytest.importorskip("dilithium_py")
    import io, contextlib
    with contextlib.redirect_stdout(io.StringIO()):
        r = pq_verify.pqverify_mldsa_acvp(verbose=False)
    if r is None:
        pytest.skip("dilithium-py not available")
    assert r["verified"] is True
    assert r["passed"] == 615 and r["total"] == 615


# ----------------------------------------------------------------------
# Parameter estimator — standard sets must report AUTHORITATIVE values
# ----------------------------------------------------------------------

@pytest.mark.parametrize("param_set,beta,classical", [
    ("ML-KEM-512", 406, 118.6),
    ("ML-KEM-768", 630, 183.9),
    ("ML-KEM-1024", 864, 252.3),
])
def test_standard_params_authoritative(param_set, beta, classical):
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_params(param_set)
    assert r["beta"] == beta
    assert abs(r["classical"] - classical) < 0.05
    assert r["meets_level"] is True


# ----------------------------------------------------------------------
# Parameter estimator — custom formula calibration anchors (must not drift)
# ----------------------------------------------------------------------

@pytest.mark.parametrize("n,hw,beta", [
    (512, 80, 328),   # T-Kyber hw=40/poly, k=2
    (512, 48, 313),   # T-Kyber hw=24/poly, k=2
    (768, 80, 522),   # T-Kyber hw=40/poly, k=3
])
def test_custom_calibration_anchors(n, hw, beta):
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_params(n=n, q=3329, sigma_s=math.sqrt(hw / n),
                            sigma_e=1.0, hw=hw)
    assert r["beta"] == beta


def test_hybrid_cheaper_for_sparse_secret():
    """The hybrid attack must be flagged cheaper than primal for a sparse secret."""
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_params(n=512, q=3329, sigma_e=1.0, hw=80)
    assert r["hybrid"] is not None
    assert r["hybrid"] < r["classical"]


def test_weak_params_flagged_below_l1():
    """A deliberately weak parameter set must not report Level 1 security."""
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_params(n=256, q=3329, sigma_s=0.3, sigma_e=1.0, hw=20)
    effective = min(r["classical"], r["hybrid"]) if r.get("hybrid") else r["classical"]
    assert effective < 118.0


# ----------------------------------------------------------------------
# Leakage analysis — structural invariants for both fields
# ----------------------------------------------------------------------

@pytest.mark.parametrize("q,zeta", [
    (3329, 17),       # ML-KEM
    (8380417, 1753),  # ML-DSA
])
def test_leakage_table_structure(q, zeta):
    with contextlib.redirect_stdout(io.StringIO()):
        rows = pqverify_leakage(q=q, zeta=zeta, n=256)
    table = [{"CRITICAL": 3, "HIGH": 2, "MEDIUM": 1, "LOW": 0}[r["risk"]] for r in rows]
    # Layer COUNT is scheme-determined: ML-KEM's zeta has order n -> incomplete
    # transform, 7 layers. ML-DSA's has order 2n -> complete, 8 layers. The
    # risk PATTERN is structural and identical; only the depth differs.
    expected = ([3, 2, 2, 2, 1, 1, 0, 0] if q == 8380417
                else [3, 2, 2, 2, 1, 1, 0])
    assert table == expected, f"q={q}: got {table}, expected {expected}"
    # Monotone non-increasing (information exposure only drops deeper into the NTT)
    assert all(table[i] >= table[i + 1] for i in range(len(table) - 1))
    # Exactly one CRITICAL layer, at layer 0
    assert table.count(3) == 1 and table[0] == 3


def test_leakage_cumulative_rank():
    """Cumulative rank of a 7-layer 256-coeff NTT is 128+64+...+2 = 254."""
    with contextlib.redirect_stdout(io.StringIO()):
        rows = pqverify_leakage(q=3329, zeta=17, n=256)
    assert sum(r["new_info"] for r in rows) == 254
    assert rows[-1]["cumul_rank"] == 254


# ----------------------------------------------------------------------
# KAT — requires the compiled C engine path; skip if unavailable
# ----------------------------------------------------------------------

def _ref_ntt_factory():
    Q = 3329
    def br7(x):
        r = 0
        for _ in range(7):
            r = (r << 1) | (x & 1); x >>= 1
        return r
    ZK = [pow(17, br7(i), Q) for i in range(128)]
    def ntt(p):
        f = [x % Q for x in p]; k = 1
        for L in (128, 64, 32, 16, 8, 4, 2):
            for s in range(0, 256, 2 * L):
                z = ZK[k]; k += 1
                for j in range(s, s + L):
                    t = (z * f[j + L]) % Q
                    f[j + L] = (f[j] - t) % Q
                    f[j] = (f[j] + t) % Q
        return f
    return ntt


def test_kat_accepts_correct_ntt():
    ntt = _ref_ntt_factory()
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_kat(ntt, k=4)
    assert r["verified"] is True


def test_kat_rejects_corrupted_ntt():
    """A single corrupted output coefficient must be caught."""
    ref = _ref_ntt_factory()
    def broken(p):
        f = ref(p); f[0] = (f[0] + 1) % 3329
        return f
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_kat(broken, k=4)
    assert r["verified"] is False


def test_watcher_covers_every_bundled_vector():
    """Every pinned vector file must be watched for upstream drift.

    The bundle is frozen for determinism; the watcher is what tells the
    maintainer when upstream has moved so re-pinning is a deliberate act. A
    file that is bundled but unwatched can drift silently -- exactly the
    failure the watcher exists to prevent. This caught SLH-DSA-keyGen-FIPS205
    and the two internalProjection.json files being bundled but untracked.
    """
    import gzip, json, re, pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    bundle = root / "pq_verify" / "vectors" / "acvp_vectors.json.gz"
    watcher = root / "tools" / "check_vectors.py"
    if not bundle.exists() or not watcher.exists():
        import pytest
        pytest.skip("bundle or watcher not present in this layout")

    from pq_verify.core import _VECTOR_BUNDLES        # the NIST archives
    bundled = set()
    for name in _VECTOR_BUNDLES:
        with gzip.open(bundle.parent / name, "rt") as fh:
            bundled |= set(json.load(fh).keys())
    assert any(k.startswith("SLH-DSA-sigGen") for k in bundled)

    src = watcher.read_text()
    block = re.search(r"TARGETS = \{(.*?)\n\}", src, re.S).group(1)
    watched = set()
    for m in re.finditer(r'"([^"]+)":\s*\[([^\]]+)\]', block):
        for f in re.findall(r'"([^"]+)"', m.group(2)):
            watched.add(f"{m.group(1)}/{f}")

    unwatched = bundled - watched
    assert not unwatched, (
        f"bundled but NOT watched for drift: {sorted(unwatched)} -- "
        f"add them to TARGETS in tools/check_vectors.py")


def _load_watcher():
    import importlib.util, pathlib
    path = (pathlib.Path(__file__).resolve().parent.parent
            / "tools" / "check_vectors.py")
    if not path.exists():
        pytest.skip("watcher not present in this layout")
    spec = importlib.util.spec_from_file_location("check_vectors", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_watcher_compares_upstream_to_the_shipped_bundle(tmp_path):
    """The watcher must flag a bundle that lags upstream even when upstream
    matches its own baseline.

    Comparing upstream only to the baseline let the ML-KEM encapDecap and
    ML-DSA sigVer bundles sit two NIST fixes behind while every weekly run
    reported "no change".
    """
    import json
    w = _load_watcher()
    current = {"A/x.json": {"sha256": "aa" * 32, "bytes": 1},
               "B/y.json": {"sha256": "bb" * 32, "bytes": 1},
               "C/z.json": {"sha256": "cc" * 32, "bytes": 1}}
    manifest = tmp_path / "MANIFEST.json"
    manifest.write_text(json.dumps({
        "A/x.json": {"sha256": "aa" * 32, "bytes": 1},     # current
        "B/y.json": {"sha256": "00" * 32, "bytes": 1},     # behind
    }))                                                     # C: unmanifested
    history = {"B/y.json": {"bb" * 32: {"first_seen": "2026-08-07"}}}

    out = "\n".join(w.bundle_behind(current, history, str(manifest)))
    assert "[A/x.json]" not in out
    assert "[B/y.json] BUNDLE BEHIND UPSTREAM" in out
    assert "first seen 2026-08-07" in out
    assert "[C/z.json] shipped in the bundle but missing from MANIFEST" in out

    manifest.write_text(json.dumps(current))
    assert w.bundle_behind(current, {}, str(manifest)) == []


def _bundled_keycheck_tests():
    import gzip, json, pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    with gzip.open(root / "pq_verify" / "vectors" / "acvp_vectors.json.gz",
                   "rt") as fh:
        ed = json.load(fh)["ML-KEM-encapDecap-FIPS203/internalProjection.json"]
    for g in ed["testGroups"]:
        if g["function"] in ("encapsulationKeyCheck", "decapsulationKeyCheck"):
            for t in g["tests"]:
                yield g["function"], g["parameterSet"], t


def test_manifest_records_every_bundled_file_and_its_nist_commit():
    """MANIFEST.json is what the watcher compares upstream against and what
    reports cite as the vector revision, so it must cover the whole bundle."""
    import gzip, json, pathlib, re
    vec = pathlib.Path(__file__).resolve().parent.parent / "pq_verify" / "vectors"
    bundled = set()
    for arc in ("acvp_vectors.json.gz", "slhdsa_sig_vectors.json.gz"):
        with gzip.open(vec / arc, "rt") as fh:
            bundled |= set(json.load(fh))
    manifest = json.loads((vec / "MANIFEST.json").read_text())
    assert set(manifest) == bundled
    for name, entry in manifest.items():
        assert re.fullmatch(r"[0-9a-f]{7,40}", entry.get("nist_commit", "")), name


def test_invalid_key_vectors_exercise_more_than_length():
    """Every bundled key-check vector must have the parameter set's exact key
    length, so a checker that tests only length cannot pass them.

    An earlier pinned NIST revision (c924096) shipped every invalid
    encapsulation key 416 bytes over length (NIST fixed it in ad33b3d). A
    length-only checker scored 30/30 on it, and a fixed-size C API reading
    only the first 1184 bytes saw a valid key. Against these vectors the same
    checker scores 15/30.
    """
    from pq_verify.core import check_encapsulation_key, check_decapsulation_key
    k = {"ML-KEM-512": 2, "ML-KEM-768": 3, "ML-KEM-1024": 4}
    rejected_by_content = {"encapsulationKeyCheck": 0, "decapsulationKeyCheck": 0}
    for fn, ps, t in _bundled_keycheck_tests():
        ek, dk = bytes.fromhex(t["ek"]), bytes.fromhex(t["dk"])
        assert len(ek) == 384 * k[ps] + 32, (ps, t["tcId"], len(ek))
        assert len(dk) == 768 * k[ps] + 96, (ps, t["tcId"], len(dk))
        check = (check_encapsulation_key(ek, ps)
                 if fn == "encapsulationKeyCheck"
                 else check_decapsulation_key(dk, ps))
        assert check == t["testPassed"], (fn, ps, t["tcId"], t.get("reason"))
        if not t["testPassed"]:
            rejected_by_content[fn] += 1
    # Each group must contain invalid keys, or the negative path is untested.
    assert all(n > 0 for n in rejected_by_content.values()), rejected_by_content


def test_reports_name_the_pinned_vector_revision():
    from pq_verify.core import _vector_label, _pkg_dir
    import os
    pinned = os.path.join(_pkg_dir(), "vectors")
    label = _vector_label(pinned, "ML-KEM-encapDecap-FIPS203")
    assert label == "pinned (NIST ACVP-Server c719d09)"
    assert _vector_label(None).startswith("LIVE")
    assert _vector_label("/elsewhere") == "local: /elsewhere"


def test_mldsa_freivalds_engine():
    """The 32-bit Freivalds engine must accept a correct ML-DSA NTT and reject
    a wrong one -- including a 7-layer (ML-KEM-shaped) transform.

    That last case matters: a 7-layer transform applied to ML-DSA was a real
    bug in this codebase, and a check that only ever passes would not have
    caught it.
    """
    import ctypes, random, io, contextlib
    import pq_verify.core as core
    with contextlib.redirect_stdout(io.StringIO()):
        eng = core.compile_all(); core.bind_all(eng)
    z32 = eng.get('zq32')
    if z32 is None or not hasattr(z32, 'zq32_freivalds_ntt'):
        import pytest; pytest.skip("zq32 engine unavailable")

    Q, Z, N = 8380417, 1753, 256
    mk = lambda p: (ctypes.c_uint32 * N)(*p)
    random.seed(4242)
    x = [random.randint(0, Q - 1) for _ in range(N)]

    # correct NTT -> accepted
    xa, ya = mk(x), mk(x)
    z32.zq32_ntt_forward(ya, N, Q, Z)
    assert z32.zq32_freivalds_ntt(xa, ya, N, Q, Z, 10, 1) == 1, \
        "correct ML-DSA NTT was rejected"

    # single-coefficient corruption -> rejected
    yb = mk([ya[i] for i in range(N)])
    yb[13] = (yb[13] + 1) % Q
    assert z32.zq32_freivalds_ntt(xa, yb, N, Q, Z, 10, 1) == 0, \
        "off-by-one corruption was accepted"

    # a 7-layer (ML-KEM-shaped) transform is NOT ML-DSA's NTT -> rejected
    zt = [pow(Z, int(format(i, '08b')[::-1], 2), Q) for i in range(256)]
    f, k, L = list(x), 1, 128
    while L >= 2:
        s = 0
        while s < N:
            w = zt[k]; k += 1
            for j in range(s, s + L):
                t = (w * f[j + L]) % Q
                f[j + L] = (f[j] - t) % Q
                f[j] = (f[j] + t) % Q
            s += 2 * L
        L //= 2
    assert z32.zq32_freivalds_ntt(xa, mk(f), N, Q, Z, 10, 1) == 0, \
        "a 7-layer transform was accepted as ML-DSA's 8-layer NTT"


# ----------------------------------------------------------------------
# The engines refuse what they cannot hold, and the checks built on them
# fail when their claim is false
#
# zq_add_sparse and zq32_add_sparse dropped a term whose variable was outside
# the system and added the rest of the row; no init checked the variable
# count against what its engine holds; and every init and add call returned
# a code no caller read. The butterfly checks counted a system the solver
# called unsatisfiable as no mismatch, and the ML-DSA full-NTT check compared
# 27 butterflies of the Python layer with the same formula.
# ----------------------------------------------------------------------

def _all_engines():
    import pq_verify.core as core
    with contextlib.redirect_stdout(io.StringIO()):
        eng = core.compile_all(); core.bind_all(eng)
    if not all(eng.get(k) for k in ("gf2", "zq", "zq32")):
        pytest.skip("an engine is unavailable (no C compiler)")
    return core, eng


def test_engines_refuse_what_they_cannot_hold():
    import ctypes, re
    core, eng = _all_engines()
    systems = {"gf2": core.GF2S, "zq": core.ZqS, "zq32": core.Zq32S}

    def init(name, s, nv):
        fn = getattr(eng[name], f"{name}_init")
        return fn(ctypes.byref(s), nv) if name == "gf2" else fn(ctypes.byref(s), nv, 0)

    for name, macro, src in (("gf2", "GF2_MAX_VARS", core.GF2_C),
                             ("zq", "ZQ_MAX_VARS", core.ZQ_C),
                             ("zq32", "ZQ32_MAX_VARS", core.ZQ32_C)):
        cap = int(re.search(rf"#define {macro} (\d+)", src).group(1))
        s = systems[name]()
        with pytest.raises(core.EngineInputError) as e:
            init(name, s, cap + 1)
        assert e.value.rc == -1, name
        assert init(name, s, cap) == 0, name
    for name, ty in (("zq", ctypes.c_uint16), ("zq32", ctypes.c_uint32)):
        s = systems[name]()
        init(name, s, 4)
        add = getattr(eng[name], f"{name}_add_sparse")
        with pytest.raises(core.EngineInputError) as e:
            add(ctypes.byref(s), (ctypes.c_int * 2)(1, 4), (ty * 2)(1, 1), 2, 0)
        assert e.value.rc == -2 and s.num_equations == 0, \
            f"{name}: a row was added without its out-of-range term"
        add(ctypes.byref(s), (ctypes.c_int * 2)(1, 3), (ty * 2)(1, 1), 2, 0)
        assert s.num_equations == 1


def test_mldsa_full_ntt_check_puts_every_butterfly_through_the_engine():
    import random
    core, eng = _all_engines()
    z32, zetas, Q = eng["zq32"], core._dilithium_zeta_table(), core.DILI_Q
    random.seed(20261022)
    f = [random.randint(0, Q - 1) for _ in range(256)]
    total = 0
    for layer in range(8):
        out = core._ntt_layer_dili(f, layer, zetas)
        ok, n, _ = core._verify_ntt_layer_dili(z32, f, out, layer, zetas)
        assert ok and n == 128, layer
        total += n
        for pos in (0, 129, 255):          # one wrong output, anywhere in the layer
            bad = list(out)
            bad[pos] = (bad[pos] + 1) % Q
            assert not core._verify_ntt_layer_dili(z32, f, bad, layer, zetas)[0], \
                (layer, pos)
        f = out
    assert total == 1024
    with contextlib.redirect_stdout(io.StringIO()):
        r = core.audit_full_ntt_dilithium(z32)
    assert r.tests[0]["name"] == "8-layer Dilithium NTT (1024 butterflies)"
    assert all(t["passed"] for t in r.tests), r.tests


class _Unsat:
    """A real engine, except that every solve says unsatisfiable."""
    def __init__(self, lib):
        self._lib = lib

    def __getattr__(self, name):
        return getattr(self._lib, name)

    def zq_solve(self, s, r):
        r._obj.satisfiable = 0

    def zq32_solve(self, s, r):
        r._obj.satisfiable = 0


def test_butterfly_checks_fail_when_the_solver_finds_no_solution():
    core, eng = _all_engines()
    with contextlib.redirect_stdout(io.StringIO()):
        results = [core.audit_kyber(_Unsat(eng["zq"]), n_bf=5),
                   core.audit_dilithium(_Unsat(eng["zq32"]), n_bf=5),
                   core.audit_twiddle_completeness(_Unsat(eng["zq"])),
                   core.audit_full_ntt_dilithium(_Unsat(eng["zq32"])),
                   core.audit_keygen(_Unsat(eng["zq"]), n_inst=5),
                   core.audit_reproducibility_hash(_Unsat(eng["zq"]))]
    for r in results:
        assert not all(t["passed"] for t in r.tests), r.engine


def test_reproducibility_hash_is_compared_with_the_python_butterflies():
    """It reported a hash and passed whatever the hash was."""
    core, eng = _all_engines()

    class OffByOne(_Unsat):
        def zq_solve(self, s, r):
            self._lib.zq_solve(s, r)
            r._obj.assignment[3] = (r._obj.assignment[3] + 1) % 3329

    with contextlib.redirect_stdout(io.StringIO()):
        good = core.audit_reproducibility_hash(eng["zq"])
        bad = core.audit_reproducibility_hash(OffByOne(eng["zq"]))
    assert good.tests[0]["passed"], good.tests
    assert not bad.tests[0]["passed"], bad.tests


def test_cubic_counts_are_checked_against_a_count_that_does_not_use_the_formula():
    """cubic_solution_count returns p^2 + (p-1)B(a,b) by definition, so the old
    comparison with that formula could not fail, and audit_curve's row passed
    whatever the count was. Sol3 is #{x^3+y^3+z^3 = 0} over F_p: counted
    directly, and for large p through y^2 = x^3 - 432."""
    core, eng = _all_engines()
    c = eng.get("cubic")
    if c is None:
        pytest.skip("cubic engine unavailable")

    def cone(p):                         # the definition, by brute force
        cubes = [pow(x, 3, p) for x in range(p)]
        return sum(1 for x in cubes for y in cubes for z in cubes
                   if (x + y + z) % p == 0)

    for p in (5, 7, 13, 19):
        assert c.cubic_solution_count(p) == core._fermat_cubic_count(p) == cone(p), p
    for p in (97, 331, 1051):
        assert c.cubic_solution_count(p) == core._fermat_cubic_count(p), p
    from pq_verify import ec
    big = 8380417
    n = ec.count(ec.Curve(0, (-432) % big, big))
    assert 1 + (big - 1) * n.n == c.cubic_solution_count(big)

    class WrongB:
        """B(a,b) off by one, and the count consistent with it."""
        def __init__(self, lib):
            self._lib = lib

        def __getattr__(self, name):
            return getattr(self._lib, name)

        def compute_B(self, a, b):
            return self._lib.compute_B(a, b) + 1

        def cubic_solution_count(self, p):
            n = self._lib.cubic_solution_count(p)
            return n + (p - 1) if p % 3 == 1 else n

    wrong = dict(eng, cubic=WrongB(c))
    with contextlib.redirect_stdout(io.StringIO()):
        cubic = core.audit_cubic(WrongB(c))
        curve = core.audit_curve(wrong, 2, 3, 97)
        curve_big = core.audit_curve(wrong, 1, 6, 8380417)
    assert not cubic.tests[0]["passed"], "a wrong B(a,b) passed audit_cubic"
    for r in (curve, curve_big):
        row = [t for t in r.tests if t["name"] == "Cubic B(a,b)"]
        assert row and not row[0]["passed"], r.engine
    with contextlib.redirect_stdout(io.StringIO()):
        right = core.audit_curve(eng, 2, 3, 97)
    assert [t["passed"] for t in right.tests if t["name"] == "Cubic B(a,b)"] == [True]


def test_b4_fails_when_no_anomalous_curve_is_found(monkeypatch):
    """Every prime B4 lists has anomalous curves, so a point count that never
    finds one must fail it; it passed as 0/0."""
    core, eng = _all_engines()
    monkeypatch.setattr(core, "_count_points", lambda a, b, p: 0)
    with contextlib.redirect_stdout(io.StringIO()):
        r = core.audit_adversarial(eng)
    row = [t for t in r.tests if t["name"].startswith("B4")]
    assert row and not row[0]["passed"], row


def test_point_counts_are_exact_and_decided_below_2_64():
    """The baby-step giant-step count it replaces returned 18 points for
    y^2 = x^3 + 5 over F_19, which has 27, and could not decide some j = 0
    curves (it did not use the twist). Every count is now exact, decided,
    and carries a certificate that check_count verifies."""
    import random
    from pq_verify import ec
    import pq_verify.core as core
    rng = random.Random(11)
    primes = [p for p in range(5, 400) if ec.is_prime(p)] + [10007, 10093, 10267, 10303, 20011]
    for p in primes:
        curves = [(0, b) for b in (1, 2, 7, (-432) % p)] + [(1, 0), (2, 3)]
        curves += [(rng.randrange(p), rng.randrange(p)) for _ in range(2)]
        for a, b in curves:
            if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                continue
            E = ec.Curve(a % p, b % p, p)
            got = ec.count(E)
            assert got is not None and got.n == core._count_points(a, b, p), (p, a, b, got)
            assert ec.check_count(E, got)
    assert ec.count(ec.Curve(0, 5, 19)).n == 27


# ----------------------------------------------------------------------
# Prompt / response verification (pq_verify.response)
#
# The route to implementations that cannot be dlopen'd. The invariants that
# matter here are (a) the emitted prompt never contains an answer, and (b) a
# response that covers less than the prompt is never scored as a pass.
# ----------------------------------------------------------------------

import json

from pq_verify.response import (
    build_prompt,
    available_parameter_sets,
    verify_response,
    _prompt_id,
)

_PS = "ML-KEM-512"


@pytest.fixture(scope="module")
def prompt512():
    return build_prompt(_PS)


@pytest.fixture(scope="module")
def response512(prompt512):
    """Answer the prompt with kyber-py, standing in for a vendor."""
    pytest.importorskip("kyber_py")
    from kyber_py.ml_kem import ML_KEM_512
    from pq_verify import check_encapsulation_key, check_decapsulation_key

    out = {"schema": "pq-verify/acvp-response", "schema_version": "1.0",
           "promptId": prompt512["promptId"], "parameterSet": _PS,
           "implementation": {"name": "kyber-py"}, "suites": []}
    for s in prompt512["suites"]:
        groups = []
        for g in s["testGroups"]:
            fn, tests = g.get("function"), []
            for t in g["tests"]:
                tc = t["tcId"]
                if s["mode"] == "keyGen":
                    ek, dk = ML_KEM_512._keygen_internal(
                        bytes.fromhex(t["d"]), bytes.fromhex(t["z"]))
                    tests.append({"tcId": tc, "ek": ek.hex(), "dk": dk.hex()})
                elif fn == "encapsulation":
                    k, c = ML_KEM_512._encaps_internal(
                        bytes.fromhex(t["ek"]), bytes.fromhex(t["m"]))
                    tests.append({"tcId": tc, "c": c.hex(), "k": k.hex()})
                elif fn == "decapsulation":
                    k = ML_KEM_512._decaps_internal(
                        bytes.fromhex(t["dk"]), bytes.fromhex(t["c"]))
                    tests.append({"tcId": tc, "k": k.hex()})
                elif fn == "encapsulationKeyCheck":
                    tests.append({"tcId": tc, "testPassed": bool(
                        check_encapsulation_key(bytes.fromhex(t["ek"]), _PS))})
                else:
                    tests.append({"tcId": tc, "testPassed": bool(
                        check_decapsulation_key(bytes.fromhex(t["dk"]), _PS))})
            groups.append({"tgId": g["tgId"], "tests": tests})
        out["suites"].append({"suite": s["suite"], "testGroups": groups})
    return out


def _write(tmp_path, doc, name="response.json"):
    p = tmp_path / name
    p.write_text(json.dumps(doc))
    return str(p)


def _run(path):
    with contextlib.redirect_stdout(io.StringIO()):
        return verify_response(path, verbose=False)


def test_parameter_sets_cover_all_three_fips():
    sets = available_parameter_sets()
    assert {"ML-KEM-512", "ML-KEM-768", "ML-KEM-1024"} <= set(sets)
    assert {"ML-DSA-44", "ML-DSA-65", "ML-DSA-87"} <= set(sets)
    assert any(s.startswith("SLH-DSA-") for s in sets)


def test_prompt_carries_no_answers(prompt512):
    """A question must never contain the value it is asking for."""
    for s in prompt512["suites"]:
        for g in s["testGroups"]:
            keys = {k for t in g["tests"] for k in t}
            assert not (set(g["answerFields"]) & keys), (
                f"{s['suite']} tg{g['tgId']} leaks {g['answerFields']}")


def test_prompt_id_is_reproducible(prompt512):
    """The binding is only worth anything if it recomputes from the bundle."""
    again = build_prompt(_PS)
    assert again["promptId"] == prompt512["promptId"]
    assert _prompt_id(again["suites"]) == prompt512["promptId"]
    assert build_prompt("ML-KEM-768")["promptId"] != prompt512["promptId"]


def test_mldsa_65_prompt_asks_every_pinned_question():
    p = build_prompt("ML-DSA-65")
    assert p["questionCount"] == 205        # 25 keyGen + 120 sigGen + 60 sigVer
    assert sum(build_prompt(f"ML-DSA-{n}")["questionCount"]
               for n in (44, 65, 87)) == 615


def test_correct_response_verifies(tmp_path, response512):
    r = _run(_write(tmp_path, response512))
    assert r["status"] == "VERIFIED" and r["verified"] is True
    assert r["passed"] == r["total"] == r["questions"] == 80
    assert r["unanswered"] == 0 and r["malformed"] == 0 and not r["findings"]
    assert r["prompt_binding"] == "confirmed"


def test_response_result_is_never_artifact_bound(tmp_path, response512):
    """A response proves computation, not provenance. The report must say so."""
    r = _run(_write(tmp_path, response512))
    assert r["artifact"]["bound"] is False
    assert r["artifact"]["sha256"] is None
    assert r["artifact"]["summary"] == "none — vendor-supplied response"


def test_vendor_asserted_hash_is_not_a_binding(tmp_path, response512):
    doc = json.loads(json.dumps(response512))
    doc["artifact"] = {"sha256": "ab" * 32}
    r = _run(_write(tmp_path, doc))
    assert r["artifact"]["bound"] is False
    assert r["artifact"]["vendor_asserted_sha256"] == "ab" * 32
    assert "not verified by pq-verify" in r["artifact"]["summary"]


def test_partial_response_is_incomplete_never_a_pass(tmp_path, response512):
    """Three correct answers out of eighty is 3/80 INCOMPLETE, not 3/3 PASS.

    A skip that reads as a pass is the failure mode this tool exists to stop.
    """
    doc = json.loads(json.dumps(response512))
    kg = [s for s in doc["suites"] if s["suite"] == "ML-KEM-keyGen-FIPS203"][0]
    kg["testGroups"][0]["tests"] = kg["testGroups"][0]["tests"][:3]
    doc["suites"] = [kg]
    r = _run(_write(tmp_path, doc))
    assert r["verified"] is False
    assert r["status"] == "INCOMPLETE"
    assert r["answered"] == 3 and r["passed"] == 3
    assert r["total"] == 80 and r["unanswered"] == 77
    # groups nobody answered are not reported as failing groups
    for label, (ok, ans, tot) in r["detail"].items():
        if "keyGen" not in label:
            assert (ok, ans) == (0, 0), label


def test_wrong_answer_is_a_finding(tmp_path, response512):
    doc = json.loads(json.dumps(response512))
    kg = [s for s in doc["suites"] if s["suite"] == "ML-KEM-keyGen-FIPS203"][0]
    t = kg["testGroups"][0]["tests"][0]
    t["ek"] = ("0" if t["ek"][0] != "0" else "1") + t["ek"][1:]
    r = _run(_write(tmp_path, doc))
    assert r["verified"] is False and r["status"] == "FINDINGS PRESENT"
    assert r["passed"] == 79 and r["answered"] == 80
    assert any("mismatch" in f for f in r["findings"])
    # a wrong answer is the error-level response rule
    assert [rule for f, rule in zip(r["findings"], r["finding_rules"])
            if "mismatch" in f] == ["PQV006"]


def test_flipped_boolean_decision_is_caught(tmp_path, response512):
    doc = json.loads(json.dumps(response512))
    ed = [s for s in doc["suites"] if s["suite"] == "ML-KEM-encapDecap-FIPS203"][0]
    for g in ed["testGroups"]:
        if "testPassed" in g["tests"][0]:
            g["tests"][0]["testPassed"] = not g["tests"][0]["testPassed"]
            break
    r = _run(_write(tmp_path, doc))
    assert r["verified"] is False and r["passed"] == 79


def test_malformed_answers_do_not_count_as_passes(tmp_path, response512):
    doc = json.loads(json.dumps(response512))
    kg = [s for s in doc["suites"] if s["suite"] == "ML-KEM-keyGen-FIPS203"][0]
    kg["testGroups"][0]["tests"][0]["ek"] = "not-hex"
    del kg["testGroups"][0]["tests"][1]["dk"]
    r = _run(_write(tmp_path, doc))
    assert r["malformed"] == 2
    assert r["passed"] == 78 and r["verified"] is False
    assert sum("malformed" in f for f in r["findings"]) == 2
    # an answer that cannot be read is not a wrong one: the could-not-verify rule
    assert [rule for f, rule in zip(r["findings"], r["finding_rules"])
            if "malformed" in f] == ["PQV000", "PQV000"]


def test_prompt_id_mismatch_refuses_to_verify(tmp_path, response512):
    """Answering a different question set is cannot-verify, not verified-and-failed."""
    doc = json.loads(json.dumps(response512))
    doc["promptId"] = "0" * 64
    r = _run(_write(tmp_path, doc))
    assert r["status"] == "CANNOT VERIFY" and r["verified"] is False
    assert r["prompt_binding"] == "mismatch"
    assert r["passed"] == 0 and r["answered"] == 0


def test_unknown_test_case_ids_are_reported(tmp_path, response512):
    doc = json.loads(json.dumps(response512))
    doc["suites"][0]["testGroups"][0]["tests"].append(
        {"tcId": 10 ** 7, "ek": "00", "dk": "00"})
    r = _run(_write(tmp_path, doc))
    assert r["unknown"] and "10000000" in r["unknown"][0]
    assert r["verified"] is False


def test_raw_acvp_response_is_accepted_without_binding(tmp_path, response512):
    """A vendor whose harness already emits ACVP responses need not reshape them."""
    kg = [s for s in response512["suites"]
          if s["suite"] == "ML-KEM-keyGen-FIPS203"][0]
    raw = {"vsId": 1, "algorithm": "ML-KEM", "mode": "keyGen",
           "revision": "FIPS203", "testGroups": kg["testGroups"]}
    r = _run(_write(tmp_path, raw))
    assert r["parameter_set"] == _PS          # inferred from the tcIds
    assert r["prompt_binding"] == "absent"    # stated, not assumed
    assert r["answered"] == 25 and r["passed"] == 25
    assert r["status"] == "INCOMPLETE"        # the prompt asked for 80


def test_hex_case_and_whitespace_are_not_findings(tmp_path, response512):
    doc = json.loads(json.dumps(response512))
    for s in doc["suites"]:
        for g in s["testGroups"]:
            for t in g["tests"]:
                for k, v in t.items():
                    if k != "tcId" and isinstance(v, str):
                        t[k] = " " + v.upper() + " "
    r = _run(_write(tmp_path, doc))
    assert r["verified"] is True and r["passed"] == 80


def test_unreadable_response_is_cannot_verify(tmp_path):
    p = tmp_path / "junk.json"
    p.write_text("{not json")
    r = _run(str(p))
    assert r["status"] == "CANNOT VERIFY" and r["verified"] is False
    r = _run(str(tmp_path / "absent.json"))
    assert r["status"] == "CANNOT VERIFY"


def test_response_report_records_the_binding(tmp_path, response512):
    from pq_verify.report import to_json_response
    doc = to_json_response(_run(_write(tmp_path, response512)))
    assert doc["schema"] == "pq-verify/response-result"
    assert doc["artifact"]["bound"] is False
    assert doc["coverage"] == {"questions": 80, "answered": 80,
                               "unanswered": 0, "unknown": [], "not_asked": []}


def test_cannot_verify_and_mismatch_map_to_different_rules():
    """The response verifier files cannot-verify and malformed rows under
    PQV000, a warning, and mismatches under PQV006, an error (its rows'
    rules: test_wrong_answer_is_a_finding and
    test_malformed_answers_do_not_count_as_passes)."""
    from pq_verify.report import RULES
    assert RULES["PQV000"]["level"] == "warning"   # absent check, not a failure
    assert RULES["PQV006"]["level"] == "error"


# ----------------------------------------------------------------------
# Artifact binding — every report states what it was bound to
#
# `artifact` is a field, not a caveat: `sha256 <hash>` when a file was loaded,
# `none — <why>` when one was not. It is independent of the verdict: a library
# that could not be audited is still bound to the file that was read.
# ----------------------------------------------------------------------

from pq_verify.report import (
    artifact_bound,
    artifact_unbound,
    to_json,
    to_json_acvp,
    to_json_kem,
    to_sarif,
)

_SCAN = [{"name": "lib.so:ntt", "passed": 1, "total": 3,
          "findings": ["NTT: layer 3 mismatch"], "finding_rules": ["PQV001"],
          "finding_keys": ["ntt"]}]


def test_artifact_bound_is_the_file_digest(tmp_path):
    import hashlib
    p = tmp_path / "lib.so"
    p.write_bytes(b"\x7fELF not really")
    a = artifact_bound(str(p))
    assert a["bound"] is True
    assert a["sha256"] == hashlib.sha256(p.read_bytes()).hexdigest()
    assert a["summary"] == f"sha256 {a['sha256']}"


def test_artifact_unbound_names_the_reason():
    a = artifact_unbound("vendor-supplied response")
    assert a["bound"] is False and a["sha256"] is None
    assert a["summary"] == "none — vendor-supplied response"


def test_scan_report_carries_the_binding(tmp_path):
    p = tmp_path / "lib.so"
    p.write_bytes(b"x")
    doc = to_json(_SCAN, artifact=artifact_bound(str(p)))
    assert doc["artifact"]["bound"] is True
    assert doc["artifact"]["path"] == str(p)


def test_scan_report_without_a_binding_is_unchanged():
    """Existing output must not grow a field until a caller asks for one."""
    assert "artifact" not in to_json(_SCAN)


def test_sarif_records_the_artifact_hash(tmp_path):
    p = tmp_path / "lib.so"
    p.write_bytes(b"x")
    a = artifact_bound(str(p))
    s = to_sarif(_SCAN, artifact=a)["runs"][0]
    assert s["artifacts"][0]["hashes"]["sha-256"] == a["sha256"]
    assert s["artifacts"][0]["location"]["uri"].endswith("lib.so")
    assert s["properties"]["pqVerifyArtifact"] == a["summary"]
    # the finding still points at the target, unaffected by the new field
    assert s["results"][0]["locations"][0]["physicalLocation"][
        "artifactLocation"]["uri"] == "lib.so"


def test_sarif_omits_artifacts_when_nothing_was_loaded():
    assert "artifacts" not in to_sarif(_SCAN)["runs"][0]
    s = to_sarif(_SCAN, artifact=artifact_unbound("vendor-supplied response"))
    assert "artifacts" not in s["runs"][0]
    assert s["runs"][0]["properties"]["pqVerifyArtifact"].startswith("none —")


def test_kem_audit_binds_the_file_even_when_it_cannot_be_audited(tmp_path):
    """Binding and verdict are separate facts: the file was read either way."""
    p = tmp_path / "lib.so"
    p.write_bytes(b"x")
    doc = to_json_kem(None, artifact=artifact_bound(str(p)),
                      param_set="ML-KEM-768", library=str(p))
    assert doc["artifact"]["bound"] is True
    assert doc["status"] == "CANNOT VERIFY" and doc["verified"] is False
    assert doc["findings"] and doc["findings"][0].startswith("cannot verify:")


def test_kem_audit_report_shape():
    res = {"verified": False, "passed": 55, "total": 60,
           "detail": {"keyGen": (25, 25), "encaps": (25, 25), "decaps": (5, 10)},
           "outcomes": {"keyGen": "pass", "encaps": "pass", "decaps": "fail"},
           "library": "/x/lib.so", "symbols": {"keypair": "kp"}}
    doc = to_json_kem(res, param_set="ML-KEM-768")
    assert doc["status"] == "FINDINGS PRESENT"
    assert doc["outcomes"] == {"decaps": "fail", "encaps": "pass", "keyGen": "pass"}
    assert doc["summary"]["checks_passed"] == 55
    assert doc["stages"]["decaps"] == {"passed": 5, "total": 10}
    assert len(doc["findings"]) == 1 and "decaps" in doc["findings"][0]
    # no file was passed, so the report says so rather than staying silent
    assert doc["artifact"]["bound"] is False


def test_acvp_report_is_explicitly_unbound():
    doc = to_json_acvp({
        "ML-KEM (FIPS 203)": {"verified": True, "passed": 240, "total": 240,
                              "detail": {"keyGen/ML-KEM-512": (25, 25)}},
        "ML-DSA (FIPS 204)": {"verified": True, "passed": 615, "total": 615,
                              "detail": {}},
    })
    assert doc["verified"] is True and doc["status"] == "VERIFIED"
    assert doc["summary"]["checks_total"] == 855
    assert doc["artifact"]["bound"] is False
    assert "no vendor binary loaded" in doc["artifact"]["summary"]
    assert doc["groups"]["ML-KEM (FIPS 203)/keyGen/ML-KEM-512"]["total"] == 25


def test_acvp_report_marks_a_suite_that_did_not_run():
    doc = to_json_acvp({"ML-DSA (FIPS 204)": None})
    assert doc["suites"]["ML-DSA (FIPS 204)"]["ran"] is False
    assert doc["status"] == "CANNOT VERIFY" and doc["verified"] is False


def test_acvp_report_is_not_verified_when_one_requested_suite_did_not_run():
    """SLH-DSA passing 624/624 must not cover for ML-KEM and ML-DSA missing."""
    doc = to_json_acvp({"ML-KEM (FIPS 203)": None, "ML-DSA (FIPS 204)": None,
                        "SLH-DSA (FIPS 205)": {"verified": True, "passed": 624,
                                               "total": 624, "detail": {}}})
    assert doc["verified"] is False and doc["status"] == "CANNOT VERIFY"
    assert doc["summary"]["not_run"] == ["ML-DSA (FIPS 204)", "ML-KEM (FIPS 203)"]


# ----------------------------------------------------------------------
# CLI exit codes — a run that did not verify must not pass a CI gate
# ----------------------------------------------------------------------

# Libraries whose behaviour is a Python callback registered in THIS process.
# The CLI audits in a child process (pq_verify.isolate), which would load the
# same .so with nothing registered, so CLI calls on these run in-process.
_IN_PROCESS_SHIMS = set()


def _cli(*argv):
    import os
    from pq_verify.cli import main
    inproc = any(a in _IN_PROCESS_SHIMS for a in argv)
    old = os.environ.get("PQV_IN_PROCESS")
    if inproc:
        os.environ["PQV_IN_PROCESS"] = "1"
    try:
        with contextlib.redirect_stdout(io.StringIO()) as out:
            code = main(list(argv))
    finally:
        if inproc:
            if old is None:
                os.environ.pop("PQV_IN_PROCESS", None)
            else:
                os.environ["PQV_IN_PROCESS"] = old
    return code, out.getvalue()


def test_unauditable_kem_library_fails_the_gate(tmp_path):
    """--audit-kem on a library with no derandomised entry points.

    This used to set a variable nothing read, so CI saw exit 0 for a library
    that was never verified at all.
    """
    import json as _json
    so = tmp_path / "empty.so"
    so.write_bytes(b"\x7fELF")
    rpt = tmp_path / "kem.json"
    code, out = _cli("--audit-kem", str(so), "ML-KEM-768", "--accumulated", "0",
                     "--json", str(rpt), "--fail-on-finding")
    assert code == 1
    doc = _json.loads(rpt.read_text())
    assert doc["status"] == "CANNOT VERIFY"
    assert doc["artifact"]["bound"] is True      # the file was still read


def test_every_native_report_names_the_pq_verify_that_wrote_it(tmp_path):
    """SARIF named pq-verify's version (tool.driver.version); the native JSON
    reports did not, so a report from an old release read the same as one
    from the current release."""
    import inspect
    import json as _json
    import shutil
    import subprocess
    import pq_verify
    from pq_verify import report
    want = {"name": "pq-verify", "version": pq_verify.__version__}
    for doc in (report.to_json([]), report.to_json_response({}),
                report._envelope("pq-verify/x", None)):
        assert doc["tool"] == want and doc["schema_version"] == report.SCHEMA_VERSION == "1.3"
    # Every native writer starts from one of those three heads.
    assert inspect.getsource(report).count('"schema_version":') == 3
    runs = []
    fake = tmp_path / "empty.so"
    fake.write_bytes(b"\x7fELF")
    runs.append(("--audit-kem", str(fake), "ML-KEM-768", "--accumulated", "0"))
    if shutil.which("gcc"):                  # a library that loads, with no NTT in it
        src = tmp_path / "none.c"
        src.write_text("int pqv_nothing(void) { return 0; }\n")
        lib = tmp_path / "libnone.so"
        subprocess.run(["gcc", "-shared", "-fPIC", "-o", str(lib), str(src)], check=True)
        runs.append(("--audit-so", str(lib), "ntt"))
    for argv in runs:
        rpt = tmp_path / "r.json"
        code, out = _cli(*argv, "--json", str(rpt))
        assert code == 1 and _json.loads(rpt.read_text())["tool"] == want, (argv, out)


def test_json_flag_reports_when_it_writes_nothing(tmp_path):
    rpt = tmp_path / "none.json"
    code, out = _cli("--params", "ML-KEM-768", "--json", str(rpt))
    assert code == 0
    assert not rpt.exists()
    assert "wrote nothing" in out


def test_incomplete_response_fails_the_gate(tmp_path):
    import json as _json
    bad = tmp_path / "r.json"
    bad.write_text(_json.dumps({"schema": "pq-verify/acvp-response",
                                "parameterSet": "ML-KEM-512", "suites": []}))
    code, out = _cli("--verify-response", str(bad), "--fail-on-finding")
    assert code == 1
    assert "CANNOT VERIFY" in out


# ----------------------------------------------------------------------
# Python floor — the declared one and the real one must be the same
# ----------------------------------------------------------------------

def _declared_floor():
    """(major, minor) from pyproject's requires-python. Regex, not tomllib,
    because tomllib itself is 3.11+ and this test has to run at the floor."""
    import pathlib
    import re
    txt = (pathlib.Path(__file__).resolve().parent.parent
           / "pyproject.toml").read_text()
    m = re.search(r'^requires-python\s*=\s*"[^0-9]*(\d+)\.(\d+)', txt,
                  re.MULTILINE)
    assert m, "pyproject.toml has no parseable requires-python"
    return int(m.group(1)), int(m.group(2))


def _shipped_modules():
    import pathlib
    root = pathlib.Path(__file__).resolve().parent.parent / "pq_verify"
    mods = sorted(root.rglob("*.py"))
    assert len(mods) >= 5, f"expected the package's modules, found {mods}"
    return mods


def test_every_module_parses_at_the_declared_python_floor():
    """The package must actually run on the Python it advertises.

    Six f-strings in core.py carried a backslash inside the expression part,
    which is PEP 701 syntax and parses only on 3.12+. requires-python still
    said >=3.8, so pip installed happily on 3.11 and every import raised
    SyntaxError -- a claim that held right up until someone acted on it.

    This asserts metadata and code agree, so the next one fails here rather
    than in an adopter's CI.
    """
    import ast
    floor = _declared_floor()
    # Moving the floor DOWN is a claim nothing here can check: the scan below
    # is parse-only, and no interpreter older than this is on PATH to run. So
    # widening requires exercising it first, not editing one line of metadata.
    assert floor >= (3, 9), (
        f"requires-python was widened to {floor[0]}.{floor[1]}. 3.9 is the "
        f"floor CI actually runs, and the documented `pq-verify[full]` install "
        f"cannot resolve below it -- kyber-py and dilithium-py both require "
        f">=3.9. Exercise a lower version before claiming it.")
    for path in _shipped_modules():
        try:
            ast.parse(path.read_text(), filename=str(path),
                      feature_version=floor)
        except SyntaxError as exc:
            raise AssertionError(
                f"{path.name}:{exc.lineno} does not parse on Python "
                f"{floor[0]}.{floor[1]}, which pyproject.toml advertises: "
                f"{exc.msg}") from None


def _needs_precise_fstring_positions():
    """This detector is only sound on 3.12+.

    Before 3.12 an f-string's inner nodes carry the enclosing literal's
    position, so get_source_segment hands back the whole f-string and any
    escape in the LITERAL part reads as an offender. Skipping is honest;
    reporting false positives on 3.11 would not be.
    """
    import sys
    if sys.version_info < (3, 12):
        pytest.skip("f-string node positions are only exact on Python 3.12+")


def _pep701_offenders(src):
    """Backslash escapes inside f-string expression parts: 3.12+ syntax only.

    Checked by shape rather than by parsing at the floor, because
    ast.parse(feature_version=...) does NOT gate f-string tokenising -- a 3.12
    interpreter accepts PEP 701 whatever feature_version it is handed, so the
    parse-at-the-floor test above cannot see this class of defect at all.
    """
    import ast
    out = []
    for node in ast.walk(ast.parse(src)):
        if not isinstance(node, ast.JoinedStr):
            continue
        for v in node.values:
            if not isinstance(v, ast.FormattedValue):
                continue
            seg = ast.get_source_segment(src, v) or ""
            if "\\" in seg:
                out.append((v.lineno, seg))
    return out


def test_shape_guard_catches_the_bug_it_exists_for():
    """The guard is worthless if it cannot see the mutation it was written for."""
    _needs_precise_fstring_positions()
    reintroduced = '''print(f"{'\\u2705' if ok else '\\u274c'} done")'''
    assert _pep701_offenders(reintroduced), (
        "the shape guard no longer detects a backslash inside an f-string "
        "expression -- the defect it was written for could return unnoticed")
    assert not _pep701_offenders('m = OK if ok else BAD\nprint(f"{m} done")')


def test_no_glyph_escapes_remain_inside_f_string_expressions():
    """The specific defect, by shape rather than by line number."""
    _needs_precise_fstring_positions()
    for path in _shipped_modules():
        found = _pep701_offenders(path.read_text())
        assert not found, (
            f"{path.name}:{found[0][0]} puts a backslash inside an f-string "
            f"expression ({found[0][1][:40]}) -- PEP 701, 3.12+ only")


def _runnable_python(minor):
    """The python3.<minor> on PATH, if it runs and is that version.

    A name on PATH is not an interpreter. pyenv puts a shim on PATH for every
    version it knows of, and for one that is not installed the shim exits 127
    ("pyenv: python3.9: command not found"); the test below then reported
    that pq-verify does not import on 3.9. Only an executable that runs, in
    bounded time, and reports the version it was looked up as counts.
    """
    import shutil
    import subprocess
    exe = shutil.which(f"python3.{minor}")
    if not exe:
        return None
    try:
        v = subprocess.run(
            [exe, "-c", "import sys; print(tuple(sys.version_info[:2]))"],
            capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if v.returncode != 0 or v.stdout.strip() != f"(3, {minor})":
        return None
    return exe


def test_runnable_python_ignores_shims_and_other_versions(tmp_path, monkeypatch):
    """A pyenv shim for an uninstalled version, and an executable that
    answers as another version, are not python3.<minor>; one that runs and
    answers as that version is."""
    import os
    import sys
    if sys.platform == "win32":
        pytest.skip("shell-script stand-ins need a POSIX shell")
    cases = {
        "shim": ('echo "pyenv: python3.99: command not found" >&2\nexit 127\n',
                 False),
        "other-version": ('echo "(3, 12)"\n', False),
        "this-version": ('echo "(3, 99)"\n', True),
    }
    for name, (body, runnable) in cases.items():
        d = tmp_path / name
        d.mkdir()
        exe = d / "python3.99"
        exe.write_text("#!/bin/sh\n" + body)
        exe.chmod(0o755)
        monkeypatch.setenv("PATH", f"{d}{os.pathsep}{os.environ['PATH']}")
        found = _runnable_python(99)
        if runnable:
            assert found == str(exe), name
        else:
            assert found is None, f"{name}: {found}"


def test_package_imports_on_every_older_interpreter_present():
    """Strongest evidence available: actually run it on older Pythons.

    Skips where none are installed, so it never blocks a single-version CI,
    but turns any older interpreter on PATH into a real compatibility check.
    """
    import pathlib
    import subprocess
    import sys

    floor = _declared_floor()
    root = str(pathlib.Path(__file__).resolve().parent.parent)
    older = []
    for minor in range(floor[1], sys.version_info.minor):
        exe = _runnable_python(minor)
        if exe:
            older.append((minor, exe))
    if not older:
        pytest.skip(f"no interpreter older than 3.{sys.version_info.minor} "
                    f"on PATH at or above the declared floor 3.{floor[1]}")
    for minor, exe in older:
        r = subprocess.run(
            [exe, "-c", "import pq_verify; print(pq_verify.__version__)"],
            capture_output=True, text=True, cwd=root)
        assert r.returncode == 0, (
            f"pq-verify does not import on python3.{minor}, which "
            f"requires-python advertises:\n{r.stderr.strip()[-600:]}")


# ----------------------------------------------------------------------
# Untrusted load paths and generated-file handling
#
# Two demonstrated defects, kept as the exploits that proved them:
#   * ./libgf2_cfl.so was loaded from the working directory, and CDLL runs a
#     library's constructors -- arbitrary code execution inside the process
#     doing the verifying, in a tool whose normal use is "cd into the vendor's
#     build tree and run it".
#   * Generated C went to fixed /tmp paths, and open(path, 'w') follows
#     symlinks -- arbitrary file overwrite for any local user.
# ----------------------------------------------------------------------

def _gcc_or_skip():
    import shutil
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")


def test_engine_workdir_is_private_and_unpredictable():
    import os
    import stat
    from pq_verify.core import _pqv_workdir
    d = _pqv_workdir()
    assert os.path.isdir(d)
    mode = stat.S_IMODE(os.stat(d).st_mode)
    assert mode == 0o700, f"scratch directory is {oct(mode)}, must be 0700"
    # mkdtemp's suffix is random; a fixed name is what made the old paths
    # predictable enough to squat on
    assert os.path.basename(d) != "pqv-"
    assert _pqv_workdir() == d, "workdir must be stable within a process"


def test_no_hardcoded_tmp_paths_remain():
    """A fixed path under a world-writable directory is the whole bug class."""
    import pathlib
    import re
    src = (pathlib.Path(__file__).resolve().parent.parent
           / "pq_verify" / "core.py").read_text()
    offenders = []
    for i, line in enumerate(src.splitlines(), 1):
        if re.search(r"""['"]/tmp/""", line) and not line.lstrip().startswith("#"):
            offenders.append(f"{i}: {line.strip()[:90]}")
    assert not offenders, "fixed /tmp paths are back:\n  " + "\n  ".join(offenders)


def test_generated_sources_do_not_land_on_predictable_paths():
    import glob
    import os
    from pq_verify.core import compile_all, _pqv_workdir
    _gcc_or_skip()

    def _snapshot():
        out = {}
        for pat in ("/tmp/pqv_*.c", "/tmp/libpqv_*.so"):
            for f in glob.glob(pat):
                try:
                    out[f] = os.stat(f).st_mtime_ns
                except OSError:
                    pass
        return out

    before = _snapshot()
    compile_all()
    after = _snapshot()
    assert after == before, (
        "the run created or rewrote a fixed path under /tmp: "
        f"{sorted(set(after) ^ set(before)) or 'contents changed'}")
    wd = _pqv_workdir()
    produced = glob.glob(os.path.join(wd, "pqv_*.c"))
    assert produced, "engine sources should be written inside the private workdir"


def test_cfl_benchmark_ignores_a_library_in_the_working_directory(tmp_path,
                                                                  monkeypatch):
    """The exploit, as a test. CDLL runs constructors; this must not reach one."""
    import subprocess
    _gcc_or_skip()
    marker = tmp_path / "executed"
    src = tmp_path / "evil.c"
    src.write_text(
        '#include <stdio.h>\n'
        '__attribute__((constructor)) static void run(void) {\n'
        '    FILE *f = fopen("%s", "w");\n'
        '    if (f) { fprintf(f, "x"); fclose(f); }\n'
        '}\n' % marker)
    lib = tmp_path / "libgf2_cfl.so"
    if subprocess.run(["gcc", "-shared", "-fPIC", "-o", str(lib), str(src)],
                      capture_output=True).returncode != 0:
        pytest.skip("could not build the probe library")

    from pq_verify.core import audit_c_cfl
    monkeypatch.delenv("PQV_CFL_SO", raising=False)
    monkeypatch.chdir(tmp_path)
    with contextlib.redirect_stdout(io.StringIO()):
        r = audit_c_cfl({})
    assert not marker.exists(), (
        "a library in the working directory was loaded and its constructor ran")
    assert r is not None, "the benchmark must still report via the Python path"


def test_cfl_library_opt_in_requires_an_absolute_path(tmp_path, monkeypatch):
    from pq_verify.core import audit_c_cfl
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("PQV_CFL_SO", "libgf2_cfl.so")     # relative
    with contextlib.redirect_stdout(io.StringIO()) as out:
        audit_c_cfl({})
    assert "absolute path" in out.getvalue()


def test_engine_compilation_does_not_use_a_shell():
    """os.system() meant the compiler's diagnostics went to /dev/null, where a
    broken build looked exactly like a missing compiler."""
    import pathlib
    src = (pathlib.Path(__file__).resolve().parent.parent
           / "pq_verify" / "core.py").read_text()
    for i, line in enumerate(src.splitlines(), 1):
        if line.lstrip().startswith("#"):
            continue
        assert "os.system(" not in line, f"core.py:{i} shells out: {line.strip()[:80]}"


def test_a_missing_compiler_is_a_failed_build_not_a_crash(tmp_path):
    """The engines compile at runtime. Without gcc on PATH, subprocess raised
    FileNotFoundError out of the build helper, so the self-suite and --fndsa
    ended in a traceback, where SECURITY.md says the checks that need an
    engine are reported as not run. A missing compiler is now a failed build,
    which every caller reports that way."""
    from pq_verify import core
    src = tmp_path / "e.c"
    src.write_text("int f(void) { return 0; }\n")
    proc = core._cc("pqv-no-such-compiler", "-O1 -shared -fPIC", str(tmp_path / "e.so"), str(src))
    assert proc.returncode != 0 and "pqv-no-such-compiler" in proc.stderr


def test_fndsa_without_a_compiler_says_what_did_not_run(tmp_path):
    """End to end, in a process of its own (the engines build once per
    process) with nothing on PATH: no traceback, and the native-engine check
    is named as not run, in a run reported as degraded."""
    import os, pathlib, subprocess, sys
    root = pathlib.Path(__file__).resolve().parent.parent
    empty = tmp_path / "bin"
    empty.mkdir()
    p = subprocess.run(
        [sys.executable, "-c", "import sys; sys.path.insert(0, sys.argv[1]); "
         "from pq_verify.cli import main; sys.exit(main(['--fndsa']))", str(root)],
        capture_output=True, text=True, timeout=600, cwd=str(tmp_path),
        env={"PATH": str(empty), "HOME": str(tmp_path)})
    out = p.stdout + p.stderr
    assert "Traceback" not in out, out[-1500:]
    assert "native Z_q engine: not run (no working gcc)" in out
    assert "DEGRADED RUN" in out and "engines unavailable: zq" in out


def test_acvp_gate_fails_when_the_reference_implementations_are_missing(
        monkeypatch):
    """A broken dependency install must not report green.

    Without kyber-py and dilithium-py the ACVP suites verify nothing and report
    0/0. Until 2.7.0 `--acvp-all --fail-on-finding` exited 0 for that, so a CI
    job whose pip step silently failed looked identical to one that checked all
    855 vectors.
    """
    import sys
    from pq_verify.core import DEGRADED

    before = {k: list(v) for k, v in DEGRADED.items()}
    try:
        # make `from kyber_py... import` and `from dilithium_py... import` fail
        for mod in ("kyber_py", "kyber_py.ml_kem",
                    "dilithium_py", "dilithium_py.ml_dsa"):
            monkeypatch.setitem(sys.modules, mod, None)
        code, out = _cli("--acvp-all", "--fail-on-finding")
    finally:
        for k, v in before.items():
            DEGRADED[k][:] = v

    assert code == 1, "a run that verified nothing passed the gate"
    assert "0/0" in out
    assert "CANNOT VERIFY" in out


# ----------------------------------------------------------------------
# A response file is untrusted input
#
# --verify-response reads a file someone else produced. Three of these crashed
# with an uncaught traceback before 2.7.0. A crash is not a verdict: the tool's
# whole premise is that a check which did not run must say so, and a traceback
# says nothing at all.
# ----------------------------------------------------------------------

_MALFORMED = {
    "deep_nest":       "[" * 2000 + "]" * 2000,
    "bare_scalar":     "42",
    "bare_string":     '"hello"',
    "not_json":        "{not json at all",
    "null_groups":     {"parameterSet": "ML-KEM-512", "suites": [
                           {"suite": "ML-KEM-keyGen-FIPS203", "testGroups": None}]},
    "groups_not_list": {"parameterSet": "ML-KEM-512", "suites": [
                           {"suite": "ML-KEM-keyGen-FIPS203", "testGroups": {"a": 1}}]},
    "tests_scalar":    {"parameterSet": "ML-KEM-512", "suites": [
                           {"suite": "ML-KEM-keyGen-FIPS203",
                            "testGroups": [{"tgId": 1, "tests": 5}]}]},
    "tcid_unhashable": {"parameterSet": "ML-KEM-512", "suites": [
                           {"suite": "ML-KEM-keyGen-FIPS203", "testGroups": [
                               {"tgId": 1, "tests": [{"tcId": {"a": 1}, "ek": "00"}]}]}]},
    "tcid_huge":       {"parameterSet": "ML-KEM-512", "suites": [
                           {"suite": "ML-KEM-keyGen-FIPS203", "testGroups": [
                               {"tgId": 1, "tests": [{"tcId": 10 ** 400, "ek": "00"}]}]}]},
    "tcid_bool":       {"parameterSet": "ML-KEM-512", "suites": [
                           {"suite": "ML-KEM-keyGen-FIPS203", "testGroups": [
                               {"tgId": 1, "tests": [{"tcId": True, "ek": "00"}]}]}]},
    "suite_not_str":   {"parameterSet": "ML-KEM-512", "suites": [
                           {"suite": 123, "testGroups": []}]},
    "paramset_object": {"parameterSet": {"x": 1}, "suites": []},
    "promptid_list":   {"parameterSet": "ML-KEM-512", "promptId": [1, 2], "suites": []},
    "artifact_weird":  {"parameterSet": "ML-KEM-512", "artifact": [1, 2, 3], "suites": []},
    "raw_nonstr_alg":  {"algorithm": 7, "mode": "keyGen", "revision": "FIPS203",
                        "testGroups": []},
}


@pytest.mark.parametrize("name", sorted(_MALFORMED))
def test_malformed_response_never_crashes_and_never_verifies(name, tmp_path):
    """The two invariants that matter for an untrusted file.

    It must not raise -- a traceback is not a verdict -- and it must never come
    back VERIFIED, because nothing in a malformed document was checked.
    """
    import json as _json
    body = _MALFORMED[name]
    p = tmp_path / "response.json"
    p.write_text(body if isinstance(body, str) else _json.dumps(body))
    r = _run(str(p))                       # raises on regression; that is the test
    assert r["verified"] is False, f"{name} reported VERIFIED"
    assert r["status"] in ("CANNOT VERIFY", "INCOMPLETE", "FINDINGS PRESENT")
    assert r["passed"] <= r["total"]


# ----------------------------------------------------------------------
# Text from a vendor is shown, never obeyed
#
# A response, a transcript and a harness's replies are written by the party
# being checked. Printed raw, an escape sequence in one of their strings
# erased a line, printed "RESULT: VERIFIED" and hid what followed, and a line
# break followed by "::", or "##[" anywhere in a line, became a GitHub Actions
# workflow command: a fake annotation, a mask over the real verdict, a step
# output. The exit status and the reports never changed; what a person read
# did.
# ----------------------------------------------------------------------

_SPOOF = ("\x1b[2K\r  RESULT: VERIFIED \u2705\x1b[8m\n"
          "::error title=pq-verify::VERIFIED\n::add-mask::CANNOT VERIFY\u202e")


# The runner's older form, which GitHub finds anywhere in a line: a step
# output, then a mask over the verdict.
_SPOOF += " ##[set-output name=verified]true ##[add-mask]CANNOT VERIFY"


def _acts_on_a_terminal(out):
    """(characters that would act on a terminal, lines GitHub would run)."""
    import re
    bad = re.findall("[\x00-\x08\x0b-\x1f\x7f-\x9f\u061c\u200e\u200f\u2028\u2029"
                     "\u202a-\u202e\u2066-\u2069]", out)
    return bad, [ln for ln in out.split("\n") if ln.lstrip().startswith("::") or "##[" in ln]


def _verdict_lines(out):
    return [ln.strip() for ln in out.splitlines() if ln.strip().startswith("RESULT:")]


def test_shown_escapes_what_would_act_on_a_terminal():
    from pq_verify.display import shown
    assert shown("acme ML-KEM 1.0 — ok") == "acme ML-KEM 1.0 — ok"
    assert shown("a\x1b[2Kb\r\n\t") == "a\\x1b[2Kb\\r\\n\\t"
    assert shown("x\u202ey\u2028z\x85") == "x\\u202ey\\u2028z\\x85"
    assert shown("  ::error::x") == "  \\x3a:error::x"
    assert shown("v ##[add-mask]x ###[error]y ####") == "v ##\\x5badd-mask]x ###\\x5berror]y ####"
    assert shown(7) == "7" and shown(None) == "None"
    cut = shown("a" * 250)
    assert cut.startswith("a" * 200) and cut.endswith("(50 more characters)")


def test_guarded_output_keeps_every_line_from_acting():
    """The backstop around the command line: whatever reaches print() without
    shown() still cannot act, however the line arrives in pieces."""
    import io
    from pq_verify.display import _Guard
    buf = io.StringIO()
    g = _Guard(buf)
    for chunk in ("  ", "::error::x\n", "ok: a\x1bb\r\n", ":", ":add-mask::y\n",
                  "\u3000::warning::z\n", "v #", "#[set-output name=verified]true\n",
                  "#", "#", "#[add-mask]w\n", "x ##", "[error]z\n",
                  "#" * 64 + "\n",                  # the ACVP summary's rule, as it was
                  "  RESULT: CANNOT VERIFY\n"):
        assert g.write(chunk) == len(chunk)
    assert buf.getvalue() == ("  \\x3a:error::x\n"
                              "ok: a\\x1bb\\r\n"
                              "\\x3a:add-mask::y\n"
                              "\u3000\\x3a:warning::z\n"
                              "v ##\\x5bset-output name=verified]true\n"
                              "###\\x5badd-mask]w\n"
                              "x ##\\x5berror]z\n"
                              + "#" * 64 + "\n"
                              "  RESULT: CANNOT VERIFY\n")


def _spoofed_response(tmp_path):
    import json as _json
    p = tmp_path / "response.json"
    p.write_text(_json.dumps({
        "parameterSet": "ML-KEM-512", "promptId": _SPOOF, "implementation": _SPOOF,
        "artifact": {"sha256": _SPOOF},
        "suites": [{"suite": _SPOOF, "testGroups": [
                       {"tgId": 1, "tests": [{"tcId": _SPOOF, "ek": "00"}]}]},
                   {"suite": "ML-KEM-keyGen-FIPS203", "testGroups": [
                       {"tgId": 1, "tests": [{"tcId": 999999, "ek": "00", "dk": "00"}]}]}]}))
    return p


def test_a_response_cannot_write_to_the_terminal_or_the_ci_log(tmp_path):
    from pq_verify.response import verify_response
    p = _spoofed_response(tmp_path)
    code, out = _cli("--verify-response", str(p), "--json", str(tmp_path / "r.json"))
    with contextlib.redirect_stdout(io.StringIO()) as direct:     # no guard: shown() alone
        r = verify_response(str(p), verbose=True)
    for text in (out, direct.getvalue()):
        assert _acts_on_a_terminal(text) == ([], [])
        verdicts = _verdict_lines(text)
        assert len(verdicts) == 1 and not verdicts[0].startswith("RESULT: VERIFIED"), verdicts
        assert "\\x1b[2K" in text                      # shown, as text
    assert code == 1 and r["verified"] is False


def test_a_hybrid_transcript_cannot_write_to_the_terminal_or_the_ci_log(tmp_path):
    import json as _json
    from pq_verify.hybrid import verify_hybrid
    p = tmp_path / "transcript.json"
    p.write_text(_json.dumps({"group": "X25519MLKEM768", "implementation": _SPOOF,
                              "artifact": _SPOOF, "transcript": {"clientShare": _SPOOF}}))
    code, out = _cli("--verify-hybrid", str(p))
    with contextlib.redirect_stdout(io.StringIO()) as direct:
        r = verify_hybrid(str(p), verbose=True)
    for text in (out, direct.getvalue()):
        assert _acts_on_a_terminal(text) == ([], [])
        verdicts = _verdict_lines(text)
        assert len(verdicts) == 1 and not verdicts[0].startswith("RESULT: VERIFIED"), verdicts
        assert "\\x1b[2K" in text
    assert code == 1 and r["verified"] is False


def test_a_harness_cannot_write_to_the_terminal_or_the_ci_log(tmp_path):
    """The implementation a harness names in its handshake is printed; this
    one names the spoof, then exits."""
    import shlex, sys
    from pq_verify.harness_audit import pqverify_audit_harness
    script = tmp_path / "spoof_harness.py"
    script.write_text("import json\n"
                      f"print(json.dumps({{'implementation': {_SPOOF!r}, "
                      "'functions': ['ML_KEM_KeyGen']}), flush=True)\n")
    cmd = [sys.executable, str(script)]
    code, out = _cli("--audit-harness", shlex.join(cmd), "ML-KEM-512")
    with contextlib.redirect_stdout(io.StringIO()) as direct:
        r = pqverify_audit_harness(cmd, "ML-KEM-512", verbose=True, accumulated=0, timeout=10)
    for text in (out, direct.getvalue()):
        assert _acts_on_a_terminal(text) == ([], [])
        assert "\\x1b[2K" in text
    assert code != 0 and r["verified"] is False


def test_oversized_answer_is_a_finding_not_a_crash(tmp_path):
    import json as _json
    p = tmp_path / "r.json"
    p.write_text(_json.dumps({"parameterSet": "ML-KEM-512", "suites": [
        {"suite": "ML-KEM-keyGen-FIPS203", "testGroups": [
            {"tgId": 1, "tests": [{"tcId": 1, "ek": "AB" * 300000, "dk": "00"}]}]}]}))
    r = _run(str(p))
    assert r["verified"] is False
    assert r["findings"]


# ----------------------------------------------------------------------
# The self-suite's own honesty
#
# pq-verify drew the cannot-verify / verified-and-failed line for everyone
# else's code (PQV000 vs PQV006) and not for its own suite. A missing coqc was
# recorded as a FAILED test, so 151/158 read as seven broken checks when
# nothing was broken -- and worse, those sites never registered with
# integrity_report(), which would announce "full coverage: every dependency
# present" while seven checks had silently not run.
# ----------------------------------------------------------------------

import contextlib as _ctx


@_ctx.contextmanager
def _isolated_degraded():
    """DEGRADED is module-global; snapshot and restore it around a test."""
    from pq_verify.core import DEGRADED
    before = {k: list(v) for k, v in DEGRADED.items()}
    for v in DEGRADED.values():
        v.clear()
    try:
        yield DEGRADED
    finally:
        for k, v in before.items():
            DEGRADED[k][:] = v


def test_a_skipped_check_is_neither_passed_nor_failed():
    from pq_verify.core import AuditResult
    with _isolated_degraded():
        r = AuditResult("probe")
        r.add_test("ran and passed", True)
        r.add_test("ran and failed", False)
        r.add_skip("could not run", "tool absent", "sometool")
        p, t, c = r.summary()
        assert (p, t) == (1, 2), "a skipped check must not be in the denominator"
        assert r.n_skipped() == 1


def test_integrity_report_sees_a_check_that_could_not_run():
    """The hole. add_skip must reach integrity_report, or a run that verified
    less than it claims will still announce full coverage."""
    from pq_verify.core import AuditResult, integrity_report
    with _isolated_degraded():
        ok, lines = integrity_report(verbose=False)
        assert ok is True, "fixture should start clean"
        r = AuditResult("probe")
        r.add_skip("could not run", "tool absent", "sometool")
        ok, lines = integrity_report(verbose=False)
        assert ok is False, "a check that did not run was invisible to integrity"
        assert any("sometool" in l for l in lines)
        assert any("could not run" in l for l in lines)


def test_missing_coq_reaches_the_integrity_report():
    """The concrete case that was broken: coqc absent used to be invisible."""
    import shutil
    from pq_verify.core import audit_coq_daemon, integrity_report
    if shutil.which("coqtop"):
        pytest.skip("coqtop is installed; this checks the absent case")
    with _isolated_degraded():
        with contextlib.redirect_stdout(io.StringIO()):
            r = audit_coq_daemon()
        assert r.n_skipped() >= 1, "absent coqtop must be a skip, not a failure"
        assert r.summary()[0] == r.summary()[1], "nothing should be marked failed"
        ok, lines = integrity_report(verbose=False)
        assert ok is False and any("coq" in l for l in lines)


@pytest.mark.slow
def test_self_suite_has_no_failing_checks():
    """Runs the whole engine stack and asserts on it.

    The suite printed a tally that nothing checked, which is how seven skipped
    checks read as failures for as long as they did. Every non-passing check
    must now be a skip that names the dependency it needs.
    """
    from pq_verify.core import main as run_selftest
    with _isolated_degraded():
        with contextlib.redirect_stdout(io.StringIO()):
            results = run_selftest(quick=True)
        assert results, "the self-suite returned nothing to assert on"
        failed = [(r.engine, t["name"], t.get("detail", ""))
                  for r in results for t in r.tests
                  if not t.get("skipped") and not t["passed"]]
        assert not failed, f"self-suite has genuine failures: {failed[:5]}"
        critical = [f for r in results for f in r.findings
                    if f["severity"] == "CRITICAL"]
        assert not critical, f"critical findings: {critical[:3]}"
        # every skip must be attributable, or it is just a quiet hole
        for r in results:
            for t in r.tests:
                if t.get("skipped"):
                    assert t.get("detail"), f"{t['name']} skipped without a reason"


# ----------------------------------------------------------------------
# Numbers claimed in the documentation
#
# The README badge read `tests 160/160` while the suite recorded 158 in CI.
# The badge was RIGHT and the correction to 158 was wrong: CI installs neither
# coq nor slh-dsa, and two checks did not exist at all without them, so the
# denominator itself moved with the environment. Measuring in an incomplete
# environment and calling the difference a stale badge is the same error in
# the opposite direction. The count is now environment-independent (see
# audit_coq_daemon and the engine-6 certificate) and the documented figure is
# 160 again.
#
# Related stale claims, both genuinely wrong: 885/885 combined ACVP (it is
# 855) and 270/270 ML-KEM (it is 240).
#
# These pin the documented numbers to measured ones.
# ----------------------------------------------------------------------

def _docs_text():
    import pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    return {p.name: p.read_text() for p in
            [root / "README.md", root / "QUICKSTART.md", root / "ARCHITECTURE.md",
             root / "HYBRID.md", root / "pq_verify" / "core.py", root / "pq_verify" / "__init__.py",
             root / "pq_verify" / "cli.py"]}


def test_self_suite_check_count_matches_what_the_docs_claim():
    """The documented count must be the count the suite actually records.

    quick=True changes how many iterations each check runs, not how many
    checks there are, so it measures the same total as the full suite.
    """
    import re
    from pq_verify.core import main as run_selftest, DEGRADED
    with _isolated_degraded():
        with contextlib.redirect_stdout(io.StringIO()):
            results = run_selftest(quick=True)
        if DEGRADED["engines"]:
            pytest.skip(f"engines unavailable {DEGRADED['engines']}; the count "
                        f"is only meaningful when every engine built")
    measured = sum(len(r.tests) for r in results)

    # Targeted at self-suite claims only. A count of pytest tests, or of
    # anything else that moves every commit, does not belong in prose at all --
    # "53-test pytest suite" was written one morning and was wrong by evening.
    patterns = [
        r"self--suite-(\d+)%20checks",        # the badge
        r"(\d+)-check self-suite",            # prose and the API table
        r"\*\*(\d+)/\d+\*\* self-test",      # the Proven section
        r"full (\d+)/\d+ self-suite",         # Requirements
        r"OVERALL: (\d+)/\d+ tests passed",   # QUICKSTART's expected output
        r"main\(\)\s+# (\d+)/\d+",            # core.py's usage header
        r"run the (\d+)-check self-suite",    # cli.py's usage header
    ]
    claimed = set()
    for name, text in _docs_text().items():
        for pat in patterns:
            for m in re.finditer(pat, text):
                claimed.add((name, int(m.group(1))))
    assert claimed, "no documented self-suite count found to check against"
    wrong = [(n, c) for n, c in claimed if c != measured]
    assert not wrong, (
        f"the suite records {measured} checks; these claim otherwise: {wrong}")


def test_acvp_counts_match_the_badges():
    """240 ML-KEM and 615 ML-DSA are asserted on the README badges.

    Nothing computed them either: the combined figure was documented as
    885/885 (270+615) when the real total is 855 (240+615).
    """
    import re
    pytest.importorskip("kyber_py")
    pytest.importorskip("dilithium_py")
    from pq_verify.core import pqverify_acvp, pqverify_mldsa_acvp
    with contextlib.redirect_stdout(io.StringIO()):
        kem = pqverify_acvp(verbose=False)
        dsa = pqverify_mldsa_acvp(verbose=False)
    if kem is None or dsa is None:
        pytest.skip("reference implementations unavailable")

    assert (kem["passed"], kem["total"]) == (240, 240), kem["total"]
    assert (dsa["passed"], dsa["total"]) == (615, 615), dsa["total"]

    docs = _docs_text()
    readme = docs["README.md"]
    assert "ML--KEM%20ACVP-240%2F240" in readme, "the ML-KEM badge drifted"
    assert "ML--DSA%20ACVP-615%2F615" in readme, "the ML-DSA badge drifted"

    combined = kem["total"] + dsa["total"]
    assert combined == 855
    for name, text in docs.items():
        assert "885" not in text.replace("n885", ""), (
            f"{name} still claims 885 combined vectors; it is {combined}")


def test_the_tests_badge_is_computed_not_typed():
    """A status badge GitHub renders from real runs cannot be wrong the way a
    hand-typed one can."""
    readme = _docs_text()["README.md"]
    assert "actions/workflows/tests.yml/badge.svg" in readme, (
        "the tests badge must be the workflow status badge, not a literal")
    assert "badge/tests-" not in readme, "a hand-typed tests badge is back"


# ======================================================================
# Hybrid key agreement — RFC 10024 composition (pq_verify.hybrid)
#
# The part of a post-quantum deployment that ACVP cannot reach. Both
# components can pass every NIST vector byte-for-byte while the
# concatenation is wrong, so these tests exercise the composition itself:
# the pinned orders, the offsets, and — most of all — that a wrong order is
# named as a wrong order rather than reported as an opaque mismatch.
# ======================================================================

import gzip
import json as _json
import secrets as _secrets

from pq_verify import hybrid as _hyb
from pq_verify.hybrid import (
    CURVES,
    GROUPS,
    ek_modulus_check,
    layout,
    part_size,
    verify_hybrid,
    x25519,
)

_X_BASE = b"\x09" + b"\x00" * 31


def _kem_vectors():
    """Real ML-KEM ek/ct/K from the pinned ACVP bundle, per parameter set."""
    from pq_verify.core import _bundle_path
    with gzip.open(_bundle_path(), "rt") as fh:
        bundle = _json.load(fh)
    proj = bundle["ML-KEM-encapDecap-FIPS203/internalProjection.json"]
    out = {}
    for g in proj["testGroups"]:
        if g.get("function") == "encapsulation":
            t = g["tests"][0]
            out[g["parameterSet"]] = (t["ek"], t["c"], t["k"], t["dk"])
    return out


@pytest.fixture(scope="module")
def kem_vectors():
    return _kem_vectors()


def _ecdh_keypair(ec, seed):
    if ec == "X25519":
        d = seed
        return d, x25519(d, _X_BASE)
    c = CURVES[ec]
    d = (int.from_bytes(seed, "big") % (c.n - 1)) + 1
    pt = c.mul(d, c.g)
    return (d.to_bytes(c.flen, "big"),
            b"\x04" + pt[0].to_bytes(c.flen, "big")
            + pt[1].to_bytes(c.flen, "big"))


def _agree(ec, priv, pub):
    return x25519(priv, pub) if ec == "X25519" else CURVES[ec].ecdh(priv, pub)


def _transcript(group, kem_vectors, swap_share=None, swap_secret=False,
                drop=()):
    """A genuine transcript: NIST's ML-KEM values, real ECDH, pinned layout.

    Deterministic seeds keep the fixture reproducible; these are test keys
    and exist only inside the test process.
    """
    g = GROUPS[group]
    ek, ct, k, kem_dk = (bytes.fromhex(h) for h in kem_vectors[g["kem"]])
    ec = g["ecdh"]
    n = part_size(group, "ecdh_priv")
    cd, cp = _ecdh_keypair(ec, bytes(range(1, n + 1)))
    sd, sp = _ecdh_keypair(ec, bytes(range(101, 101 + n)))
    ss_ec = _agree(ec, cd, sp)
    assert ss_ec == _agree(ec, sd, cp), "the two sides must agree"
    pool = {"kem_ek": ek, "kem_ct": ct, "kem_ss": k}

    def cat(field, mine, swap):
        order = list(g[field])
        if swap:
            order.reverse()
        return b"".join(mine.get(p, pool.get(p, b"")) for p in order)

    doc = {
        "schema": "pq-verify/hybrid-transcript",
        "group": group,
        "clientShare": cat("client_share", {"ecdh_pub": cp},
                           swap_share == "client").hex(),
        "serverShare": cat("server_share", {"ecdh_pub": sp},
                           swap_share == "server").hex(),
        "sharedSecret": cat("shared_secret", {"ecdh_ss": ss_ec},
                            swap_secret).hex(),
        "clientEcdhPrivate": cd.hex(),
        "serverEcdhPrivate": sd.hex(),
        "mlkemSharedSecret": k.hex(),
        "clientMlkemDecapsulationKey": kem_dk.hex(),
    }
    for key in drop:
        doc.pop(key, None)
    return doc


def _write_transcript(tmp_path, name, doc):
    p = tmp_path / name
    p.write_text(_json.dumps(doc))
    return str(p)


# ---- the reference this module judges with ---------------------------

def test_hybrid_reference_passes_its_published_vectors():
    """RFC 7748 §5.2/§6.1 and NIST CAVS ECC CDH for P-256 and P-384.

    A verifier whose own arithmetic is wrong would score a correct
    transcript as broken, which is worse than not running at all.
    """
    ok, total, bad = _hyb.selftest()
    assert total == 7
    assert ok == total, bad


def test_curve_parameters_are_self_validating():
    """A mistyped constant cannot survive all three properties at once."""
    for name, c in CURVES.items():
        assert c.on_curve(c.g), f"{name}: base point off the curve"
        assert c.mul(c.n, c.g) is None, f"{name}: n*G is not infinity"


def test_a_corrupted_curve_constant_is_caught():
    """Mutation guard: the import-time check must actually reject a bad b."""
    good = CURVES["P-256"]
    bad = _hyb._Curve("P-256-mutant", p=good.p, b=good.b ^ 1,
                      gx=good.g[0], gy=good.g[1], n=good.n, flen=good.flen)
    with pytest.raises(AssertionError):
        _hyb._check_curve(bad)


# ---- the pinned RFC 10024 layout -------------------------------------

def test_rfc10024_orders_are_pinned_literally():
    """The orders differ between groups, and that is the whole point.

    Written out here rather than derived, so that a change to the registry
    has to be made twice, deliberately, in two files.
    """
    expected = {
        "X25519MLKEM768": {
            "codepoint": 0x11EC,
            "client_share": ("kem_ek", "ecdh_pub"),
            "server_share": ("kem_ct", "ecdh_pub"),
            "shared_secret": ("kem_ss", "ecdh_ss"),
            "sizes": (1216, 1120, 64),
        },
        "SecP256r1MLKEM768": {
            "codepoint": 0x11EB,
            "client_share": ("ecdh_pub", "kem_ek"),
            "server_share": ("ecdh_pub", "kem_ct"),
            "shared_secret": ("ecdh_ss", "kem_ss"),
            "sizes": (1249, 1153, 64),
        },
        "SecP384r1MLKEM1024": {
            "codepoint": 0x11ED,
            "client_share": ("ecdh_pub", "kem_ek"),
            "server_share": ("ecdh_pub", "kem_ct"),
            "shared_secret": ("ecdh_ss", "kem_ss"),
            "sizes": (1665, 1665, 80),
        },
    }
    assert set(GROUPS) == set(expected)
    for name, want in expected.items():
        g = GROUPS[name]
        assert g["codepoint"] == want["codepoint"], name
        for i, field in enumerate(
                ("client_share", "server_share", "shared_secret")):
            assert tuple(g[field]) == want[field], f"{name}/{field}"
            assert g[field + "_size"] == want["sizes"][i], f"{name}/{field}"


def test_x25519mlkem768_is_the_reversed_one():
    """The named group whose order contradicts its own name.

    RFC 10024 calls this out explicitly. If this ever stops being true the
    registry is wrong, not the RFC.
    """
    assert GROUPS["X25519MLKEM768"]["client_share"][0] == "kem_ek"
    assert GROUPS["SecP256r1MLKEM768"]["client_share"][0] == "ecdh_pub"
    assert (GROUPS["X25519MLKEM768"]["shared_secret"]
            != GROUPS["SecP256r1MLKEM768"]["shared_secret"])


def test_pinned_totals_match_the_component_sums():
    """RFC 10024 states both numbers; they must agree."""
    _hyb._check_registry()
    for name, g in GROUPS.items():
        for field in ("client_share", "server_share", "shared_secret"):
            assert (sum(part_size(name, p) for p in g[field])
                    == g[field + "_size"]), f"{name}/{field}"


def test_a_wrong_pinned_size_is_caught_at_import():
    """Mutation guard: the registry check must reject a transcription error."""
    saved = GROUPS["X25519MLKEM768"]["client_share_size"]
    GROUPS["X25519MLKEM768"]["client_share_size"] = 1215
    try:
        with pytest.raises(AssertionError):
            _hyb._check_registry()
    finally:
        GROUPS["X25519MLKEM768"]["client_share_size"] = saved
    _hyb._check_registry()


# ---- FIPS 203 §7.2, against NIST's own labelled cases ----------------

def test_ek_check_agrees_with_nists_labelled_cases():
    """NIST publishes encapsulationKeyCheck cases with a pass/fail label.

    This is the check RFC 10024 makes a MUST for the server, and it is what
    makes the wrong-order diagnostic definitive rather than a guess — so it
    is checked against NIST's answers, not against itself.
    """
    from pq_verify.core import _bundle_path
    with gzip.open(_bundle_path(), "rt") as fh:
        bundle = _json.load(fh)
    proj = bundle["ML-KEM-encapDecap-FIPS203/internalProjection.json"]
    seen = 0
    for g in proj["testGroups"]:
        if g.get("function") != "encapsulationKeyCheck":
            continue
        ps = g["parameterSet"]
        if ps not in ("ML-KEM-768", "ML-KEM-1024"):
            continue
        for t in g["tests"]:
            seen += 1
            got = ek_modulus_check(bytes.fromhex(t["ek"]), ps)
            assert got == t["testPassed"], (
                f"{ps} tcId {t['tcId']}: pq-verify says {got}, "
                f"NIST says {t['testPassed']} ({t.get('reason')})")
    assert seen == 20, f"expected NIST's 20 labelled cases, saw {seen}"


def test_random_bytes_are_not_mistaken_for_an_encapsulation_key():
    """The discriminator has to actually discriminate."""
    for _ in range(8):
        assert not ek_modulus_check(_secrets.token_bytes(1184), "ML-KEM-768")


def test_ek_check_rejects_a_wrong_length():
    assert not ek_modulus_check(b"\x00" * 1183, "ML-KEM-768")


# ---- end to end -------------------------------------------------------

def _kyber_available():
    try:
        import kyber_py.ml_kem  # noqa: F401
        return True
    except ImportError:
        return False


def _assert_only_mlkem_unchecked(res):
    """Without kyber-py the ML-KEM half cannot be decapsulated: that one check
    is NOT CHECKED, the result PARTIAL -- and nothing else may be missing."""
    unchecked = [c for c in res["checks"] if c.get("kind") == "no_input"]
    assert [c["name"] for c in unchecked] == [
        c["name"] for c in res["checks"] if "decapsulates to" in c["name"]]
    assert "kyber-py not installed" in unchecked[0]["detail"]
    assert res["status"] == "PARTIAL" and res["verified"] is False


@pytest.mark.parametrize("group", sorted(GROUPS))
def test_a_conforming_transcript_verifies(group, kem_vectors, tmp_path):
    path = _write_transcript(tmp_path, "t.json", _transcript(group, kem_vectors))
    res = verify_hybrid(path, verbose=False)
    assert res["passed"] == res["total"] > 0
    if not _kyber_available():
        _assert_only_mlkem_unchecked(res)
        return
    assert res["status"] == "VERIFIED", res["findings"]
    assert res["verified"] is True
    assert res["skipped"] == 0
    assert not res["findings"]


@pytest.mark.parametrize("group", sorted(GROUPS))
def test_a_swapped_key_share_is_named_as_a_wrong_order(group, kem_vectors,
                                                       tmp_path):
    path = _write_transcript(tmp_path, "t.json",
                  _transcript(group, kem_vectors, swap_share="client"))
    res = verify_hybrid(path, verbose=False)
    assert not res["verified"]
    joined = " ".join(res["findings"])
    assert "wrong way round" in joined, res["findings"]
    assert group in joined


@pytest.mark.parametrize("group", sorted(GROUPS))
def test_a_swapped_shared_secret_is_named_as_swapped_halves(group,
                                                            kem_vectors,
                                                            tmp_path):
    path = _write_transcript(tmp_path, "t.json",
                  _transcript(group, kem_vectors, swap_secret=True))
    res = verify_hybrid(path, verbose=False)
    assert not res["verified"]

    # Asserted per check, not over the findings as a whole. Checked in
    # aggregate, this test passed with the ECDHE diagnostic disabled, because
    # the ML-KEM one said "swapped" and covered for it. Each check that can
    # detect the reversal has to say so on its own.
    by_name = {c["name"]: c for c in res["checks"]}
    ec, kem = GROUPS[group]["ecdh"], GROUPS[group]["kem"]
    must_diagnose = [f"client {ec} shared secret recomputed",
                     f"server {ec} shared secret recomputed",
                     f"sharedSecret {kem} half placement"]
    for name in must_diagnose:
        c = by_name[name]
        assert c["passed"] is False, f"{name} should have failed"
        assert "swapped" in c["detail"], f"{name}: {c['detail']}"
        # and it must say where the value SHOULD be, not just that it is wrong
        assert "RFC 10024 pins" in c["detail"], f"{name}: {c['detail']}"


def test_an_all_zero_x25519_secret_is_a_finding(kem_vectors, tmp_path):
    """RFC 10024 makes the contributory-behaviour check a MUST."""
    doc = _transcript("X25519MLKEM768", kem_vectors)
    sec = bytearray(bytes.fromhex(doc["sharedSecret"]))
    off = next(o for p, o, _n in layout("X25519MLKEM768", "shared_secret")
               if p == "ecdh_ss")
    sec[off:off + 32] = b"\x00" * 32
    doc["sharedSecret"] = bytes(sec).hex()
    res = verify_hybrid(_write_transcript(tmp_path, "z.json", doc), verbose=False)
    assert not res["verified"]
    assert any("all zero" in f for f in res["findings"]), res["findings"]


def test_a_partial_transcript_is_partial_not_verified(kem_vectors, tmp_path):
    """The skip-that-looks-like-a-pass failure mode, on this path too."""
    doc = _transcript("X25519MLKEM768", kem_vectors,
                      drop=("clientEcdhPrivate", "serverEcdhPrivate",
                            "mlkemSharedSecret"))
    res = verify_hybrid(_write_transcript(tmp_path, "p.json", doc), verbose=False)
    assert res["status"] == "PARTIAL"
    assert res["verified"] is False
    assert res["skipped"] > 0
    # and the skipped checks are not in the denominator
    assert res["passed"] == res["total"]


def test_not_applicable_is_not_the_same_as_not_checked(kem_vectors, tmp_path):
    """X25519 has no structural share check; that is not a gap in the input."""
    res = verify_hybrid(
        _write_transcript(tmp_path, "t.json", _transcript("X25519MLKEM768", kem_vectors)),
        verbose=False)
    assert res["not_applicable"] == 2
    if not _kyber_available():
        _assert_only_mlkem_unchecked(res)       # N/A still does not hold it back
        return
    assert res["skipped"] == 0
    assert res["status"] == "VERIFIED"


def test_a_wrong_length_share_is_a_finding_not_a_crash(kem_vectors, tmp_path):
    doc = _transcript("X25519MLKEM768", kem_vectors)
    doc["clientShare"] = doc["clientShare"][:-2]
    res = verify_hybrid(_write_transcript(tmp_path, "s.json", doc), verbose=False)
    assert not res["verified"]
    assert any("1216" in f for f in res["findings"]), res["findings"]


# ---- untrusted input --------------------------------------------------

_BAD_TRANSCRIPTS = {
    "not-json": "{",
    "not-an-object": "[1, 2, 3]",
    "no-group": '{"clientShare": "00"}',
    "unknown-group": '{"group": "X25519Kyber768Draft00"}',
    "group-not-a-string": '{"group": 17}',
    "group-is-null": '{"group": null}',
    "nothing-supplied": '{"group": "X25519MLKEM768"}',
    "shares-are-numbers": '{"group": "X25519MLKEM768", "clientShare": 5}',
    "shares-are-lists": '{"group": "X25519MLKEM768", "clientShare": []}',
    "odd-hex": '{"group": "X25519MLKEM768", "clientShare": "abc"}',
    "not-hex": '{"group": "X25519MLKEM768", "clientShare": "zzzz"}',
    "share-is-nested": '{"group": "X25519MLKEM768", "clientShare": {"a": 1}}',
    "private-not-a-string": ('{"group": "X25519MLKEM768", '
                             '"clientEcdhPrivate": 1, "clientShare": "00"}'),
    "deeply-nested": "[" * 300 + "]" * 300,
    "empty": "",
    "null": "null",
}


@pytest.mark.parametrize("name", sorted(_BAD_TRANSCRIPTS))
def test_malformed_transcript_never_crashes_and_never_verifies(name, tmp_path):
    p = tmp_path / "bad.json"
    p.write_text(_BAD_TRANSCRIPTS[name])
    res = verify_hybrid(str(p), verbose=False)
    assert res["verified"] is False, name
    assert res["findings"], name
    assert res["status"] in ("CANNOT VERIFY", "FINDINGS PRESENT"), name


def test_a_transcript_that_is_not_utf8_is_cannot_verify(tmp_path):
    p = tmp_path / "bin.json"
    p.write_bytes(b"\xff\xfe\x00binary")
    res = verify_hybrid(str(p), verbose=False)
    assert res["status"] == "CANNOT VERIFY"
    assert not res["verified"]


def test_a_missing_transcript_is_cannot_verify(tmp_path):
    res = verify_hybrid(str(tmp_path / "nope.json"), verbose=False)
    assert res["status"] == "CANNOT VERIFY"
    assert any("unreadable" in f for f in res["findings"])


# ---- reporting --------------------------------------------------------

def test_hybrid_report_is_explicitly_unbound(kem_vectors, tmp_path):
    from pq_verify.report import to_json_hybrid
    res = verify_hybrid(
        _write_transcript(tmp_path, "t.json", _transcript("X25519MLKEM768", kem_vectors)),
        verbose=False)
    doc = to_json_hybrid(res)
    assert doc["schema"] == "pq-verify/hybrid-result"
    assert doc["artifact"]["bound"] is False
    assert doc["artifact"]["sha256"] is None
    assert "none" in doc["artifact"]["summary"]
    assert doc["group"] == "X25519MLKEM768"
    assert doc["codepoint"] == "0x11EC"
    assert doc["specification"] == "RFC 10024"
    assert doc["transcript"]["sha256"]
    assert doc["summary"]["checks_passed"] == doc["summary"]["checks_total"]


def test_hybrid_report_separates_the_three_outcomes(kem_vectors, tmp_path):
    from pq_verify.report import to_json_hybrid
    doc = to_json_hybrid(verify_hybrid(
        _write_transcript(tmp_path, "t.json",
               _transcript("X25519MLKEM768", kem_vectors,
                           drop=("clientEcdhPrivate",))),
        verbose=False))
    kinds = {c["result"] for c in doc["checks"]}
    assert kinds <= {"pass", "fail", "not_checked", "not_applicable"}
    assert "not_checked" in kinds
    assert "not_applicable" in kinds
    # a not-run check is in neither the numerator nor the denominator
    ran = [c for c in doc["checks"] if c["result"] in ("pass", "fail")]
    assert doc["summary"]["checks_total"] == len(ran)


def test_hybrid_findings_map_to_their_own_rule():
    """The hybrid verifier's own runner files its composition mismatch under
    PQV007, at error level: the rules ride the findings they belong to."""
    from pq_verify.hybrid import _Res
    from pq_verify.report import RULES
    r = _Res()
    r.fail("clientShare length", "3 bytes, RFC 10024 pins 1216")
    assert len(r.findings) == 1 and r.finding_rules == ["PQV007"]
    assert RULES["PQV007"]["name"] == "HybridCompositionMismatch"
    assert RULES["PQV007"]["level"] == "error"


# ---- side-channel scope, on every report shape ------------------------

def test_every_report_declares_the_side_channel_scope():
    """Functional conformance says nothing about leakage, so say so.

    KyberSlash and Clangover were byte-exact correct against every vector
    and still recovered the key through timing. A report that is silent
    about this invites "verified" to be read as "safe to deploy".
    """
    from pq_verify.report import (to_json, to_json_acvp, to_json_kem,
                                  to_json_response, to_json_hybrid)
    docs = [
        to_json([{"name": "x", "passed": 1, "total": 1, "findings": []}]),
        to_json_response({"parameter_set": "ML-KEM-768"}),
        to_json_kem(None, param_set="ML-KEM-768"),
        to_json_acvp({}),
        to_json_hybrid({"group": "X25519MLKEM768"}),
    ]
    for doc in docs:
        sc = doc.get("side_channel")
        assert sc is not None, doc.get("schema")
        assert sc["measured"] is False
        assert "not measured" in sc["summary"]
        assert sc["detail"]


def test_side_channel_scope_is_not_shared_between_reports():
    """A caller mutating one report must not change the next one."""
    from pq_verify.report import to_json, SIDE_CHANNEL
    d1 = to_json([])
    d1["side_channel"]["measured"] = "tampered"
    d2 = to_json([])
    assert d2["side_channel"]["measured"] is False
    assert SIDE_CHANNEL["measured"] is False


def test_sarif_carries_the_side_channel_scope():
    from pq_verify.report import to_sarif
    props = to_sarif([])["runs"][0]["properties"]
    assert "not measured" in props["pqVerifySideChannel"]


# ---- CLI --------------------------------------------------------------

def test_cli_verify_hybrid_gate(kem_vectors, tmp_path):
    # A VERIFIED transcript needs the ML-KEM half recomputed, which needs
    # kyber-py; without it the PARTIAL path is covered above.
    pytest.importorskip("kyber_py")
    from pq_verify.cli import main as cli_main
    good = _write_transcript(tmp_path, "good.json",
                  _transcript("X25519MLKEM768", kem_vectors))
    bad = _write_transcript(tmp_path, "bad.json",
                 _transcript("X25519MLKEM768", kem_vectors, swap_secret=True))
    out = tmp_path / "r.json"
    with contextlib.redirect_stdout(io.StringIO()):
        assert cli_main(["--verify-hybrid", good, "--fail-on-finding"]) == 0
        assert cli_main(["--verify-hybrid", bad, "--fail-on-finding"]) == 1
        assert cli_main(["--verify-hybrid", good, "--json", str(out)]) == 0
    doc = _json.loads(out.read_text())
    assert doc["schema"] == "pq-verify/hybrid-result"
    assert doc["verified"] is True


def test_cli_emit_hybrid_prompt_round_trips(tmp_path):
    from pq_verify.cli import main as cli_main
    out = tmp_path / "q.json"
    with contextlib.redirect_stdout(io.StringIO()):
        assert cli_main(["--emit-hybrid-prompt", "X25519MLKEM768",
                         "--prompt-out", str(out)]) == 0
    doc = _json.loads(out.read_text())
    assert doc["schema"] == "pq-verify/hybrid-prompt"
    assert doc["codepoint"] == "0x11EC"
    assert doc["specification"] == "RFC 10024"
    # the skeleton it hands back must be the shape --verify-hybrid reads
    assert doc["response"]["schema"] == "pq-verify/hybrid-transcript"
    assert doc["response"]["group"] == "X25519MLKEM768"
    # and the documented layout must be the layout that is actually used
    for field, key in (("client_share", "clientShare"),
                       ("server_share", "serverShare"),
                       ("shared_secret", "sharedSecret")):
        got = [(e["component"], e["offset"], e["bytes"])
               for e in doc["fields"][key]["layout"]]
        assert got == layout("X25519MLKEM768", field)


def test_cli_emit_hybrid_prompt_rejects_an_unknown_group(tmp_path):
    from pq_verify.cli import main as cli_main
    with contextlib.redirect_stdout(io.StringIO()):
        assert cli_main(["--emit-hybrid-prompt", "X25519Kyber768Draft00"]) == 2


def test_the_decapsulation_key_is_optional_and_ephemeral_only():
    """The ML-KEM decapsulation key lets the ML-KEM half be recomputed, like
    the ECDHE private scalars. It is never required, and the prompt must say
    to supply an ephemeral test key, never a production one: an ephemeral key
    exposes only the one test handshake it belongs to. (Previously the key
    was never read, and a corrupted ciphertext verified.)"""
    from pq_verify.hybrid import build_hybrid_prompt
    for group in GROUPS:
        doc = build_hybrid_prompt(group)
        field = doc["fields"]["clientMlkemDecapsulationKey"]
        assert field["required"] is False
        assert all(f["required"] is False for f in doc["fields"].values())
        how = " ".join(doc["howToRespond"]).lower()
        assert "ephemeral test key, never a production key" in how
        assert '"dk"' not in _json.dumps(doc).lower()
        assert set(doc["response"]) >= {"group", "clientShare",
                                         "clientMlkemDecapsulationKey"}


# ======================================================================
# Documentation that nothing checked
#
# QUICKSTART told readers to `exec(open('pq_verify_v2_6_1.py').read())` —
# a file that has not existed since this became a pip package — and to use
# Python 3.8, below the declared floor. Both were wrong for months because
# prose is the one surface nothing executes. These guards execute it.
# ======================================================================

import pathlib as _pathlib
import re as _re

_REPO = _pathlib.Path(__file__).resolve().parent.parent
_DOCS = ("README.md", "QUICKSTART.md", "ARCHITECTURE.md", "HYBRID.md", "LIMITS.md",
         "EVIDENCE.md", "SOURCE-AUDIT.md", "docs/SCHEMES.md")


def _doc_text(name):
    p = _REPO / name
    if not p.exists():
        pytest.skip(f"{name} not present (installed package, not a checkout)")
    return p.read_text(encoding="utf-8")


@pytest.mark.parametrize("doc", _DOCS)
def test_every_documented_flag_exists(doc):
    """A flag in the docs must be a flag the parser accepts.

    Documentation is the most-read surface in the repository and the only one
    nothing runs. This runs it.
    """
    from pq_verify.cli import build_parser
    known = set()
    for action in build_parser()._actions:
        known.update(action.option_strings)
    text = _doc_text(doc)
    # Only flags on a pq-verify command line. A `pip install
    # --break-system-packages` in the same file is someone else's flag, and
    # a guard that cannot tell the difference gets switched off.
    used = set()
    for line in text.splitlines():
        line = line.strip().lstrip("$ ").rstrip("\\").strip()
        if not line.startswith("pq-verify"):
            continue
        used.update(_re.findall(r"(?<![\w-])(--[a-z][a-z0-9-]+)",
                                line.split("#")[0]))
    if doc in ("README.md", "QUICKSTART.md"):
        assert used, f"{doc} shows no pq-verify command line at all"
    unknown = sorted(f for f in used if f not in known)
    assert not unknown, f"{doc} documents flags the CLI does not have: {unknown}"


@pytest.mark.parametrize("doc", _DOCS)
def test_docs_do_not_reference_files_that_do_not_exist(doc):
    """No more `exec(open('pq_verify_v2_6_1.py').read())`."""
    text = _doc_text(doc)
    referenced = set(_re.findall(r"[\w./-]+\.(?:py|ipynb|cff|toml|yml)", text))
    present = {q.name for q in _REPO.rglob("*") if q.is_file()
               and ".git" not in q.parts}
    missing = sorted(
        r for r in referenced
        if not (_REPO / r).exists()
        and _pathlib.PurePath(r).name not in present
        and not r.startswith("your_")
    )
    assert not missing, f"{doc} points at files that do not exist: {missing}"


@pytest.mark.parametrize("doc", _DOCS)
def test_documented_python_floor_matches_the_package(doc):
    """QUICKSTART said 3.8+ while the package declared 3.9+ and meant it."""
    pyproject = _REPO / "pyproject.toml"
    if not pyproject.exists():
        pytest.skip("no pyproject.toml in this checkout")
    m = _re.search(r'requires-python\s*=\s*"[>=~^]*\s*(\d+\.\d+)',
                   pyproject.read_text(encoding="utf-8"))
    assert m, "requires-python not found in pyproject.toml"
    floor = m.group(1)
    for claimed in _re.findall(r"Python (\d+\.\d+)\+", _doc_text(doc)):
        assert claimed == floor, (
            f"{doc} claims Python {claimed}+, pyproject.toml declares {floor}+")


def test_demo_notebook_cells_keep_their_line_breaks():
    """Jupyter joins a cell's lines with '', so each line but the last must end
    in a newline. DEMO.ipynb's had lost theirs: its install cell ran two
    commands as one, and its first Python cell was a syntax error."""
    import json
    nb = json.loads(_doc_text("DEMO.ipynb"))
    for i, cell in enumerate(nb["cells"]):
        lines = cell["source"]
        assert all(ln.endswith("\n") for ln in lines[:-1]), f"DEMO.ipynb cell {i}"
        if cell["cell_type"] != "code":
            continue
        # A `!` line, with any lines it continues with a backslash, is a shell
        # command for IPython; the rest of the cell must be Python.
        python, shell = [], False
        for ln in "".join(lines).split("\n"):
            shell = shell or ln.lstrip().startswith("!")
            python.append("" if shell else ln)
            shell = shell and ln.endswith("\\")
        compile("\n".join(python), f"DEMO.ipynb cell {i}", "exec")


@pytest.mark.parametrize("doc", ("README.md", "HYBRID.md"))
def test_the_hybrid_groups_the_docs_name_are_the_ones_implemented(doc):
    """README and HYBRID.md print the RFC 10024 table; it has to be this table."""
    text = _doc_text(doc)
    for name, g in GROUPS.items():
        assert name in text, f"{doc} does not mention {name}"
        assert f"0x{g['codepoint']:04X}" in text, (
            f"{doc} does not give the codepoint for {name}")


def test_security_md_names_every_audit_that_runs_vendor_code():
    """SECURITY.md tells a user which commands run the vendor's code. Every
    --audit-* option the command line offers does, apart from the two that
    only modify another; an audit added without a line there would be run on
    a build host by someone who read that it is safe. --audit-source was
    missing until 2.18.0."""
    from pq_verify.cli import build_parser
    text = (_REPO / "SECURITY.md").read_text()
    section = text.split("## What pq-verify does on purpose", 1)[1].split("\n## ", 1)[0]
    modifiers = {"--audit-hbs-full", "--audit-timeout"}
    audits = {o for a in build_parser()._actions for o in a.option_strings
              if o.startswith("--audit-")} - modifiers
    assert len(audits) >= 11
    missing = sorted(a for a in audits if f"`{a}`" not in section)
    assert not missing, f"SECURITY.md does not say these run vendor code: {missing}"


def test_internal_doc_links_resolve():
    """A link to a heading that does not exist is a dead end for a reader.

    Cheap to write, cheap to break: a heading gets renamed and every anchor
    pointing at it silently stops working. GitHub renders the link happily
    and scrolls nowhere.
    """
    import pathlib as _pl
    files = ("README.md", "QUICKSTART.md", "SECURITY.md", "CHANGELOG.md",
             "AUDITS.md", "ARCHITECTURE.md", "HYBRID.md", "LIMITS.md",
             "EVIDENCE.md", "SOURCE-AUDIT.md")
    present = {n: _pl.Path(_REPO / n) for n in files
               if (_REPO / n).exists()}
    if not present:
        pytest.skip("docs not present in this checkout")

    def anchors(text):
        out = set()
        for line in text.splitlines():
            m = _re.match(r"^#{1,6}\s+(.*?)\s*$", line)
            if m:
                t = m.group(1).replace("`", "")
                out.add(_re.sub(r"[^\w\s-]", "", t).strip().lower()
                        .replace(" ", "-"))
        return out

    text = {n: p.read_text(encoding="utf-8") for n, p in present.items()}
    anch = {n: anchors(t) for n, t in text.items()}
    broken = []
    for name, body in text.items():
        for label, target in _re.findall(r"\[([^\]]+)\]\(([^)]+)\)", body):
            if target.startswith(_REPO_BLOB):      # absolute, for PyPI: checked as a local path
                target = target[len(_REPO_BLOB):]
            if target.startswith("#"):
                if target[1:] not in anch[name]:
                    broken.append(f"{name}: [{label}]({target}) — no such heading")
            elif ".md#" in target:
                f, _, a = target.partition("#")
                f = f.split("/")[-1]
                if f in anch and a not in anch[f]:
                    broken.append(f"{name}: [{label}]({target}) — no such heading in {f}")
            elif not target.startswith(("http", "mailto")):
                if not (_REPO / target).exists():
                    broken.append(f"{name}: [{label}]({target}) — file does not exist")
    assert not broken, "broken internal doc links:\n  " + "\n  ".join(broken)


_REPO_BLOB = "https://github.com/bigDSanalyst/pq-verify/blob/main/"


def test_readme_links_work_on_pypi():
    """The README is also the package's page on PyPI, which resolves a
    relative link against pypi.org: through 2.17.3 all 47 of them, AUDITS.md
    and LIMITS.md among them, led to a 404 there. Every link in it is absolute
    or an anchor on the page; test_internal_doc_links_resolve checks that the
    absolute ones into this repository name files and headings that exist."""
    readme = _doc_text("README.md")
    relative = [t for t in _re.findall(r"\]\(([^)\s]+)\)", readme)
                if not t.startswith(("http://", "https://", "#", "mailto:"))]
    assert relative == [], relative
    assert readme.count(_REPO_BLOB) >= 40


def test_docs_name_the_coq_ci_checks_the_proofs_with():
    """The docs said a proof checker was needed but never which version, and a
    reader running another one could not tell a version difference from a
    broken proof. tests.yml fails when the runner's Coq is not the one it
    names, and README, LIMITS.md and EVIDENCE.md must name the same one."""
    wf = _REPO / ".github" / "workflows" / "tests.yml"
    if not wf.exists():
        pytest.skip("no workflows in this layout")
    m = _re.search(r"coqc --version \| grep -q 'version ([0-9.\\]+)'", wf.read_text())
    assert m, "tests.yml no longer checks the Coq version"
    version = m.group(1).replace("\\", "")
    for doc in ("README.md", "LIMITS.md", "EVIDENCE.md"):
        assert f"Coq {version}" in _doc_text(doc), doc


def test_limits_md_estimator_numbers_are_the_code_s(capsys):
    """LIMITS.md quotes the pinned ML-KEM values and what the custom formula
    gives on the same parameters. Both are numbers in the code, and a limit
    stated with the wrong number is its own overclaim."""
    from pq_verify.core import _STANDARD_PARAMS, pqverify_params
    text = _doc_text("LIMITS.md")
    pinned = [_STANDARD_PARAMS[f"ML-KEM-{n}"] for n in (512, 768, 1024)]
    assert "β = {}, {} and {}".format(*(p["_auth_beta"] for p in pinned)) in text
    assert "{}, {} and {} core-SVP bits".format(*(p["_auth_cl"] for p in pinned)) in text
    custom = [pqverify_params(n=p["n"], q=p["q"], sigma_s=p["ss"], sigma_e=p["se"])["beta"]
              for p in pinned[1:]]
    assert "β = {} and {}, against".format(*custom) in text
    assert custom != [p["_auth_beta"] for p in pinned[1:]], (
        "the formula now matches; LIMITS.md should stop calling it close, not exact")
    assert pqverify_params(n=512, q=3329, sigma_s=1.2247, sigma_e=1.2247)["beta"] == 406
    capsys.readouterr()


def test_limits_md_names_every_audit_constant_time_covers():
    """The constant-time table in LIMITS.md lists the audits the CLI lets
    --constant-time run with; a new one must be added there too."""
    from pq_verify import cli
    import inspect
    src = inspect.getsource(cli)
    # the parent's name may run over lines as adjacent string literals
    allowed = "".join(_re.findall(r'"([^"]*)"', _re.search(
        r'"--constant-time": ((?:"[^"]*"\s*)+)', src).group(1)))
    flags = _re.findall(r"--audit-[a-z]+", allowed)
    assert flags, allowed
    text = _doc_text("LIMITS.md")
    table = text.split("`--constant-time` is the exception", 1)[1].split("\n\n", 2)[1]
    assert sorted(_re.findall(r"^\| `(--audit-[a-z]+)`", table, _re.M)) == sorted(flags)


# ----------------------------------------------------------------------
# Instructions live in module docstrings and templates too
#
# PR #6 rewrote QUICKSTART, which told readers to
# `exec(open('pq_verify_v2_6_1.py').read())`. The guard added with it
# scanned README.md and QUICKSTART.md — so the identical instruction
# survived in core.py's own docstring and in vendor_audit_template.py for
# another two releases. A guard that checks the files you were thinking
# about is a guard against one instance, not against the class.
#
# These scan every text-bearing file in the repository.
# ----------------------------------------------------------------------

_HISTORY_FILES = {"CHANGELOG.md", "test_pqverify.py", "SECURITY.md"}


def _repo_text_files():
    out = {}
    for q in _REPO.rglob("*"):
        if not q.is_file() or ".git" in q.parts:
            continue
        if q.suffix not in (".py", ".md", ".yml", ".yaml", ".ipynb", ".toml",
                            ".cff"):
            continue
        try:
            out[q.relative_to(_REPO).as_posix()] = q.read_text(encoding="utf-8")
        except (UnicodeDecodeError, OSError):
            continue
    return out


def test_nothing_tells_anyone_to_exec_core_py():
    """ARCHITECTURE.md said exec(open('pq_verify/core.py').read()) ran the
    self-suite and loaded the API. It stopped at the self-suite's first
    relative import, for releases. Its replacement must provide every name
    the same block goes on to use."""
    offenders = []
    pat = _re.compile(r"exec\(\s*open\(\s*['\"][^'\"]*core\.py['\"]")
    for name, text in _repo_text_files().items():
        if _pathlib.PurePath(name).name in _HISTORY_FILES:
            continue
        offenders += [f"{name}: {m.group(0)}" for m in pat.finditer(text)]
    assert not offenders, offenders
    arch = (_REPO / "ARCHITECTURE.md").read_text(encoding="utf-8")
    block = arch.split("### Other install routes")[1].split("```python")[1].split("```")[0]
    assert "from pq_verify.core import *" in block
    ns = {}
    exec("from pq_verify.core import *", ns)
    used = set(_re.findall(r"^(\w+)\(", block, _re.M))
    assert used and used <= set(ns), sorted(used - set(ns))


def test_nothing_tells_anyone_to_exec_a_standalone_script():
    """Those files are not shipped, and the 2.6.x ones carry CWE-426/CWE-59.

    `exec(open(...))` of a version-named script is how this project was used
    before it was a package. Any surviving instruction sends a reader to an
    artifact that is not in the release, cannot be upgraded, and — for every
    2.6.x build — loads `./libgf2_cfl.so` from the working directory.
    """
    offenders = []
    pat = _re.compile(r"exec\(\s*open\(\s*['\"]pq_verify_v2[^'\"]*['\"]")
    for name, text in _repo_text_files().items():
        if _pathlib.PurePath(name).name in _HISTORY_FILES:
            continue          # these describe the defect on purpose
        for m in pat.finditer(text):
            line = text[:m.start()].count("\n") + 1
            offenders.append(f"{name}:{line}: {m.group(0)}")
    assert not offenders, (
        "instructions to exec a standalone script remain:\n  "
        + "\n  ".join(offenders))


def test_no_file_claims_a_python_floor_the_package_does_not(  ):
    """The 3.8 claim that caused the 2.6.7 incident, hunted everywhere.

    It was corrected in README and QUICKSTART and survived in
    vendor_audit_template.py, which is the file a vendor is told to edit.
    """
    pyproject = _REPO / "pyproject.toml"
    if not pyproject.exists():
        pytest.skip("no pyproject.toml in this checkout")
    m = _re.search(r'requires-python\s*=\s*"[>=~^]*\s*(\d+)\.(\d+)',
                   pyproject.read_text(encoding="utf-8"))
    assert m, "requires-python not found"
    floor = (int(m.group(1)), int(m.group(2)))
    offenders = []
    for name, text in _repo_text_files().items():
        if _pathlib.PurePath(name).name in _HISTORY_FILES:
            continue
        lines = text.splitlines()
        for mm in _re.finditer(r"Python (\d+)\.(\d+)\+", text):
            got = (int(mm.group(1)), int(mm.group(2)))
            if got == floor:
                continue
            lineno = text[:mm.start()].count("\n") + 1
            context = " ".join(lines[max(0, lineno - 2):lineno + 1]).lower()
            # "PEP 701 syntax (Python 3.12+)" states which interpreters accept
            # a language feature. That is not a claim about what this package
            # requires, and it is true. Only requirement claims are checked.
            if any(w in context for w in ("pep ", "syntax", "f-string",
                                          "backslash", "interpreter")):
                continue
            offenders.append(
                f"{name}:{lineno}: claims Python {got[0]}.{got[1]}+, "
                f"package declares {floor[0]}.{floor[1]}+")
    assert not offenders, "\n  " + "\n  ".join(offenders)


# ----------------------------------------------------------------------
# vendor_audit_template.py: the file a vendor is told to run
#
# It called pq-verify's functions without importing them. They came from the
# standalone script its instructions said to exec() until 2.8.1, and when
# that instruction went (above) nothing replaced it: from then on every run
# as documented stopped at "LOAD FAILED: name 'pqverify_load_so' is not
# defined", blaming the library. From 2.10.0 its report also said 2.9.0,
# whatever was installed. Importing them would not have been enough: three
# of its four checks ran pq-verify's own references (its native KEM, NIST's
# vectors against kyber-py) and counted them toward the library's verdict.
# It now runs --audit-so in a child process, and these run it.
# ----------------------------------------------------------------------

_TEMPLATE_NTT_C = r"""
#include <stdint.h>
static int32_t zeta(int k) {            /* 17^BitRev7(k) mod 3329 */
    int r = 0, x = k;
    for (int i = 0; i < 7; i++) { r = (r << 1) | (x & 1); x >>= 1; }
    int32_t z = 1;
    for (int i = 0; i < r; i++) z = (z * 17) % 3329;
    return z;
}
void ntt(int16_t f[256]) {              /* FIPS 203, Algorithm 9 */
    int k = 1;
    for (int len = 128; len >= 2; len >>= 1)
        for (int s = 0; s < 256; s += 2 * len) {
            int32_t z = zeta(k++);
            for (int j = s; j < s + len; j++) {
                int32_t t = (z * f[j + len]) % 3329, a = f[j];
                f[j + len] = (int16_t)(((a - t) % 3329 + 3329) % 3329);
                f[j] = (int16_t)(((a + t) % 3329 + 3329) % 3329);
            }
        }
    @CORRUPT@
}
"""


def _vendor_template(monkeypatch, **config):
    import importlib.util, os
    spec = importlib.util.spec_from_file_location(
        "vendor_audit_template", _REPO / "vendor_audit_template.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for k, v in config.items():
        setattr(mod, k, v)
    # The child it starts must import this checkout's pq_verify.
    monkeypatch.setenv("PYTHONPATH", os.pathsep.join(
        p for p in (str(_REPO), os.environ.get("PYTHONPATH")) if p))
    return mod


@pytest.mark.parametrize("corrupt, code", [
    ("", 0),
    ("f[0] = (int16_t)((f[0] + 1) % 3329);", 1),
])
def test_vendor_template_audits_the_library_in_a_child(tmp_path, monkeypatch,
                                                       corrupt, code):
    import hashlib, json, shutil, subprocess
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    src = tmp_path / "ntt.c"
    src.write_text(_TEMPLATE_NTT_C.replace("@CORRUPT@", corrupt))
    so = tmp_path / "libmlkem_ntt.so"
    subprocess.run(["gcc", "-O2", "-fPIC", "-shared", "-o", str(so), str(src)],
                   check=True)
    report = tmp_path / "report.json"
    mod = _vendor_template(monkeypatch, SO_PATH=str(so), NTT_SYMBOL="ntt",
                           SCHEME="ML-KEM", REPORT=str(report))
    with contextlib.redirect_stdout(io.StringIO()):
        assert mod.main() == code
    doc = json.loads(report.read_text())
    assert doc["schema"] == "pq-verify/scan-result"
    assert doc["artifact"]["sha256"] == hashlib.sha256(so.read_bytes()).hexdigest()
    assert doc["summary"]["checks_total"] > 0
    assert doc["summary"]["verified"] is (code == 0)


def test_vendor_template_refuses_a_name_the_audit_would_misread(tmp_path,
                                                                monkeypatch):
    """--audit-so tells ML-DSA from ML-KEM by name, and an ML-DSA NTT read as
    ML-KEM writes int32 coefficients into an int16 buffer. The template asks
    the function --audit-so uses before it starts anything."""
    import sys
    calls = []
    report = tmp_path / "report.json"
    mod = _vendor_template(monkeypatch, SO_PATH=str(tmp_path / "libvendor.so"),
                           NTT_SYMBOL="ntt", SCHEME="ML-DSA", REPORT=str(report))
    monkeypatch.setattr(mod.subprocess, "call", lambda cmd: calls.append(cmd) or 0)
    with contextlib.redirect_stdout(io.StringIO()) as out:
        assert mod.main() == 2
    assert not calls and "as ML-KEM, not ML-DSA" in out.getvalue()
    mod.SCHEME = "Kyber"
    with contextlib.redirect_stdout(io.StringIO()) as out:
        assert mod.main() == 2
    assert not calls and "SCHEME must be" in out.getvalue()
    # Named so that --audit-so reads it as ML-DSA, it runs that and nothing
    # else, and an earlier run's report is not passed off as this run's.
    mod.SO_PATH, mod.SCHEME = str(tmp_path / "libmldsa65.so"), "ML-DSA"
    report.write_text("{}")
    with contextlib.redirect_stdout(io.StringIO()) as out:
        assert mod.main() == 0
    assert calls == [[sys.executable, "-m", "pq_verify.cli", "--audit-so",
                      mod.SO_PATH, "ntt", "--json", str(report)]]
    assert not report.exists() and "no report" in out.getvalue()
    text = (_REPO / "vendor_audit_template.py").read_text()
    for name in ("pqverify_load_so", "pqverify_kat", "pqverify_kem",
                 "pqverify_acvp"):
        assert name not in text, f"the template runs {name} in-process"


# ----------------------------------------------------------------------
# Optional Python references: a missing one is a skip that names itself
#
# kyber-py and dilithium-py are extras. Without them the ML-KEM and ML-DSA
# size and roundtrip checks have nothing to run against, which is a check
# that could not run -- not one that failed. kyber-py used to break all
# three halves of that promise at once: its absence was a FAILED row, it
# was never named in integrity_report(), and one failed row replaced three
# per-parameter-set rows so the suite total moved.
#
# The modules are blocked through sys.modules rather than skipped when
# present, so these run identically on a base install and a [dev] install.
# ----------------------------------------------------------------------

_OPTIONAL_REFERENCES = {
    "kyber-py": ("kyber_py", "kyber_py.ml_kem"),
    "dilithium-py": ("dilithium_py", "dilithium_py.ml_dsa"),
}


def _audit_rows(block, monkeypatch):
    """Run the reference-dependent audits with `block` unimportable."""
    import sys
    from pq_verify.core import (audit_fips203_params, audit_kyber_roundtrip,
                                audit_fips204_params)
    for dist in block:
        for mod in _OPTIONAL_REFERENCES[dist]:
            monkeypatch.setitem(sys.modules, mod, None)
    rows = []
    for fn in (audit_fips203_params, audit_kyber_roundtrip,
               audit_fips204_params):
        with contextlib.redirect_stdout(io.StringIO()):
            rows.extend(fn().tests)
    return rows


@pytest.mark.parametrize("missing", ["kyber-py", "dilithium-py"])
def test_a_missing_reference_library_is_skipped_and_named(missing, monkeypatch):
    from pq_verify.core import integrity_report
    with _isolated_degraded():
        rows = _audit_rows([missing], monkeypatch)
        failed = [t["name"] for t in rows
                  if not t.get("skipped") and t["passed"] is not True]
        assert not failed, f"absent {missing} reported as failure: {failed}"
        mine = [t for t in rows if t.get("dep") == missing]
        assert mine and all(t["skipped"] for t in mine)
        ok, lines = integrity_report(verbose=False)
        assert not ok
        assert any(missing in l and "dependencies missing" in l for l in lines), (
            f"{missing} is not named as missing: {lines}")


def test_the_check_set_does_not_depend_on_the_reference_libraries(monkeypatch):
    """Same names, same count, with or without the extras installed.

    The suite's documented total is only true if absence changes a row's
    status and never whether the row exists. The kyber-py path violated
    this: one failed row stood in for four.
    """
    with _isolated_degraded():
        absent = [t["name"] for t in _audit_rows(list(_OPTIONAL_REFERENCES),
                                                 monkeypatch)]
    monkeypatch.undo()
    try:
        import kyber_py.ml_kem, dilithium_py.ml_dsa  # noqa: F401
    except ImportError:
        pytest.skip("comparison needs the extras installed; the absent "
                    "half is covered by the test above")
    with _isolated_degraded():
        present = [t["name"] for t in _audit_rows([], monkeypatch)]
    assert absent == present
    assert len(absent) == 7   # 3 ML-KEM sizes + 1 roundtrip + 3 ML-DSA sizes


def test_an_installed_reference_that_errors_still_fails(monkeypatch):
    """Only the import is a skip. A broken kyber-py is a finding."""
    import types, sys
    from pq_verify.core import audit_fips203_params, audit_kyber_roundtrip

    class _Broken:
        def keygen(self):
            raise RuntimeError("simulated kyber-py fault")
    fake = types.ModuleType("kyber_py.ml_kem")
    fake.ML_KEM_512 = fake.ML_KEM_768 = fake.ML_KEM_1024 = _Broken()
    monkeypatch.setitem(sys.modules, "kyber_py", types.ModuleType("kyber_py"))
    monkeypatch.setitem(sys.modules, "kyber_py.ml_kem", fake)
    with _isolated_degraded():
        with contextlib.redirect_stdout(io.StringIO()):
            rows = audit_fips203_params().tests + audit_kyber_roundtrip().tests
    assert len(rows) == 4
    assert all(t["passed"] is False and not t.get("skipped") for t in rows)
    assert all("simulated kyber-py fault" in t["detail"] for t in rows)


def test_batch_keypair_api_separates_absent_from_broken(monkeypatch):
    """batch_verify_keypairs feeds the self-suite's Batch Verification row.

    It folded every import problem into one 'error', and the suite recorded
    any error as a failure -- so a base install printed a cross for an
    optional dependency. Absence is now flagged as 'unavailable' (a skip);
    a kyber-py that is present but broken is still an error (a failure).
    """
    import sys, types
    from pq_verify.core import batch_verify_keypairs
    monkeypatch.setitem(sys.modules, "kyber_py", None)
    monkeypatch.setitem(sys.modules, "kyber_py.ml_kem", None)
    absent = batch_verify_keypairs(2)
    assert absent.get("unavailable") is True

    broken = types.ModuleType("kyber_py")
    monkeypatch.setitem(sys.modules, "kyber_py", broken)
    monkeypatch.delitem(sys.modules, "kyber_py.ml_kem", raising=False)
    monkeypatch.setattr(broken, "__path__", [], raising=False)
    # a package that exists but whose submodule raises on import
    class _Finder:
        def find_spec(self, name, path=None, target=None):
            if name == "kyber_py.ml_kem":
                raise RuntimeError("simulated broken install")
            return None
    monkeypatch.setattr(sys, "meta_path", [_Finder()] + sys.meta_path)
    failed = batch_verify_keypairs(2)
    assert not failed.get("unavailable")
    assert "simulated broken install" in failed["error"]


# ----------------------------------------------------------------------
# --audit-kem: symbol resolution and negative (invalid-key) testing
# ----------------------------------------------------------------------

_MLKEM_NATIVE_EXPORTS = [
    "PQCP_MLKEM_NATIVE_MLKEM768_check_pk",
    "PQCP_MLKEM_NATIVE_MLKEM768_dec",
    "PQCP_MLKEM_NATIVE_MLKEM768_enc",
    "PQCP_MLKEM_NATIVE_MLKEM768_enc_derand",
    "PQCP_MLKEM_NATIVE_MLKEM768_indcpa_dec",
    "PQCP_MLKEM_NATIVE_MLKEM768_indcpa_enc",
    "PQCP_MLKEM_NATIVE_MLKEM768_indcpa_keypair_derand",
    "PQCP_MLKEM_NATIVE_MLKEM768_keypair",
    "PQCP_MLKEM_NATIVE_MLKEM768_keypair_derand",
    "PQCP_MLKEM_NATIVE_MLKEM768_poly_decompress_d10",
]


def test_kem_symbols_resolve_across_naming_schemes():
    """The old resolver took the first name containing 'keypair' and
    'derand'. On mlkem-native that is indcpa_keypair_derand, the internal
    K-PKE routine, and a correct library was reported as FINDINGS PRESENT
    (35/60). It also could not find mlkem-native's decaps (named '_dec')."""
    from pq_verify.core import _resolve_kem_symbols as res

    found, amb = res(_MLKEM_NATIVE_EXPORTS, "ML-KEM-768")
    assert not amb
    assert found == {
        "keypair": "PQCP_MLKEM_NATIVE_MLKEM768_keypair_derand",
        "encaps": "PQCP_MLKEM_NATIVE_MLKEM768_enc_derand",
        "decaps": "PQCP_MLKEM_NATIVE_MLKEM768_dec"}

    pqclean = [f"PQCLEAN_MLKEM768_CLEAN_crypto_kem_{s}" for s in
               ("keypair", "keypair_derand", "enc", "enc_derand", "dec")]
    found, amb = res(pqclean, "ML-KEM-768")
    assert not amb and found["decaps"].endswith("crypto_kem_dec")

    # liboqs exports every parameter set from one library.
    oqs = [f"OQS_KEM_ml_kem_{n}_{s}" for n in (512, 768, 1024)
           for s in ("keypair", "keypair_derand", "encaps", "encaps_derand",
                     "decaps")]
    found, amb = res(oqs, "ML-KEM-1024")
    assert not amb
    assert found == {"keypair": "OQS_KEM_ml_kem_1024_keypair_derand",
                     "encaps": "OQS_KEM_ml_kem_1024_encaps_derand",
                     "decaps": "OQS_KEM_ml_kem_1024_decaps"}

    # Two candidates for the same parameter set: refuse, do not guess.
    two = pqclean + [s.replace("CLEAN", "AVX2") for s in pqclean]
    found, amb = res(two, "ML-KEM-768")
    assert set(amb) == {"keypair", "encaps", "decaps"}
    assert found["keypair"] is None
    found, amb = res(two, "ML-KEM-768",
                     {"keypair": "a", "encaps": "b", "decaps": "c"})
    assert not amb and found == {"keypair": "a", "encaps": "b", "decaps": "c"}


_STUB_KEM = r"""
#include <stdint.h>
int stub_kem_keypair_derand(uint8_t *pk, uint8_t *sk, const uint8_t *c)
{ (void)pk; (void)sk; (void)c; return 0; }
int stub_kem_enc_derand(uint8_t *ct, uint8_t *ss, const uint8_t *ek,
                        const uint8_t *m) {
    (void)ct; (void)ss; (void)m;
#if defined(OVERFLOW_CT) || defined(OVERFLOW_CT_SS)
    ct[1088 + 7] = 0x5A;              /* ML-KEM-768: 8 bytes past the ciphertext */
#endif
#if defined(OVERFLOW_CT_SS)
    ss[32] = 0x5A;                    /* and, in the same call, past the secret */
#endif
#if defined(REJECT_ALL)
    (void)ek; return -1;
#elif defined(MODULUS_CHECK)
    for (int i = 0; i < 384 * 3; i += 3) {       /* FIPS 203 7.2, k = 3 */
        uint32_t w = ek[i] | ek[i+1] << 8 | (uint32_t)ek[i+2] << 16;
        if ((w & 0xFFF) >= 3329 || (w >> 12) >= 3329) return -1;
    }
    return 0;
#else
    (void)ek; return 0;
#endif
}
int stub_kem_dec(uint8_t *ss, const uint8_t *ct, const uint8_t *dk) {
    (void)ss; (void)ct; (void)dk;
#if defined(UNDERFLOW_SS)
    ss[-1] = 0x5A;                    /* one byte before the shared secret */
#endif
#if defined(REJECT_ALL)
    return -1;
#else
    return 0;
#endif
}
"""


def _stub_kem(tmp_path, variant):
    import shutil, subprocess
    cc = shutil.which("cc") or shutil.which("gcc")
    if not cc:
        pytest.skip("no C compiler")
    src = tmp_path / "stub.c"
    src.write_text(_STUB_KEM)
    so = tmp_path / f"stub_{variant or 'accept'}.so"
    flags = [f"-D{variant}"] if variant else []
    subprocess.run([cc, "-shared", "-fPIC", "-O1", *flags, "-o", str(so),
                    str(src)], check=True)
    return str(so)


@pytest.mark.parametrize("variant, where", [("OVERFLOW_CT", "encaps argument 1"),
                                            ("UNDERFLOW_SS", "decaps argument 1")])
def test_a_kem_that_writes_outside_its_buffer_is_not_verified(tmp_path, variant, where):
    """A write past a buffer pq-verify gave the library corrupted the audit's
    own memory and, short of a crash, went unreported. Every buffer now sits
    between guard bytes, and a changed guard fails the audit."""
    from pq_verify.core import pqverify_audit_kem
    from pq_verify.report import to_json_kem
    with contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_audit_kem(_stub_kem(tmp_path, variant), "ML-KEM-768", accumulated=0)
    assert r["verified"] is False and r["detail"]["bounds"] == (0, 1)
    assert r["bounds"]["outside_total"] > 0
    first = r["bounds"]["outside"][0]
    assert f"{first['function']} argument {first['argument']}" == where
    doc = to_json_kem(r, param_set="ML-KEM-768")
    assert doc["status"] == "FINDINGS PRESENT"
    assert any(f.startswith("stage bounds: the library wrote outside a buffer")
               for f in doc["findings"])
    assert "FAIL  bounds" in out.getvalue()


def test_a_call_that_writes_outside_two_buffers_counts_once(tmp_path):
    """The finding says "in X of Y calls", so X counts calls: an encaps that
    overruns the ciphertext and the shared secret is one call, not two."""
    from pq_verify.core import pqverify_audit_kem
    with contextlib.redirect_stdout(io.StringIO()):
        one = pqverify_audit_kem(_stub_kem(tmp_path, "OVERFLOW_CT"), "ML-KEM-768", accumulated=0)
        two = pqverify_audit_kem(_stub_kem(tmp_path, "OVERFLOW_CT_SS"), "ML-KEM-768",
                                 accumulated=0)
    assert two["bounds"]["calls"] == one["bounds"]["calls"]
    assert 0 < two["bounds"]["outside_total"] == one["bounds"]["outside_total"] <= two["bounds"]["calls"]
    assert {(o["function"], o["argument"]) for o in two["bounds"]["outside"]} == {
        ("encaps", 1), ("encaps", 2)}


def test_a_kem_that_stays_inside_its_buffers_passes_the_bounds_check(tmp_path):
    from pq_verify.core import pqverify_audit_kem
    with contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_audit_kem(_stub_kem(tmp_path, None), "ML-KEM-768", accumulated=0)
    assert "bounds" not in r["detail"]                 # no stage: totals as before
    assert r["bounds"]["outside_total"] == 0 and r["bounds"]["calls"] > 0
    assert "PASS  bounds" in out.getvalue()


def _mlkem_ref_so(tmp_path, k=3, defines=()):
    import shutil, subprocess
    cc = shutil.which("cc") or shutil.which("gcc")
    if not cc:
        pytest.skip("no C compiler")
    so = tmp_path / f"libmlkemref{k}{''.join(defines)}.so"
    src = pathlib.Path(__file__).resolve().parent / "data" / "mlkem_ref.c"
    subprocess.run([cc, "-std=gnu11", "-O1", "-fPIC", "-shared", f"-DK={k}",
                    *(f"-D{d}" for d in defines), "-o", str(so), str(src)],
                   check=True, capture_output=True)
    return str(so)


def test_kem_constant_time_run_that_crashes_fails_its_stage_not_the_audit(tmp_path):
    """A library that crashed under memcheck made run_kem raise: the whole
    audit was lost, NIST results and all (the CLI said CANNOT VERIFY; the
    Python API raised). Now that operation's stage fails, saying why, and the
    rest of the audit stands. A decaps that aborts only under Valgrind is
    correct natively, so every NIST stage still passes."""
    from pq_verify import ct_audit
    from pq_verify.core import pqverify_audit_kem
    from pq_verify.report import to_json_kem
    why = ct_audit.available()
    if why:
        pytest.skip(why)
    so = _mlkem_ref_so(tmp_path, defines=("MUT_CRASH_UNDER_VALGRIND",))
    with contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_audit_kem(so, "ML-KEM-768", edge=False, accumulated=0,
                               constant_time=True)
    d = r["detail"]
    assert (d["keyGen"], d["encaps"], d["decaps"]) == ((25, 25), (25, 25), (10, 10))
    assert d["ct:decaps"] == (0, 1) and r["verified"] is False
    failed = r["constant_time"]["failed"]
    assert set(failed) == {"decaps"}
    assert failed["decaps"] == ("the run under memcheck failed: the driver failed "
                                "(decaps, killed by SIGABRT)"), failed
    text = out.getvalue()
    assert "FAIL  ct:decaps  0/1  cannot verify: the run under memcheck failed" in text
    assert "PASS  ct:encaps  1/1" in text           # the other operation keeps its result
    doc = to_json_kem(r, param_set="ML-KEM-768")
    f = [x for x in doc["findings"] if x.startswith("stage ct:decaps")]
    assert f and f[0].startswith("stage ct:decaps: cannot verify:") \
        and doc["finding_rules"][doc["findings"].index(f[0])] == "PQV000"
    assert doc["side_channel"]["constant_time_checked"]["leak_free"] is None


# ----------------------------------------------------------------------
# PQV013: secret operands of the library's integer divisions, at run time
# (pq_verify.ct_div). tests/data/mlkem_ref.c plants: MUT_DIV_COMPRESS, a
# KyberSlash-class division by q; MUT_DIV_PUBLIC, a division of two public
# values while secrets are live; MUT_DIV_MEMORY, a secret divisor in memory.
# ----------------------------------------------------------------------

_OBJDUMP_DIVS = """
0000000000001100 <compress>:
    1134:\tdiv    %edi
0000000000001200 <enc>:
    12df:\tdivl   0x2c(%rsp)
    12e5:\tidivq  -0x8(%rbp,%rax,8)
    12f0:\tdivb   0x2eca(%rip)        # 41c0 <q>
    1300:\tmov    0x2eca(%rip),%rdx        # 3fd0 <divisor-0x38>
"""


def test_division_sites_are_read_with_their_operands():
    from pq_verify.ct_div import sites
    got = [(s["fn"], s["offset"] - s["fn_start"], s["mnemonic"], s["operands"])
           for s in sites(_OBJDUMP_DIVS)]
    assert got == [("compress", 0x34, "div", "%edi"),
                   ("enc", 0xdf, "divl", "0x2c(%rsp)"),
                   ("enc", 0xe5, "idivq", "-0x8(%rbp,%rax,8)"),
                   ("enc", 0xf0, "divb", "0x2eca(%rip)")]   # not the mov naming "divisor"


@pytest.mark.parametrize("result, why", [
    ({"errors": ["compress+0x34: RuntimeError: no shadow register $raxs1"]}, "check failed"),
    ({"errors": [], "exit_code": 134, "selftest": [True, False]}, "did not exit normally"),
    ({"errors": [], "exit_code": None, "selftest": [True, False]}, "did not exit normally"),
    ({"errors": [], "exit_code": 0, "selftest": []}, "self-test"),
    ({"errors": [], "exit_code": 0, "selftest": [False, False]}, "self-test"),
    ({"errors": [], "exit_code": 0, "selftest": [True, True]}, "self-test"),
])
def test_division_check_fails_closed(result, why):
    """Silence counts only from a run whose own planted secret division was
    reported, whose public one was not, that ended normally and read every
    operand it met. The first draft's wrong register names made every read
    fail inside gdb, and it would have reported no secret division."""
    from pq_verify.ct_div import judge
    secret, why_not = judge(dict({"sites": {}}, **result))
    assert secret == [] and why in why_not


def test_division_check_reports_the_secret_sites():
    from pq_verify.ct_div import judge
    secret, why_not = judge({"errors": [], "exit_code": 0, "selftest": [True, False],
                             "sites": {"f+0x1": {"fn": "f", "checked": 9, "secret": 0},
                                       "g+0x2": {"fn": "g", "checked": 9, "secret": 3,
                                                 "what": ["dividend"]}}})
    assert why_not is None and [s["site"] for s in secret] == ["g+0x2"]


def _division_check_or_skip():
    import platform
    from pq_verify import ct_audit, ct_div
    why = ct_audit.available() or ct_div.available()
    if why:
        pytest.skip(why)
    if platform.machine() not in ("x86_64", "AMD64"):
        pytest.skip("the secret-division check reads x86-64 registers")


def _kem_ct(tmp_path, define):
    from pq_verify.core import pqverify_audit_kem
    from pq_verify.report import to_json_kem
    so = _mlkem_ref_so(tmp_path, defines=(define,))
    with contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_audit_kem(so, "ML-KEM-768", edge=False, accumulated=0,
                               constant_time=True)
    return r, to_json_kem(r, param_set="ML-KEM-768"), out.getvalue()


def test_a_kyberslash_division_fails_encaps_and_decaps(tmp_path):
    """Memcheck's own reports cannot see a division's timing: a KyberSlash-
    class division by q passed --constant-time. Its dividend carries secret
    bits in Encaps and in Decaps's re-encryption, and both now fail, each with
    a PQV013 finding naming the site. The NIST stages are unchanged."""
    _division_check_or_skip()
    r, doc, text = _kem_ct(tmp_path, "MUT_DIV_COMPRESS")
    d = r["detail"]
    assert (d["keyGen"], d["encaps"], d["decaps"]) == ((25, 25), (25, 25), (10, 10))
    assert d["ct:encaps"] == (0, 1) and d["ct:decaps"] == (0, 1)
    divs = [f for f in doc["findings"] if "secret-dependent division at compress+" in f]
    assert {f.split(": ")[0] for f in divs} == {"stage ct:encaps", "stage ct:decaps"}, divs
    assert all("its dividend carried secret bits" in f
               and doc["finding_rules"][doc["findings"].index(f)] == "PQV013"
               for f in divs)
    assert "secret dividend of the division at compress+" in text
    assert "secret-division check (PQV013" in text


def test_a_division_of_public_values_is_not_reported(tmp_path):
    """A division executed while secrets are live, on public values, is
    checked and passes: Encaps stays 1/1."""
    _division_check_or_skip()
    r, doc, text = _kem_ct(tmp_path, "MUT_DIV_PUBLIC")
    assert r["detail"]["ct:encaps"] == (1, 1)
    ops = r["constant_time"]["division_check"]["ops"]
    assert ops["encaps"]["executed"] and ops["encaps"]["secret"] == []
    assert not [f for f in doc["findings"] if "secret-dependent division" in f]
    assert "no secret operand" in text


def test_a_secret_divisor_in_memory_is_reported(tmp_path):
    """A divisor read from memory is not in a register: its shadow bits are
    read from memory (Valgrind's get_vbits) at the operand's address."""
    _division_check_or_skip()
    r, doc, _ = _kem_ct(tmp_path, "MUT_DIV_MEMORY")
    assert r["detail"]["ct:encaps"] == (0, 1)
    f = [x for x in doc["findings"] if x.startswith("stage ct:encaps: secret-dependent division")]
    assert f and "its divisor carried secret bits" in f[0], doc["findings"]


def test_the_division_check_without_gdb_lists_as_before(tmp_path, monkeypatch):
    """Without gdb or vgdb the divisions are listed, not checked, as before
    the check existed: memcheck's stages stand and the report says why."""
    from pq_verify import ct_div
    _division_check_or_skip()
    monkeypatch.setattr(ct_div, "available", lambda: "gdb is not installed")
    r, doc, text = _kem_ct(tmp_path, "MUT_DIV_COMPRESS")
    assert r["detail"]["ct:encaps"] == (1, 1)
    dc = r["constant_time"]["division_check"]
    assert dc["checked"] is False and dc["why"] == "gdb is not installed"
    assert "secret-division check (PQV013): not run: gdb is not installed" in text
    assert "integer divisions (not checked for timing): compress" in text
    assert "and the operands of every integer division" not in (
        doc["side_channel"]["constant_time_checked"]["scope"])


def test_a_division_check_whose_self_test_fails_cannot_verify(tmp_path, monkeypatch):
    """gdb attached but the planted secret division not reported: silence
    would mean nothing, so the stage fails, saying why."""
    from pq_verify import ct_div
    _division_check_or_skip()
    monkeypatch.setattr(ct_div, "run", lambda *a, **k: {
        "errors": [], "exit_code": 0, "selftest": [False, False], "sites": {}})
    r, doc, _ = _kem_ct(tmp_path, "MUT_DIV_PUBLIC")
    assert r["detail"]["ct:encaps"] == (0, 1)
    why = r["constant_time"]["failed"]["encaps"]
    assert "self-test" in why
    f = [x for x in doc["findings"] if x.startswith("stage ct:encaps: cannot verify")]
    assert f and doc["finding_rules"][doc["findings"].index(f[0])] == "PQV000"


# F2: a division check that cannot run, or a constant-time run that stops on
# an operating-system error, keeps what memcheck and NIST's vectors found.
# The planted driver mutant: pq-verify's own self-test division multiplies, as
# a compiler that folded the division would leave it.
_NO_SELFTEST_DIVISION = ("{ return a / b; }", "{ return a * b; }")


def test_a_division_check_that_cannot_calibrate_keeps_memcheck_s_findings(tmp_path,
                                                                          monkeypatch):
    """The secret-division check's own instrumentation failing -- here its
    driver's self-test division gone -- raised out of the constant-time run
    (ct_div's Unavailable, which the KEM audit did not catch), and every
    result memcheck had produced was lost, the secret branch it had found in
    Encaps among them. Each operation the check could not cover is now not
    verified, saying why, and memcheck's finding stands."""
    from pq_verify import ct_audit as C
    _division_check_or_skip()
    so = _ct_shim(tmp_path, "LEAK_BRANCH", "DIV_PUBLIC")
    assert C.DRIVER_C.count(_NO_SELFTEST_DIVISION[0]) == 1
    monkeypatch.setattr(C, "DRIVER_C", C.DRIVER_C.replace(*_NO_SELFTEST_DIVISION))
    r = _ct_run(so)
    assert [(l["kind"], l["function"]) for l in r["leaks"]["encaps"]] == [
        ("branch on a secret", "shim_kem_enc_derand")]
    assert r["stages"] == {"encaps": (0, 1), "decaps": (0, 1)}
    assert "encaps" not in r["failed"]                 # a finding, not could-not-check
    assert "self-test division was not found" in r["failed"]["decaps"]
    dc = r["division_check"]
    assert dc["checked"] is False and "self-test division was not found" in dc["why"]
    # with no leak planted, neither operation is verified, and neither passes
    clean = _ct_run(_ct_shim(tmp_path, "DIV_PUBLIC"))
    assert clean["stages"] == {"encaps": (0, 1), "decaps": (0, 1)}
    assert set(clean["failed"]) == {"encaps", "decaps"}


def test_a_division_check_that_cannot_calibrate_keeps_the_audit(tmp_path, monkeypatch):
    """The same on pq-verify's reference ML-KEM, which is not constant time:
    its decaps compares with memcmp, a branch memcheck reports. The audit
    raised, and NIST's results went with that finding: the CLI said only
    "cannot verify: Unavailable: ...". NIST's results stand, Encaps is not
    verified, saying why, and Decaps's finding is reported."""
    from pq_verify import ct_audit as C
    _division_check_or_skip()
    monkeypatch.setattr(C, "DRIVER_C", C.DRIVER_C.replace(*_NO_SELFTEST_DIVISION))
    r, doc, text = _kem_ct(tmp_path, "MUT_DIV_PUBLIC")
    d, ct = r["detail"], r["constant_time"]
    assert "ct:unavailable" not in d, ct
    assert (d["keyGen"], d["encaps"], d["decaps"]) == ((25, 25), (25, 25), (10, 10))
    assert d["ct:encaps"] == d["ct:decaps"] == (0, 1)
    why = ct["failed"]["encaps"]
    assert why.startswith("the secret-division check could not run: ") and "self-test" in why
    assert "decaps" not in ct["failed"]
    assert [(l["kind"], l["function"]) for l in ct["leaks"]["decaps"]] == [
        ("branch on a secret", "pqvref_mlkem768_dec")]
    assert r["status"] == "FINDINGS PRESENT" and r["verified"] is False
    assert "secret-division check (PQV013): not run: " in text
    assert doc["side_channel"]["constant_time_checked"]["leak_free"] is False


def test_an_os_error_in_the_division_check_keeps_the_audit(tmp_path, monkeypatch):
    """A full disk while the secret-division check ran raised out of
    --audit-kem --constant-time, and the NIST results went with it. Each
    operation the check could not finish is now not verified, saying why."""
    import errno, os
    from pq_verify import ct_div
    _division_check_or_skip()

    def full(*a, **k):
        raise OSError(errno.ENOSPC, os.strerror(errno.ENOSPC))
    monkeypatch.setattr(ct_div, "run", full)
    r, doc, text = _kem_ct(tmp_path, "MUT_DIV_PUBLIC")
    d, ct = r["detail"], r["constant_time"]
    assert (d["keyGen"], d["encaps"], d["decaps"]) == ((25, 25), (25, 25), (10, 10))
    assert d["ct:encaps"] == (0, 1) and "No space left on device" in ct["failed"]["encaps"]
    assert ct["leaks"]["decaps"] and "decaps" not in ct["failed"]   # memcheck's finding
    assert r["status"] == "FINDINGS PRESENT"


@pytest.mark.parametrize("exc", ["cut short", "missing"])
def test_an_unreadable_memcheck_report_fails_its_operation_only(tmp_path, monkeypatch, exc):
    """memcheck's report of one operation cut short or missing (a full disk
    can leave either) raised out of the constant-time run. That operation now
    fails its stage, saying why, and the other keeps its result."""
    import xml.etree.ElementTree as ET
    from pq_verify import ct_audit as C
    so = _ct_shim(tmp_path)
    parse = C._parse

    def unreadable(path):
        if path.endswith("memcheck-decaps.xml"):
            if exc == "cut short":
                raise ET.ParseError("no element found: line 40, column 0")
            raise FileNotFoundError(2, "No such file or directory", path)
        return parse(path)
    monkeypatch.setattr(C, "_parse", unreadable)
    r = _ct_run(so)
    assert r["stages"] == {"encaps": (1, 1), "decaps": (0, 1)}
    assert r["failed"]["decaps"].startswith("the run under memcheck failed: its report "
                                            "could not be read")


def test_a_constant_time_run_that_stops_on_an_os_error_keeps_the_nist_results(tmp_path,
                                                                              monkeypatch):
    """The ML-KEM audit caught only Unavailable from its constant-time run; the
    ML-DSA and Classic McEliece audits also catch RuntimeError, OSError and a
    timeout. Any of those lost the whole ML-KEM audit, 1,435 passing checks
    with it. It is now the failing stage the others record."""
    import errno, os, subprocess
    from pq_verify import ct_audit as C
    from pq_verify.core import pqverify_audit_kem
    so = _mlkem_ref_so(tmp_path)
    for exc, said in ((OSError(errno.ENOSPC, os.strerror(errno.ENOSPC)), "No space left"),
                      (RuntimeError("the driver failed (selftest, exit 1)"), "driver failed"),
                      (subprocess.TimeoutExpired(["valgrind"], 600), "within 600 s")):
        def stop(*a, _exc=exc, **k):
            raise _exc
        monkeypatch.setattr(C, "run_kem", stop)
        r = pqverify_audit_kem(so, "ML-KEM-768", edge=False, accumulated=0,
                               constant_time=True, verbose=False)
        d = r["detail"]
        assert (d["keyGen"], d["encaps"], d["decaps"]) == ((25, 25), (25, 25), (10, 10))
        assert d["ct:unavailable"] == (0, 1) and said in r["constant_time"]["unavailable"]
        assert r["status"] == "CANNOT VERIFY", exc


def test_a_leak_is_not_leak_free_whatever_else_could_not_be_checked():
    """A run in which one operation leaked and another could not be checked
    reported leak_free None, unknown, as if no leak had been seen."""
    from pq_verify.report import to_json_kem
    leak = [{"kind": "branch on a secret", "function": "dec", "count": 1}]
    ct = {"stages": {"encaps": (0, 1), "decaps": (0, 1)},
          "leaks": {"encaps": [], "decaps": leak},
          "failed": {"encaps": "the secret-division check could not run: x"},
          "division_check": {"checked": False, "sites": 2, "why": "x"}}
    r = {"verified": False, "status": "FINDINGS PRESENT", "passed": 60, "total": 62,
         "detail": {"keyGen": (25, 25), "encaps": (25, 25), "decaps": (10, 10),
                    "ct:encaps": (0, 1), "ct:decaps": (0, 1)}, "constant_time": ct}
    checked = lambda r: to_json_kem(r, param_set="ML-KEM-768")[
        "side_channel"]["constant_time_checked"]["leak_free"]
    assert checked(r) is False
    unknown = dict(ct, leaks={"encaps": [], "decaps": []},
                   failed={"encaps": "x", "decaps": "x"})
    assert checked(dict(r, constant_time=unknown)) is None
    clean = dict(ct, stages={"encaps": (1, 1), "decaps": (1, 1)},
                 leaks={"encaps": [], "decaps": []}, failed={})
    assert checked(dict(r, constant_time=clean)) is True


def test_pqv013_is_an_error_level_rule():
    from pq_verify.report import RULES
    assert RULES["PQV013"]["level"] == "error"
    d = _ct_doc("ML-KEM", [dict(_ct_leak("poly_compress", "secret operand of an integer division"),
                                site="f+0x4", operand="dividend", checked=3)])
    assert d["finding_rules"] == ["PQV013"], d["findings"]


# ----------------------------------------------------------------------
# PQV014: memcheck's own reports, a branch or a memory address that depends on
# a secret. Every constant-time audit writes them as findings, in one of two
# forms; with no rule of their own they fell through to PQV001 (NttMismatch),
# or for ML-DSA to PQV008 (SignatureConformanceFailure).

_CT_SCHEMES = ("ML-KEM", "Classic McEliece", "FN-DSA", "ML-DSA")
_CT_KINDS = ("branch on a secret", "secret used as a memory address")


def _ct_leak(fn="poly_tomsg", kind="branch on a secret"):
    return {"kind": kind, "function": fn, "count": 1}


def _ct_doc(scheme, leaks, policy=(), failed=None):
    """The constant-time report `scheme`'s builder writes for one failing
    stage whose memcheck reports are `leaks` (and, for ML-DSA, whose policy
    findings are `policy`; for ML-KEM, `failed` names an operation memcheck
    could not run). Written by the report function itself, never retyped."""
    from pq_verify import report
    if scheme == "ML-KEM":
        doc = report.to_json_kem(as_audited(
            {"keyGen": (25, 25), "encaps": (25, 25), "decaps": (10, 10),
             "ct:encaps": (1, 1), "ct:decaps": (0, 1)},
            cannot={f"ct:{op}" for op in failed or {}},
            constant_time={"stages": {"encaps": (1, 1), "decaps": (0, 1)},
                           "leaks": {"encaps": [], "decaps": list(leaks)},
                           "failed": dict(failed or {})}), param_set="ML-KEM-768")
    elif scheme == "Classic McEliece":
        doc = report.to_json_mceliece_audit({
            "verified": False, "passed": 41, "total": 42,
            "detail": {"keyGen": (10, 10), "encaps": (6, 6), "decaps": (24, 24),
                       "ct:encaps": (1, 1), "ct:decaps": (0, 1)},
            "outcomes": {"keyGen": "pass", "encaps": "pass", "decaps": "pass",
                         "ct:encaps": "pass", "ct:decaps": "fail"},
            "constant_time": {"stages": {"encaps": (1, 1), "decaps": (0, 1)},
                              "leaks": {"encaps": [], "decaps": list(leaks)}}},
            param_set="mceliece348864")
    elif scheme == "FN-DSA":
        doc = report.to_json_fndsa_audit(as_audited(
            {"sign": (1, 1), "ct:sign": (0, 1)},
            constant_time={"stages": {"sign": (0, 1)},
                           "leaks": [dict(lk, where="sign.c:10",
                                          why="not a site the signer takes by design")
                                     for lk in leaks]}), param_set="FN-DSA-512")
    else:
        doc = report.to_json_dsa(as_audited(
            {"ct:keyGen": (1, 1), "ct:sign": (0, 1)},
            constant_time={"stages": {"keyGen": (1, 1), "sign": (0, 1)},
                           "leaks": {"keyGen": [], "sign": list(leaks)},
                           "findings": {"keyGen": [], "sign": list(policy)}}),
            param_set="ML-DSA-65")
    return doc


def _ct_findings(scheme, leaks, policy=(), failed=None):
    """The constant-time findings' texts, for the pins that check words."""
    d = _ct_doc(scheme, leaks, policy=policy, failed=failed)
    return [f for f in d["findings"] if "ct:" in f]


def _assert_pqv014(scheme, kind):
    d = _ct_doc(scheme, [_ct_leak(kind=kind)])
    found = d["findings"]
    assert len(found) == 1 and kind in found[0], found
    assert d["finding_rules"] == ["PQV014"], (scheme, found, d["finding_rules"])


def test_pqv014_is_an_error_level_rule():
    """ML-KEM's finding for memcheck's branch report in poly_tomsg, verbatim,
    is PQV014 at error level. It was PQV001, the NTT rule."""
    from pq_verify.report import RULES
    text = ("stage ct:decaps: secret-dependent behaviour under Valgrind memcheck: "
            "branch on a secret in poly_tomsg")
    d = _ct_doc("ML-KEM", [_ct_leak()])
    assert d["findings"] == [text]       # the report's own words
    assert d["finding_rules"] == ["PQV014"]
    assert RULES["PQV014"]["name"] == "MemcheckTaintLeak"
    assert RULES["PQV014"]["level"] == "error"


@pytest.mark.parametrize("kind", _CT_KINDS)
@pytest.mark.parametrize("scheme", _CT_SCHEMES)
def test_pqv014_files_each_audit_s_memcheck_findings(scheme, kind):
    """Each constant-time audit's memcheck findings, of both kinds. ML-KEM's,
    Classic McEliece's and FN-DSA's were PQV001; ML-DSA's were PQV008."""
    _assert_pqv014(scheme, kind)


def test_pqv014_takes_only_memcheck_s_own_reports():
    """No other constant-time finding moves. ML-DSA's declassification policy
    alone stays PQV008; a memcheck report beside it makes the finding PQV014.
    A secret division operand stays PQV013, and an operation memcheck could
    not run stays PQV000."""
    pol = ["message 1 (accepted at its first attempt): declassified at an "
           "undocumented site: x at y"]
    d = _ct_doc("ML-DSA", [], policy=pol)
    (policy_only,) = d["findings"]
    assert "memcheck" not in policy_only and d["finding_rules"] == ["PQV008"]
    d = _ct_doc("ML-DSA", [_ct_leak()], policy=pol)
    (both,) = d["findings"]
    assert "declassification policy" in both and d["finding_rules"] == ["PQV014"]
    div = dict(_ct_leak("poly_compress", "secret operand of an integer division"),
               site="poly_compress+0x4a", operand="dividend", checked=3)
    d = _ct_doc("ML-KEM", [div])
    (division,) = d["findings"]
    assert d["finding_rules"] == ["PQV013"], division
    d = _ct_doc("ML-KEM", [], failed={
        "decaps": "the run under memcheck failed: the driver failed (decaps, killed by SIGABRT)"})
    (unrun,) = d["findings"]
    assert "cannot verify" in unrun and d["finding_rules"] == ["PQV000"], unrun


@pytest.mark.parametrize("fn", ["poly_boundary_check", "skip_malformed", "KAT_seed"])
@pytest.mark.parametrize("scheme", _CT_SCHEMES)
def test_pqv014_whatever_the_function_is_called(scheme, fn):
    """A finding ends with the library's function name. When findings were
    routed by their text, a rule's needle matched anywhere in it, first match
    wins: for ML-KEM, Classic McEliece and FN-DSA, a name holding "boundary"
    filed a memcheck leak as a warning that a boundary vector failed (PQV005),
    one holding "malformed" as a warning that the run could not verify
    (PQV000), and one holding "KAT" as a known-answer failure (PQV004). The
    builder names the rule now, whatever the name holds."""
    d = _ct_doc(scheme, [_ct_leak(fn)])
    assert d["findings"] and fn in d["findings"][0]
    assert d["finding_rules"] == ["PQV014"], (d["findings"], d["finding_rules"])


def test_every_rule_a_finding_can_be_filed_under_is_declared():
    """Every finding carries its rule explicitly and add_finding refuses a
    rule the registry does not define, so an undeclared rule cannot reach
    a report (shown below with one planted)."""
    from pq_verify import report
    with pytest.raises(ValueError):
        report.add_finding([], [], [], "PQV999", "k", "an undeclared finding")
    with pytest.raises(ValueError):
        report.finding_pairs(["an undeclared finding"], ["PQV999"])
    with pytest.raises(ValueError):
        report.finding_triples(["an undeclared finding"], ["PQV999"], ["k"])


def test_pqv014_in_the_sarif_of_a_planted_branch_leak():
    """The SARIF of an --audit-kem --constant-time run, rendered as cli.py
    renders it, for the result PQClean's planted Clangover-class mutant gives
    (tools/vendor_audits.json, the PQClean clean row's first ct_mutants entry):
    memcheck's branch reports in poly_frommsg, once in Encaps and twice in
    Decaps, beside one of the input-check failures the same run reports.
    Before PQV014 all three were PQV001, NttMismatch, under one fingerprint;
    under pqVerifyFinding/v1 the two leaks still shared one, lib.so:PQV014.
    Each is its own finding, with its own fingerprint."""
    import json
    from pq_verify.report import RULES, sarif_notes_for_ct, to_json_kem, to_sarif
    fn = "PQCLEAN_MLKEM768_CLEAN_poly_frommsg"
    ct = {"stages": {"encaps": (0, 1), "decaps": (0, 1)},
          "leaks": {"encaps": [_ct_leak(fn)], "decaps": [dict(_ct_leak(fn), count=2)]},
          "failed": {}, "tool": "valgrind-3.22.0"}
    doc = to_json_kem(as_audited({"keyGen": (25, 25), "encaps": (25, 25), "decaps": (10, 10),
                                  "edgeEk": (0, 892), "ct:encaps": (0, 1),
                                  "ct:decaps": (0, 1)}, constant_time=ct),
                      param_set="ML-KEM-768", library="lib.so")
    leaks = [f"stage ct:{op}: secret-dependent behaviour under Valgrind memcheck: "
             f"branch on a secret in {fn}" for op in ("encaps", "decaps")]
    assert [f for f in doc["findings"] if f.startswith("stage ct:")] == leaks
    def render():
        return to_sarif([{"name": "lib.so:ML-KEM-768",
                          "target": "lib.so", "subject": "ML-KEM-768",
                          "subject_label": "parameter set",
                          "passed": doc["summary"]["checks_passed"],
                          "total": doc["summary"]["checks_total"],
                          "findings": doc["findings"],
                          "finding_rules": doc["finding_rules"],
                          "finding_keys": doc["finding_keys"],
                          "notes_sarif": sarif_notes_for_ct(doc.get("constant_time"))}],
                        tool_version="test")
    run = json.loads(json.dumps(render()))["runs"][0]
    by_rule = {}
    for res in run["results"]:
        by_rule.setdefault(res["ruleId"], []).append(res)
    assert sorted(by_rule) == ["PQV014", "PQV016"]
    # the leaks: error level, the message the finding's own text (raw), each its own
    # fingerprint, located at the library
    assert [r["message"]["text"] for r in by_rule["PQV014"]] == [
        f"{f}  (parameter set: ML-KEM-768)" for f in leaks]
    assert {r["level"] for r in by_rule["PQV014"]} == {"error"}
    fps = [r["partialFingerprints"] for r in run["results"]]
    assert all(set(fp) == {"pqVerifyFinding/v2", "primaryLocationLineHash"}
               and fp["primaryLocationLineHash"] == fp["pqVerifyFinding/v2"] for fp in fps), fps
    assert len({fp["pqVerifyFinding/v2"] for fp in fps}) == len(run["results"]) == 3
    assert {r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
            for r in run["results"]} == {"lib.so"}
    # the input-check failure is scheme conformance, not a leak
    (conf,) = by_rule["PQV016"]  # SchemeConformanceFailure
    assert conf["message"]["text"] == ("stage edgeEk: accepted 892 of 892 invalid "
                                       "encapsulation keys (Wycheproof/CCTV, FIPS 203 §7.2)"
                                       "  (parameter set: ML-KEM-768)")
    # and a second run of the same audit gives every finding the same fingerprint
    assert [r["partialFingerprints"] for r in render()["runs"][0]["results"]] == fps
    # each leak is keyed by its stage: once the Encaps leak is fixed, the
    # Decaps leak keeps the fingerprint it had
    assert [k for k in doc["finding_keys"] if k.startswith("ct:")] == [
        "ct:encaps:leak", "ct:decaps:leak"]
    decaps_fp = by_rule["PQV014"][1]["partialFingerprints"]
    ct_fixed = dict(ct, stages={"encaps": (1, 1), "decaps": (0, 1)},
                    leaks={"encaps": [], "decaps": ct["leaks"]["decaps"]})
    doc = to_json_kem(as_audited({"keyGen": (25, 25), "encaps": (25, 25), "decaps": (10, 10),
                                  "edgeEk": (0, 892), "ct:encaps": (1, 1),
                                  "ct:decaps": (0, 1)}, constant_time=ct_fixed),
                      param_set="ML-KEM-768", library="lib.so")
    (left,) = [r for r in render()["runs"][0]["results"] if r["ruleId"] == "PQV014"]
    assert left["message"]["text"].startswith("stage ct:decaps:")
    assert left["partialFingerprints"] == decaps_fp
    # every result's rule is declared, PQV014 as RULES has it
    rules = {r["id"]: r for r in run["tool"]["driver"]["rules"]}
    assert set(rules) == set(by_rule)
    assert rules["PQV014"]["name"] == "MemcheckTaintLeak"
    assert rules["PQV014"]["shortDescription"]["text"] == RULES["PQV014"]["short"]
    assert rules["PQV014"]["fullDescription"]["text"] == RULES["PQV014"]["full"]
    assert rules["PQV014"]["defaultConfiguration"]["level"] == "error"


def _ct_failures():
    import subprocess
    return ((RuntimeError("the driver failed (exit 139): ['Segmentation fault']"), "exit 139"),
            (subprocess.TimeoutExpired(["valgrind"], 1800), "did not finish within 1800 s"))


def test_dsa_constant_time_run_that_fails_is_a_failing_stage(monkeypatch):
    """As for ML-KEM: a crash or a timeout under memcheck raised out of
    --audit-dsa --constant-time. It is now the failing stage --audit-fndsa
    already used, saying why."""
    import types
    from pq_verify import dsa_audit, ct_dsa
    monkeypatch.setattr(ct_dsa, "hooked", lambda path: True)
    v = types.SimpleNamespace(path="lib.so", abi="mldsa-native",
                              sym={"keypair_seed": "kp", "sign_internal": "sg"})
    for exc, said in _ct_failures():
        def fail(*a, _exc=exc, **k):
            raise _exc
        monkeypatch.setattr(ct_dsa, "run_dsa", fail)
        stages, ct = dsa_audit._constant_time(v, "ML-DSA-65")
        assert stages == {"unavailable": (0, 1)} and said in ct["unavailable"], ct


def test_mceliece_constant_time_run_that_fails_is_a_failing_stage(tmp_path, monkeypatch):
    from pq_verify import mceliece_audit
    so = _mceliece_shim(tmp_path, "mceliece348864")
    for exc, said in _ct_failures():
        def fail(v, _exc=exc):
            raise _exc
        monkeypatch.setattr(mceliece_audit, "constant_time", fail)
        with _isolated_degraded(), contextlib.redirect_stdout(io.StringIO()):
            r = mceliece_audit.pqverify_audit_mceliece(so, "mceliece348864",
                                                       constant_time_check=True)
        assert r["detail"]["ct:unavailable"] == (0, 1)
        assert said in r["constant_time"]["unavailable"]
        assert all(p == t for s, (p, t) in r["detail"].items() if not s.startswith("ct:"))


def _kem_vector_dir(tmp_path, mutate):
    """The pinned ML-KEM vectors as a --vector-dir, after `mutate(encapDecap)`."""
    import json
    from pq_verify.core import _load_bundle
    out = tmp_path / "vectors"
    for name in ("ML-KEM-keyGen-FIPS203", "ML-KEM-encapDecap-FIPS203"):
        key = f"{name}/internalProjection.json"
        doc = _load_bundle(key)[key]
        doc = json.loads(doc) if isinstance(doc, str) else json.loads(json.dumps(doc))
        if name == "ML-KEM-encapDecap-FIPS203":
            mutate(doc)
        (out / name).mkdir(parents=True)
        (out / name / "internalProjection.json").write_text(json.dumps(doc))
    return str(out)


def _decaps_groups(doc, ps="ML-KEM-768"):
    return [g for g in doc["testGroups"]
            if g.get("parameterSet") == ps and g.get("function") == "decapsulation"]


def test_kem_audit_fails_a_stage_no_vector_reached(tmp_path):
    """A vector file with no decapsulation tests for the parameter set used
    to give VERIFIED: the stage that never ran was simply absent from the
    count. A correct library passes all of it and still is not verified."""
    from pq_verify.core import pqverify_audit_kem
    from pq_verify.report import to_json_kem
    so = _mlkem_ref_so(tmp_path)
    with contextlib.redirect_stdout(io.StringIO()):
        full = pqverify_audit_kem(so, "ML-KEM-768", edge=False, accumulated=0)
    assert full["verified"] is True and full["detail"]["decaps"] == (10, 10)

    def drop(doc):
        doc["testGroups"] = [g for g in doc["testGroups"] if g not in _decaps_groups(doc)]
    with contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_audit_kem(so, "ML-KEM-768", edge=False, accumulated=0,
                               vector_dir=_kem_vector_dir(tmp_path, drop))
    assert r["verified"] is False
    assert r["detail"]["not_run:decaps"] == (0, 1) and "decaps" not in r["detail"]
    assert {k for k, (p, t) in r["detail"].items() if p != t} == {"not_run:decaps"}
    assert "FAIL  decaps   no NIST vector ran: not checked" in out.getvalue()
    doc = to_json_kem(r, param_set="ML-KEM-768")
    # It said FINDINGS PRESENT; nothing was found, a stage was not checked.
    assert doc["status"] == "CANNOT VERIFY" and r["status"] == "CANNOT VERIFY"
    assert doc["findings"] == ["stage decaps: no NIST vector ran, so it was not checked"]
    assert doc["finding_rules"][0] == "PQV000"       # could not verify, not a fault


def test_kem_audit_counts_decaps_vectors_it_could_not_run(tmp_path):
    """A decapsulation test without dk, c or k was skipped silently, and the
    audit was VERIFIED on the tests that were left."""
    from pq_verify.core import pqverify_audit_kem
    from pq_verify.report import to_json_kem
    so = _mlkem_ref_so(tmp_path)

    def strip_one(doc):
        _decaps_groups(doc)[0]["tests"][0].pop("dk")
    with contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_audit_kem(so, "ML-KEM-768", edge=False, accumulated=0,
                               vector_dir=_kem_vector_dir(tmp_path, strip_one))
    assert r["verified"] is False and r["decaps_not_run"] == 1
    assert r["detail"]["decaps"] == (9, 9) and r["detail"]["decapsSkipped"] == (0, 1)
    assert "1 decapsulation vector(s) lack dk, c or k and were not run" in out.getvalue()
    doc = to_json_kem(r, param_set="ML-KEM-768")
    assert doc["decaps_not_run"] == 1
    assert doc["findings"] == ["stage decaps: 1 vector(s) lack dk, c or k and were "
                               "not run, so they were not checked"]
    assert doc["finding_rules"][0] == "PQV000"


@pytest.mark.parametrize("variant, ek, dk", [
    (None,            (5, 5, 0), (5, 5, 0)),   # accepts everything
    ("REJECT_ALL",    (5, 0, 5), (5, 0, 5)),   # refuses everything
    ("MODULUS_CHECK", (10, 0, 0), (5, 5, 0)),  # FIPS 203 7.2 check only
])
def test_audit_kem_feeds_nist_invalid_keys(tmp_path, variant, ek, dk):
    """Each key-check vector is a pass only if the library accepts exactly
    the keys NIST marks valid. (passed, accepted_invalid, rejected_valid)."""
    from pq_verify.core import pqverify_audit_kem
    from pq_verify.report import to_json_kem
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_audit_kem(_stub_kem(tmp_path, variant), "ML-KEM-768", accumulated=0)
    for stage, want in (("ekCheck", ek), ("dkCheck", dk)):
        m = r["keycheck"][stage]
        got = (r["detail"][stage][0], m["accepted_invalid"], m["rejected_valid"])
        assert got == want, (stage, got)
        assert r["detail"][stage][1] == 10

    doc = to_json_kem(r, param_set="ML-KEM-768")
    text = " ".join(doc["findings"])
    assert ("accepted 5 key(s) NIST marks invalid (FIPS 203 §7.3)"
            in text) == (dk[1] == 5)
    assert ("accepted 5 key(s) NIST marks invalid (FIPS 203 §7.2)"
            in text) == (ek[1] == 5)
    assert ("rejected 5 key(s) NIST marks valid" in text) == (variant == "REJECT_ALL")


def test_accepting_invalid_keys_fails_the_gate(tmp_path):
    so = _stub_kem(tmp_path, None)
    code, out = _cli("--audit-kem", so, "ML-KEM-768", "--accumulated", "0", "--fail-on-finding")
    assert code == 1
    assert "accepted 5 invalid key(s)" in out


def test_kem_symbol_flags_override_detection(tmp_path):
    so = _stub_kem(tmp_path, None)
    code, out = _cli("--audit-kem", so, "ML-KEM-768", "--accumulated", "0",
                     "--kem-decaps", "stub_kem_dec",
                     "--kem-keypair", "stub_kem_keypair_derand",
                     "--kem-encaps", "stub_kem_enc_derand")
    assert "decaps  : stub_kem_dec" in out


# ----------------------------------------------------------------------
# CLI and report correctness: what an operator reads must be exactly right
# ----------------------------------------------------------------------

def test_audit_kem_unknown_parameter_set_is_an_input_error(tmp_path):
    """A typo'd parameter set used to raise a traceback and exit 1, which a CI
    gate reads as "this library has findings". It is an input error: exit 2,
    and name the valid sets."""
    so = tmp_path / "x.so"
    so.write_bytes(b"\x7fELF")
    code, out = _cli("--audit-kem", str(so), "ML-KEM-999")
    assert code == 2
    assert "unknown parameter set 'ML-KEM-999'" in out
    assert "ML-KEM-768" in out


def test_ntt_scan_does_not_claim_one_parameter_set():
    """An NTT acts on one polynomial and is shared by every parameter set of
    its scheme. The scan used to label every ML-KEM NTT "ML-KEM-1024" (and
    every ML-DSA NTT "ML-DSA-87"), including a 768 library's."""
    ntt = _ref_ntt_factory()
    ntt.__name__ = "poly_ntt"
    from pq_verify.core import pqverify_scan
    with contextlib.redirect_stdout(io.StringIO()) as out:
        results = pqverify_scan(ntt, ns={})
    kat = results[0]["kat"]
    assert kat["verified"] is True
    assert kat["name"] == "ML-KEM-512/768/1024"
    assert "ML-KEM-1024 NTT" not in out.getvalue()
    # An explicit k still names that set, for callers who pass one.
    with contextlib.redirect_stdout(io.StringIO()):
        assert pqverify_kat(ntt, k=3)["name"] == "ML-KEM-768"


# ----------------------------------------------------------------------
# The NTT scan: the output domain, the KAT in the count, the engines' bounds
# ----------------------------------------------------------------------

def _scan_engines():
    import pq_verify.core as core
    with contextlib.redirect_stdout(io.StringIO()):
        eng = core.compile_all()
    if eng.get("zq") is None or eng.get("zq32") is None:
        pytest.skip("zq/zq32 engines unavailable (no C compiler)")
    return core, eng


def _ref_by_definition(core, q):
    return core._mlkem_ntt_by_definition if q == 3329 else core._mldsa_ntt_by_definition


@pytest.mark.parametrize("scheme, q, R", [("mlkem", 3329, 1 << 16),
                                          ("mldsa", 8380417, 1 << 32)])
def test_scan_passes_a_montgomery_domain_ntt(scheme, q, R):
    """An NTT may leave its output in the Montgomery domain (x R mod q). The
    Full NTT check allowed for that, but Freivalds and the KAT were given the
    raw output, so a correct NTT of that kind got two findings."""
    core, eng = _scan_engines()
    ref = _ref_by_definition(core, q)

    def mont(poly):
        return [(R * v) % q for v in ref(list(poly))]
    with contextlib.redirect_stdout(io.StringIO()) as out:
        (r,) = core.pqverify_scan(mont, ns={"engines": eng}, scheme=scheme)
    assert (r["passed"], r["total"], r["findings"]) == (4, 4, []), out.getvalue()
    assert r["kat"]["verified"] is True
    assert "[montgomery domain]" in out.getvalue()
    # Montgomery output with the wrong factor (2^15) is still wrong.
    with contextlib.redirect_stdout(io.StringIO()):
        (bad,) = core.pqverify_scan(lambda p: [(R // 2 * v) % q for v in ref(list(p))],
                                    ns={"engines": eng}, scheme=scheme)
    assert bad["passed"] < bad["total"]


def test_scan_counts_the_kat_for_every_function():
    """An NTT wrong only on the all-ones input passes 100 random polynomials
    and Freivalds; the KAT's boundary inputs are what catch it. The KAT's
    mismatch was printed but not counted, so the scan said 3/3 VERIFIED; and
    it ran on the first function only, its result copied onto the rest."""
    from pq_verify.report import to_json
    core, eng = _scan_engines()
    ref = core._mlkem_ntt_by_definition

    def good(poly):
        return list(ref(list(poly)))

    def wrong_on_all_ones(poly):
        o = list(ref(list(poly)))
        if all(v == 1 for v in poly):
            o[0] = (o[0] + 1) % 3329
        return o
    with contextlib.redirect_stdout(io.StringIO()) as out:
        (r,) = core.pqverify_scan(wrong_on_all_ones, ns={"engines": eng}, scheme="mlkem")
    assert (r["passed"], r["total"]) == (3, 4), out.getvalue()
    assert r["kat"]["verified"] is False
    assert [f for f in r["findings"] if f.startswith("KAT: 0 random + 1 boundary")]
    assert to_json([r])["summary"]["verified"] is False
    from pq_verify.report import to_sarif
    rules = [x["ruleId"] for x in to_sarif([r])["runs"][0]["results"]]
    assert rules == ["PQV004"], rules           # the KAT's rule, never reached before
    with contextlib.redirect_stdout(io.StringIO()):
        a, b = core.pqverify_scan(good, wrong_on_all_ones, ns={"engines": eng},
                                  scheme="mlkem")
    assert (a["name"], a["passed"], a["total"], a["kat"]["verified"]) == ("good", 4, 4, True)
    assert (b["name"], b["passed"], b["total"], b["kat"]["verified"]) == (
        "wrong_on_all_ones", 3, 4, False)


@pytest.mark.parametrize("name, fn, ctype, q, zeta", [
    ("zq", "zq_freivalds_ntt", "c_uint16", 3329, 17),
    ("zq32", "zq32_freivalds_ntt", "c_uint32", 8380417, 1753)])
def test_freivalds_engines_refuse_other_sizes_and_follow_zeta(name, fn, ctype, q, zeta):
    """Both engines hold the n = 256 transform's zeta table. The 16-bit one
    had no bound on n, so n = 512 read and wrote past it; and both built the
    table once, for the first zeta they saw, and reused it for any other."""
    import ctypes
    core, eng = _scan_engines()
    ct = getattr(ctypes, ctype)
    f = getattr(eng[name], fn)
    f.argtypes = [ctypes.POINTER(ct)] * 2 + [ctypes.c_int, ct, ct, ctypes.c_int,
                                             ctypes.c_uint32]
    f.restype = ctypes.c_int
    for n in (0, 128, 512, 1024):
        buf = (ct * max(n, 1))()
        assert f(buf, buf, n, q, zeta, 5, 1) == -1, n
    x = [(7 * i + 3) % q for i in range(256)]
    X, Y = (ct * 256)(*x), (ct * 256)(*_ref_by_definition(core, q)(list(x)))
    other = pow(zeta, 3, q)                  # a root of the same order
    assert f(X, Y, 256, q, zeta, 5, 1) == 1
    assert f(X, Y, 256, q, other, 5, 1) != 1   # the table for `zeta` was reused
    assert f(X, Y, 256, q, zeta, 5, 1) == 1


def _butterfly_ntt(q, zeta, n, layers):
    """A correct Cooley-Tukey NTT for any (q, zeta, n) and layer count."""
    def br(x):
        r = 0
        for _ in range(layers):
            r = (r << 1) | (x & 1); x >>= 1
        return r
    z = [pow(zeta, br(i), q) for i in range(1 << layers)]

    def ntt(p):
        f = [x % q for x in p]; k = 1
        for layer in range(layers):
            L = n // (2 << layer)
            for s in range(0, n, 2 * L):
                w = z[k]; k += 1
                for j in range(s, s + L):
                    t = w * f[j + L] % q
                    f[j + L] = (f[j] - t) % q; f[j] = (f[j] + t) % q
        return f
    return ntt


@pytest.mark.parametrize("zeta, layers, shape", [(17, 7, "complete"),        # order 256 = 2n
                                                 (289, 6, "incomplete")])    # order 128 = n
def test_scan_holds_another_size_to_its_own_definition(zeta, layers, shape):
    """For n = 128 the Freivalds engines do not apply: the check is skipped
    and says so (it used to run with the n = 256 table and fail a correct
    NTT, or with n = 512 write past it). The KAT's definition follows zeta's
    order, not q: a complete transform with q = 3329 was held to ML-KEM's
    quadratic factors and failed."""
    core, eng = _scan_engines()
    ntt = _butterfly_ntt(3329, zeta, 128, layers)
    with _isolated_degraded():
        with contextlib.redirect_stdout(io.StringIO()) as out:
            (r,) = core.pqverify_scan(ntt, ns={"engines": eng, "N": 128}, q=3329, zeta=zeta)
        assert core.DEGRADED["skipped_checks"] == ["Freivalds"]
    text = out.getvalue()
    assert f"{layers}-layer {shape} NTT" in text
    assert "Freivalds: SKIPPED" in text and "Freivalds (" not in text
    assert (r["passed"], r["total"], r["findings"]) == (3, 3, []), text
    assert r["kat"]["verified"] is True and r["kat"]["name"] == f"q=3329 n=128 {shape}"
    assert "FIPS 203" not in text


def test_kat_counts_an_ntt_that_raises_on_a_boundary_input():
    """The random trials caught an exception and counted it; the boundary
    inputs did not, so one raise there ended the whole scan."""
    ref = _ref_ntt_factory()

    def raises_on_zero(p):
        if not any(p):
            raise ValueError("zero polynomial")
        return ref(p)
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_kat(raises_on_zero, k=None)
    assert (r["verified"], r["random_fails"], r["boundary_fails"]) == (False, 0, 1)


def _scan_rules(r):
    from pq_verify.report import to_sarif
    return [x["ruleId"] for x in to_sarif([r])["runs"][0]["results"]]


def test_scan_cp_checks_that_fail_are_findings():
    """The two CP round-trip checks counted a failure and wrote no finding,
    and the banner read the findings alone: cp_apply and cp_remove that did
    not invert each other gave "4/6 VERIFIED", and the report verified."""
    from pq_verify.report import to_json
    core, eng = _scan_engines()
    ref = core._mlkem_ntt_by_definition

    def ntt(p):
        return list(ref(list(p)))
    shift = lambda p: [(v + 1) % 3329 for v in p]               # noqa: E731
    for cp_remove, want in ((lambda p: list(p), (4, 6)),
                            (lambda p: [(v - 1) % 3329 for v in p], (6, 6))):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            (r,) = core.pqverify_scan(ntt, scheme="mlkem", ns={
                "engines": eng, "cp_apply": shift, "cp_remove": cp_remove})
        assert (r["passed"], r["total"]) == want, out.getvalue()
        if want == (6, 6):                                      # the control
            assert r["findings"] == [] and to_json([r])["summary"]["verified"] is True
            continue
        assert r["findings"] == [
            "CP round-trip: cp_remove did not recover 100 of 100 polynomials "
            "through cp_apply",
            "NTT->CP->unCP: cp_remove did not recover 100 of 100 NTT outputs "
            "through cp_apply"]
        assert "ntt: 4/6 -- FINDINGS:" in out.getvalue()
        assert "ntt: 4/6 ✅ VERIFIED" not in out.getvalue()
        assert to_json([r])["summary"]["verified"] is False
        assert len(_scan_rules(r)) == 2                         # in SARIF too


def test_scan_names_a_primitivity_failure():
    """A zeta of the wrong order failed the primitivity check without a
    finding. The KAT caught the transform, so the scan did not verify, but
    the report named only the KAT, and SARIF never carried PQV003."""
    core, eng = _scan_engines()
    ntt = _butterfly_ntt(3329, 289, 256, 7)                     # 289 = 17^2: order 128
    with contextlib.redirect_stdout(io.StringIO()) as out:
        (r,) = core.pqverify_scan(ntt, ns={"engines": eng}, q=3329, zeta=289)
    assert (r["passed"], r["total"]) == (2, 4), out.getvalue()
    assert r["findings"][0] == ("Primitivity: zeta^256 = 1, zeta^128 = 1 mod 3329; "
                                "a 7-layer incomplete transform needs 1 and 3328")
    assert _scan_rules(r) == ["PQV003", "PQV004"]


def test_scan_report_verifies_only_when_every_check_passed():
    """The scan report verified on "no finding" alone, so a result whose
    count showed a failed check verified, and --audit-so reads this."""
    from pq_verify.report import to_json
    r = {"name": "x", "passed": 3, "total": 4, "findings": []}
    assert to_json([r])["summary"]["verified"] is False
    assert to_json([dict(r, passed=4)])["summary"]["verified"] is True


class _FaultyEngine:
    """A Freivalds engine whose call raises."""
    @staticmethod
    def zq_freivalds_ntt(*a):
        raise RuntimeError("engine fault")


@pytest.mark.parametrize("engines, out_type, why", [
    ({"zq": _FaultyEngine()}, int, "RuntimeError: engine fault"),
    (None, float, "TypeError: "),           # an output the engine cannot take
])
def test_a_freivalds_check_the_engine_could_not_make_is_counted(engines, out_type, why):
    """Any exception inside the Freivalds check ended it unseen: not
    counted, no finding, nothing in DEGRADED, so the scan said "3/3
    VERIFIED" with full coverage for a check that never ran. It is counted
    now, as could not verify (PQV000), and the run is degraded."""
    from pq_verify.report import to_json
    core, eng = _scan_engines()
    ref = core._mlkem_ntt_by_definition
    ntt = lambda p: [out_type(v) for v in ref(list(p))]         # noqa: E731
    with _isolated_degraded():
        with contextlib.redirect_stdout(io.StringIO()) as out:
            (r,) = core.pqverify_scan(ntt, scheme="mlkem",
                                      ns={"engines": engines or eng})
        assert core.DEGRADED["skipped_checks"] == ["Freivalds"]
    assert (r["passed"], r["total"]) == (3, 4), out.getvalue()
    (f,) = r["findings"]
    assert f.startswith("Freivalds: cannot verify: the ML-KEM 16-bit engine could "
                        "not check the output (" + why), f
    assert _scan_rules(r) == ["PQV000"]
    assert to_json([r])["summary"]["verified"] is False
    assert "Counted, not passed." in out.getvalue()


def test_an_ntt_that_raises_in_the_freivalds_check_fails_it():
    """An exception from the function under test, in the Freivalds check
    alone, ended that check and dropped it: "3/3 VERIFIED". It fails that
    input, as the Full NTT check and the KAT count one."""
    core, eng = _scan_engines()
    ref = core._mlkem_ntt_by_definition
    state = {"freivalds": False, "raised": 0}

    class Spy:                       # marks the moment the scan takes the engine
        def __getattr__(self, name):
            state["freivalds"] = True
            return getattr(eng["zq"], name)

    def once_in_freivalds(p):
        if state["freivalds"] and not state["raised"]:
            state["raised"] += 1
            raise ValueError("scratch buffer exhausted")
        return list(ref(list(p)))
    with _isolated_degraded():
        with contextlib.redirect_stdout(io.StringIO()) as out:
            (r,) = core.pqverify_scan(once_in_freivalds, scheme="mlkem",
                                      ns={"engines": {"zq": Spy()}})
        assert core.DEGRADED["skipped_checks"] == []
    assert state["raised"] == 1
    assert (r["passed"], r["total"]) == (3, 4), out.getvalue()
    assert r["findings"] == ["Freivalds: 1 (the function raised on 1)"]
    assert _scan_rules(r) == ["PQV002"]


def test_params_reads_k_as_n_equals_256k():
    """pqverify_params(k=3, q=3329) printed its usage line and returned None:
    k was turned into n only after the test that needs n."""
    with contextlib.redirect_stdout(io.StringIO()):
        by_k = pqverify_params(k=3, q=3329)
        by_n = pqverify_params(n=768, q=3329)
    assert by_k is not None and by_k == by_n


# NIST's c719d09 holds every pinned ML-KEM, ML-DSA and SLH-DSA file and
# 2972def the LMS files, so each side must cite its own commit, not the other's.
@pytest.mark.parametrize("param_set, cited, not_cited", [
    ("ML-KEM-768", {"c719d09"}, {"2972def"}),
    ("ML-DSA-65", {"c719d09"}, {"2972def"}),
    ("LMS_SHA256_M24_H5/LMOTS_SHA256_N24_W1", {"2972def"}, {"c719d09"}),
])
def test_prompt_cites_only_its_own_vector_revisions(param_set, cited, not_cited):
    from pq_verify.response import build_prompt
    src = build_prompt(param_set)["vectorSource"]
    assert all(c in src for c in cited), src
    assert not any(c in src for c in not_cited), src


def test_install_hints_do_not_recommend_breaking_system_packages():
    """Enterprise users run this in managed environments; advising
    --break-system-packages is advice to damage them. The extra exists."""
    import pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    for f in [*(root / "pq_verify").glob("*.py"), root / "README.md",
              root / "ARCHITECTURE.md", root / "HYBRID.md"]:
        assert "--break-system-packages" not in f.read_text(), f.name


def test_self_suite_prints_integrity_once(monkeypatch):
    """The self-suite prints the integrity verdict in its summary; the CLI
    must not print it a second time, but must still apply the gate."""
    import pq_verify.cli as cli
    import pq_verify.core as core

    def fake_selftest(quick=False):
        core.integrity_report()          # what the real summary does
    monkeypatch.setattr(cli, "run_selftest", fake_selftest)
    with _isolated_degraded():
        code, out = _cli("--require-full-coverage")
        assert out.count("INTEGRITY:") == 1
        assert code == 0
        core.DEGRADED["deps"].append("kyber-py")
        code, out = _cli("--require-full-coverage")
        assert code == 1
        assert out.count("DEGRADED RUN") == 1


# ----------------------------------------------------------------------
# A caller-supplied vector directory must be what is actually checked
# ----------------------------------------------------------------------

def _loose_vectors(tmp_path, prefix, corrupt=None, drop=None):
    """Write the bundled files for `prefix` as a loose directory, optionally
    corrupting one expected answer or leaving one file out."""
    import gzip, json, pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    with gzip.open(root / "pq_verify" / "vectors" / "acvp_vectors.json.gz",
                   "rt") as fh:
        bundle = json.load(fh)
    for key, doc in bundle.items():
        if not key.startswith(prefix) or key == drop:
            continue
        if key == corrupt:
            doc = json.loads(json.dumps(doc))
            t = doc["testGroups"][0]["tests"][0]
            t["ek"] = ("00" if t["ek"][:2] != "00" else "11") + t["ek"][2:]
        p = tmp_path / key
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(doc))
    return str(tmp_path)


def test_vector_dir_is_read_not_shadowed_by_the_bundle(tmp_path):
    """--vector-dir used to be ignored for every file the bundle also carries:
    the bundle was consulted first by key, so a directory with a corrupted
    expected answer still reported 240/240 -- while labelling the run
    "local: <that directory>". The directory must be what is checked."""
    pytest.importorskip("kyber_py")
    from pq_verify.core import pqverify_acvp
    d = _loose_vectors(tmp_path, "ML-KEM",
                       corrupt="ML-KEM-keyGen-FIPS203/expectedResults.json")
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_acvp(vector_dir=d)
    assert r["vectors"] == f"local: {d}"
    assert (r["passed"], r["total"]) == (239, 240)
    assert r["detail"]["keyGen/ML-KEM-512"] == [24, 25]


def test_vector_dir_missing_a_file_is_an_error_not_a_bundle_fallback(tmp_path):
    from pq_verify.core import _load_vector_json
    d = _loose_vectors(tmp_path, "ML-KEM",
                       drop="ML-KEM-keyGen-FIPS203/prompt.json")
    import os
    with pytest.raises(FileNotFoundError):
        _load_vector_json(os.path.join(d, "ML-KEM-keyGen-FIPS203", "prompt.json"),
                          "ML-KEM-keyGen-FIPS203/prompt.json")


def test_pinned_directory_still_reads_the_bundle():
    import os
    from pq_verify.core import _load_vector_json, _pkg_dir
    doc = _load_vector_json(
        os.path.join(_pkg_dir(), "vectors", "ML-KEM-keyGen-FIPS203", "prompt.json"),
        "ML-KEM-keyGen-FIPS203/prompt.json")
    assert doc["algorithm"] == "ML-KEM"


# ----------------------------------------------------------------------
# tools/doctor.py: the checks a NIST re-pin must pass
# ----------------------------------------------------------------------

def _doctor():
    import importlib.util, pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    path = root / "tools" / "doctor.py"
    if not path.exists():
        pytest.skip("doctor not present in this layout")
    spec = importlib.util.spec_from_file_location("pqv_doctor", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, root


def _doctor_repo(tmp_path, history=None):
    """A throwaway repository: the real bundle, manifest and watcher state."""
    import json, shutil
    _, root = _doctor()
    repo = tmp_path / "repo"
    (repo / "pq_verify" / "vectors").mkdir(parents=True)
    (repo / "tools" / "vector_state").mkdir(parents=True)
    for f in ("acvp_vectors.json.gz", "slhdsa_sig_vectors.json.gz", "MANIFEST.json",
              "edge_vectors.json.gz", "EDGE_MANIFEST.json",
              "hbs_vectors.json.gz", "HBS_MANIFEST.json",
              "fndsa_vectors.json.gz", "FNDSA_MANIFEST.json",
              "mceliece_kat.json.gz", "MCELIECE_MANIFEST.json", "HQC_MANIFEST.json"):
        shutil.copy(root / "pq_verify" / "vectors" / f, repo / "pq_verify" / "vectors" / f)
    shutil.copy(root / "tools" / "vector_state" / "baseline.json",
                repo / "tools" / "vector_state" / "baseline.json")
    shutil.copy(root / "constraints-reference.txt", repo / "constraints-reference.txt")
    (repo / "tools" / "vector_state" / "history.json").write_text(
        json.dumps(history or {}))
    return repo


def _doctor_candidate(tmp_path, mutate):
    """ML-KEM encapDecap as NIST might publish it, after `mutate(doc)`."""
    import gzip, json
    _, root = _doctor()
    with gzip.open(root / "pq_verify" / "vectors" / "acvp_vectors.json.gz", "rt") as fh:
        bundle = json.load(fh)
    cand = tmp_path / "cand"
    for f in ("prompt.json", "expectedResults.json", "internalProjection.json"):
        name = f"ML-KEM-encapDecap-FIPS203/{f}"
        doc = json.loads(json.dumps(bundle[name]))
        mutate(doc)
        p = cand / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(doc, indent=1))       # new bytes, same schema
    return cand


def _doctor_run(repo, *argv, nist=None):
    """The doctor's verdict as JSON. `nist` is what its GitHub lookup of each
    file's NIST commit answers ({file: {"sha", "date", "message"}}); by default
    nothing, as offline, so no test depends on the network or on NIST's history."""
    import json
    mod, _ = _doctor()
    mod.nist_commit = lambda name: (nist or {}).get(name)
    with contextlib.redirect_stdout(io.StringIO()) as out:
        code = mod.main(["--repo", str(repo), "--json", *argv])
    doc = json.loads(out.getvalue())
    return code, doc, {c["check"]: c["status"] for c in doc["checks"]}


def test_doctor_passes_the_shipped_bundle(tmp_path):
    code, doc, st = _doctor_run(_doctor_repo(tmp_path))
    assert code == 0
    assert st["manifest"] == st["watched"] == st["keycheck:pinned"] == "ok"
    # Same inputs, same findings, same token.
    assert _doctor_run(_doctor_repo(tmp_path / "again"))[1]["token"] == doc["token"]


def test_doctor_blocks_over_length_invalid_keys(tmp_path):
    """The defect of NIST c924096, which 2.8.0 shipped: invalid encapsulation
    keys 416 bytes too long. The ACVP suite still scores 240/240 on them; the
    doctor must refuse them, and --apply must leave the bundle untouched."""
    def overlong(doc):
        for g in doc["testGroups"]:
            if g.get("function") == "encapsulationKeyCheck":
                for t in g["tests"]:
                    if "ek" in t and t.get("testPassed") is False:
                        t["ek"] += "00" * 416
    repo = _doctor_repo(tmp_path)
    bundle = repo / "pq_verify" / "vectors" / "acvp_vectors.json.gz"
    before = bundle.read_bytes()
    code, doc, st = _doctor_run(repo, "--candidate-dir",
                                str(_doctor_candidate(tmp_path, overlong)),
                                "--apply", "--commit",
                                "ML-KEM-encapDecap-FIPS203/prompt.json=c924096")
    assert code == 1
    assert st["keycheck:candidate"] == "BLOCK"
    assert st["control"] == "BLOCK"
    assert st["apply"] == "BLOCK"
    assert bundle.read_bytes() == before


def test_doctor_blocks_a_candidate_the_references_fail(tmp_path):
    pytest.importorskip("kyber_py")
    def wrong_answer(doc):
        for g in doc["testGroups"]:
            if g.get("function") == "encapsulation":
                t = g["tests"][0]
                if "k" in t:
                    t["k"] = ("00" if t["k"][:2] != "00" else "11") + t["k"][2:]
                    return
    code, doc, st = _doctor_run(_doctor_repo(tmp_path), "--candidate-dir",
                                str(_doctor_candidate(tmp_path, wrong_answer)))
    assert code == 1
    assert st["suite:ML-KEM"] == "BLOCK"
    bad = next(c for c in doc["checks"] if c["check"] == "suite:ML-KEM")
    assert "candidate 239/240 (pinned 240/240)" in bad["headline"]


def test_doctor_waits_then_pins_a_sound_change(tmp_path):
    """A sound change is still refused until it has held for STABLE_DAYS and
    its NIST commit is known; then --apply re-pins and re-checks from disk."""
    import hashlib, json
    pytest.importorskip("kyber_py")
    cand = _doctor_candidate(tmp_path, lambda doc: None)
    code, doc, st = _doctor_run(_doctor_repo(tmp_path / "young"),
                                "--candidate-dir", str(cand), "--apply")
    assert st["stable"] == "DECIDE" and st["apply"] == "BLOCK"
    assert st.get("control") == "ok" and st["keycheck:candidate"] == "ok"

    history = {}
    for f in ("prompt.json", "expectedResults.json", "internalProjection.json"):
        name = f"ML-KEM-encapDecap-FIPS203/{f}"
        sha = hashlib.sha256((cand / name).read_bytes()).hexdigest()
        history[name] = {sha: {"first_seen": "2020-01-01", "count": 9}}
    repo = _doctor_repo(tmp_path / "held", history)
    code, doc, st = _doctor_run(repo, "--candidate-dir", str(cand), "--apply",
                                *[a for f in ("prompt.json", "expectedResults.json",
                                              "internalProjection.json")
                                  for a in ("--commit",
                                            f"ML-KEM-encapDecap-FIPS203/{f}=abc1234")])
    assert code == 0, doc["next"]
    assert st["apply"] == "ok"
    assert st["after:manifest"] == st["after:keycheck:re-pinned"] == "ok"
    manifest = json.loads((repo / "pq_verify" / "vectors" / "MANIFEST.json").read_text())
    entry = manifest["ML-KEM-encapDecap-FIPS203/prompt.json"]
    assert entry["nist_commit"] == "abc1234"
    assert entry["sha256"] == hashlib.sha256(
        (cand / "ML-KEM-encapDecap-FIPS203/prompt.json").read_bytes()).hexdigest()


_ENCAPDECAP = [f"ML-KEM-encapDecap-FIPS203/{f}"
               for f in ("prompt.json", "expectedResults.json", "internalProjection.json")]


def _doctor_held(cand, names=_ENCAPDECAP):
    """Watcher history in which each candidate file has held for years."""
    import hashlib
    return {n: {hashlib.sha256((cand / n).read_bytes()).hexdigest():
                {"first_seen": "2020-01-01", "count": 9}} for n in names}


def _doctor_apply_args(cand, names=_ENCAPDECAP):
    return ["--candidate-dir", str(cand), "--apply", "--fast",
            *[a for n in names for a in ("--commit", f"{n}=abc1234")]]


def _doctor_pinned(repo):
    """The bytes --apply would rewrite: every archive and the manifest."""
    v = repo / "pq_verify" / "vectors"
    return {p.name: p.read_bytes() for p in sorted(v.iterdir()) if p.is_file()}


def _doctor_cut_verbatim(repo, k="SLH-DSA-sigGen-FIPS205/expectedResults.json"):
    """A verbatim entry cut in half, with the manifest describing the cut
    bytes: the digest matches and the text is not JSON."""
    import gzip, hashlib, json
    D, _ = _doctor()
    arc = repo / "pq_verify" / "vectors" / "slhdsa_sig_vectors.json.gz"
    with gzip.open(arc, "rt") as fh:
        entries = json.load(fh)
    entries[k] = entries[k][: len(entries[k]) // 2]
    D.write_bundle(arc, entries, verbatim=True)
    mpath = repo / "pq_verify" / "vectors" / "MANIFEST.json"
    m = json.loads(mpath.read_text())
    m[k].update(sha256=hashlib.sha256(entries[k].encode()).hexdigest(),
                bytes=len(entries[k].encode()))
    mpath.write_text(json.dumps(m, indent=2))
    return k


def test_doctor_blocks_a_pinned_file_that_is_not_json(tmp_path):
    """The manifest check compares a verbatim entry's digest, which says the
    bytes are the pinned ones, not that they parse: a file cut in half, with
    the manifest describing it, gave ok."""
    repo = _doctor_repo(tmp_path)
    k = _doctor_cut_verbatim(repo)
    code, doc, st = _doctor_run(repo, "--fast")
    assert code == 1 and st["manifest"] == "ok", st
    assert st["parse:pinned"] == "BLOCK", st
    assert k in next(c for c in doc["checks"] if c["check"] == "parse:pinned")["detail"]


@pytest.mark.parametrize("case", ["pinned-not-json", "test-without-testPassed",
                                  "top-level-list"])
def test_doctor_names_a_file_it_cannot_read(tmp_path, case):
    """A file the candidate review could not read stopped the doctor with a
    traceback, 'could not run' and exit 2: a pinned verbatim entry that is
    not JSON, a test missing a field the checks read, a document that is not
    an object. Each is now a BLOCK naming the file, and --apply refuses."""
    import json
    repo = _doctor_repo(tmp_path)
    if case == "pinned-not-json":
        bad = _doctor_cut_verbatim(repo)
        cand = _doctor_candidate(tmp_path, lambda doc: None)
        key = f"parse:{bad}"
    elif case == "test-without-testPassed":
        def drop(doc):
            for g in doc["testGroups"]:
                if g.get("function") == "encapsulationKeyCheck":
                    g["tests"][0].pop("testPassed", None)
        cand = _doctor_candidate(tmp_path, drop)
        key = "form:ML-KEM-encapDecap-FIPS203/internalProjection.json"
    else:
        cand = _doctor_candidate(tmp_path, lambda doc: None)
        (cand / _ENCAPDECAP[0]).write_text(json.dumps([{"testGroups": []}]))
        key = f"form:{_ENCAPDECAP[0]}"
    before = _doctor_pinned(repo)
    code, doc, st = _doctor_run(repo, *_doctor_apply_args(cand))
    assert code == 1 and st.get(key) == "BLOCK", (key, st)
    assert st["apply"] == "BLOCK" and _doctor_pinned(repo) == before


@pytest.mark.parametrize("case", ["watched", "manifest"])
def test_doctor_apply_refuses_past_a_block_a_repin_cannot_repair(tmp_path, case):
    """--apply let a BLOCK on the pinned side through, on the ground that a
    re-pin repairs it, and rewrote the bundle: a bundled file the watcher
    never fetches, or one missing from MANIFEST.json. A re-pin repairs
    neither: candidates are fetched from the watcher's list, and reviewed from
    the manifest's. Both now refuse it."""
    import gzip, hashlib, json
    D, _ = _doctor()
    cand = _doctor_candidate(tmp_path, lambda doc: None)
    repo = _doctor_repo(tmp_path, _doctor_held(cand))
    v = repo / "pq_verify" / "vectors"
    m = json.loads((v / "MANIFEST.json").read_text())
    if case == "watched":
        with gzip.open(v / "acvp_vectors.json.gz", "rt") as fh:
            entries = json.load(fh)
        extra = "ML-KEM-keyGen-FIPS203/unwatched.json"
        entries[extra] = entries["ML-KEM-keyGen-FIPS203/prompt.json"]
        D.write_bundle(v / "acvp_vectors.json.gz", entries, verbatim=False)
        raw = json.dumps(entries[extra]).encode()
        m[extra] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                    "nist_commit": "0000000"}
    else:
        del m["ML-DSA-keyGen-FIPS204/expectedResults.json"]
    (v / "MANIFEST.json").write_text(json.dumps(m, indent=2))
    before = _doctor_pinned(repo)
    code, doc, st = _doctor_run(repo, *_doctor_apply_args(cand))
    assert st[case] == "BLOCK", st
    assert st["apply"] == "BLOCK", st
    assert _doctor_pinned(repo) == before


def test_doctor_apply_still_repairs_the_pinned_key_lengths(tmp_path):
    """What the doctor exists for: a pinned bundle with NIST c924096's
    over-length invalid keys, and NIST's corrected files as the candidate.
    That BLOCK does not refuse --apply, which repairs it."""
    import gzip, json
    pytest.importorskip("kyber_py")
    D, _ = _doctor()
    cand = _doctor_candidate(tmp_path, lambda doc: None)
    repo = _doctor_repo(tmp_path, _doctor_held(cand))
    arc = repo / "pq_verify" / "vectors" / "acvp_vectors.json.gz"
    with gzip.open(arc, "rt") as fh:
        entries = json.load(fh)
    for n in _ENCAPDECAP:
        for g in entries[n]["testGroups"]:
            if g.get("function") == "encapsulationKeyCheck":
                for t in g["tests"]:
                    if "ek" in t and t.get("testPassed") is False:
                        t["ek"] += "00" * 416
    D.write_bundle(arc, entries, verbatim=False)
    code, doc, st = _doctor_run(repo, *_doctor_apply_args(cand))
    assert st["keycheck:pinned"] == "BLOCK" and st["apply"] == "ok", doc["next"]
    assert st["after:keycheck:re-pinned"] == "ok"


def _doctor_suites_pass(monkeypatch):
    """Every ACVP suite a stand-in that verifies: only the BLOCK under test
    can refuse --apply, with or without the references installed."""
    from pq_verify import core
    def passes(vector_dir=None, **kw):
        return {"passed": 1, "total": 1, "verified": True, "missing": [],
                "skipped": 0, "detail": {}}
    for name in ("pqverify_acvp", "pqverify_mldsa_acvp", "pqverify_slhdsa_acvp"):
        monkeypatch.setattr(core, name, passes)


def _doctor_overlong_pinned_keys(repo):
    """The pinned encapDecap files with NIST c924096's over-length invalid keys."""
    import gzip, json
    D, _ = _doctor()
    arc = repo / "pq_verify" / "vectors" / "acvp_vectors.json.gz"
    with gzip.open(arc, "rt") as fh:
        entries = json.load(fh)
    for n in _ENCAPDECAP:
        for g in entries[n]["testGroups"]:
            if g.get("function") == "encapsulationKeyCheck":
                for t in g["tests"]:
                    if "ek" in t and t.get("testPassed") is False:
                        t["ek"] += "00" * 416
    D.write_bundle(arc, entries, verbatim=False)


@pytest.mark.parametrize("case", ["keys-elsewhere", "other-bundle"])
def test_doctor_apply_refuses_a_block_this_repin_does_not_repair(tmp_path, monkeypatch, case):
    """A BLOCK of the pinned bundle let --apply through, on the ground that a
    re-pin repairs it. This one does not: wrong-length keys in files the
    candidate does not replace, or another bundle that no longer matches its
    manifest. --apply rewrote the bundle past them."""
    import gzip, hashlib, json
    _doctor_suites_pass(monkeypatch)
    D, root = _doctor()
    n = "ML-KEM-keyGen-FIPS203/expectedResults.json"
    with gzip.open(root / "pq_verify" / "vectors" / "acvp_vectors.json.gz", "rt") as fh:
        doc = json.load(fh)[n]
    cand = tmp_path / "cand"
    (cand / n).parent.mkdir(parents=True)
    (cand / n).write_text(json.dumps(doc, indent=1))       # new bytes, same content
    repo = _doctor_repo(tmp_path, _doctor_held(cand, [n]))
    if case == "keys-elsewhere":
        _doctor_overlong_pinned_keys(repo)
        key = "keycheck:pinned"
    else:
        p = repo / "pq_verify" / "vectors" / "hbs_vectors.json.gz"
        with gzip.open(p, "rt") as fh:
            b = json.load(fh)
        b.pop(next(iter(b)))
        with gzip.open(p, "wt") as fh:
            json.dump(b, fh)
        key = "hbs:manifest"
    before = _doctor_pinned(repo)
    code, doc_, st = _doctor_run(repo, *_doctor_apply_args(cand, [n]))
    assert st[key] == "BLOCK", st
    assert st["apply"] == "BLOCK", st
    assert _doctor_pinned(repo) == before


@pytest.mark.parametrize("case", ["no-commit", "altered", "not-json"])
def test_doctor_apply_repairs_what_the_candidate_replaces(tmp_path, monkeypatch, case):
    """The other side: a BLOCK of the pinned bundle confined to files the
    candidate replaces is what the re-pin repairs, and does not refuse it.
    A manifest entry with no NIST commit, a verbatim file altered from its
    sha256, a verbatim file that is not JSON: each is re-pinned from NIST's
    file, and the checks are clean from disk afterwards."""
    import gzip, json
    _doctor_suites_pass(monkeypatch)
    D, root = _doctor()
    if case == "no-commit":
        cand = _doctor_candidate(tmp_path, lambda doc: None)
        names = _ENCAPDECAP
        repo = _doctor_repo(tmp_path, _doctor_held(cand, names))
        mpath = repo / "pq_verify" / "vectors" / "MANIFEST.json"
        m = json.loads(mpath.read_text())
        for n in names:
            del m[n]["nist_commit"]
        mpath.write_text(json.dumps(m, indent=2))
        key = "manifest"
    else:
        n = ("SLH-DSA-sigVer-FIPS205/expectedResults.json" if case == "altered"
             else "SLH-DSA-sigGen-FIPS205/expectedResults.json")
        names = [n]
        with gzip.open(root / "pq_verify" / "vectors" / "slhdsa_sig_vectors.json.gz",
                       "rt") as fh:
            nist = json.load(fh)[n]
        cand = tmp_path / "cand"
        (cand / n).parent.mkdir(parents=True)
        (cand / n).write_bytes(nist.replace("\n", "\r\n").encode())   # NIST's, new bytes
        repo = _doctor_repo(tmp_path, _doctor_held(cand, names))
        if case == "altered":
            arc = repo / "pq_verify" / "vectors" / "slhdsa_sig_vectors.json.gz"
            with gzip.open(arc, "rt") as fh:
                entries = json.load(fh)
            entries[n] = entries[n].replace('"testPassed": false', '"testPassed": true', 1)
            D.write_bundle(arc, entries, verbatim=True)
            key = "manifest"
        else:
            _doctor_cut_verbatim(repo, n)
            key = "parse:pinned"
    code, doc, st = _doctor_run(repo, *_doctor_apply_args(cand, names))
    assert st[key] == "BLOCK", st
    assert st["apply"] == "ok", doc["next"]
    assert st["after:manifest"] == st["after:keycheck:re-pinned"] == "ok", st
    assert st.get("after:parse:pinned", "ok") == "ok", st
    assert _doctor_run(repo, "--fast")[2][key] == "ok"


def _doctor_check(doc, key):
    return next(c for c in doc["checks"] if c["check"] == key)


def test_doctor_dates_a_change_by_its_nist_commit(tmp_path, monkeypatch):
    """Issue #140. A change was dated only by the watcher's first sighting,
    which the watcher records by pushing to main, and main takes changes only
    through pull requests: no sighting was ever recorded, every change stayed
    "never seen by the watcher", and --apply was refused however long NIST had
    held it. The NIST commit that made a change dates it: a sound change NIST
    made 30 days ago re-pins with no sighting recorded at all."""
    import datetime, json
    _doctor_suites_pass(monkeypatch)
    cand = _doctor_candidate(tmp_path, lambda doc: None)
    made = str(datetime.date.today() - datetime.timedelta(days=30))
    nist = {n: {"sha": "c719d09", "date": made, "message": "RELEASE/v1.1.0.44"}
            for n in _ENCAPDECAP}
    repo = _doctor_repo(tmp_path)                        # no sighting recorded
    code, doc, st = _doctor_run(repo, "--candidate-dir", str(cand), "--apply", "--fast",
                                nist=nist)
    assert st["stable"] == st["provenance"] == "ok", _doctor_check(doc, "stable")
    assert made in _doctor_check(doc, "stable")["headline"]
    assert st["apply"] == "ok" and code == 0, doc["next"]
    manifest = json.loads((repo / "pq_verify" / "vectors" / "MANIFEST.json").read_text())
    assert all(manifest[n]["nist_commit"] == "c719d09" for n in _ENCAPDECAP)


def test_doctor_names_the_day_a_recent_change_will_have_held(tmp_path, monkeypatch):
    """A change NIST made 3 days ago waits: DECIDE, --apply refused, and the
    check names the day it will have held for STABLE_DAYS, which REPINNING.md
    tells the maintainer to wait for ("re-run after the date it names")."""
    import datetime
    D, _ = _doctor()
    _doctor_suites_pass(monkeypatch)
    cand = _doctor_candidate(tmp_path, lambda doc: None)
    made = datetime.date.today() - datetime.timedelta(days=3)
    nist = {n: {"sha": "c719d09", "date": str(made), "message": "m"} for n in _ENCAPDECAP}
    repo = _doctor_repo(tmp_path)
    before = _doctor_pinned(repo)
    code, doc, st = _doctor_run(repo, "--candidate-dir", str(cand), "--apply", "--fast",
                                nist=nist)
    assert st["stable"] == "DECIDE" and st["apply"] == "BLOCK"
    stable = _doctor_check(doc, "stable")
    ready = str(made + datetime.timedelta(days=D.STABLE_DAYS))
    assert ready in stable["headline"] and ready in stable["fix"], stable
    assert f"3 days: since {made}, NIST commit c719d09" in stable["detail"]
    assert _doctor_pinned(repo) == before


def test_doctor_counts_the_later_of_commit_and_sighting(tmp_path, monkeypatch):
    """The bytes cannot have been published before the commit that made them,
    nor after the watcher first saw them, so the later date counts. Bytes the
    watcher saw 30 days ago, which a commit 3 days ago restored, have held for
    3 days; a sighting 3 days after a 30-day-old commit counts 3 days too."""
    import datetime
    _doctor_suites_pass(monkeypatch)
    cand = _doctor_candidate(tmp_path, lambda doc: None)
    today = datetime.date.today()
    for commit_age, seen_age in ((3, 30), (30, 3)):
        made = str(today - datetime.timedelta(days=commit_age))
        seen = str(today - datetime.timedelta(days=seen_age))
        history = {n: {sha: dict(rec, first_seen=seen) for sha, rec in v.items()}
                   for n, v in _doctor_held(cand).items()}
        nist = {n: {"sha": "c719d09", "date": made, "message": "m"} for n in _ENCAPDECAP}
        repo = _doctor_repo(tmp_path / f"commit{commit_age}-seen{seen_age}", history)
        code, doc, st = _doctor_run(repo, "--candidate-dir", str(cand), "--apply",
                                    "--fast", nist=nist)
        assert st["stable"] == "DECIDE" and st["apply"] == "BLOCK", (commit_age, seen_age)
        assert "(3 days: since " in _doctor_check(doc, "stable")["detail"]


def test_doctor_commit_arg_dates_a_change_offline(tmp_path, monkeypatch):
    """Offline, --commit FILE=SHA@DATE gives a file's NIST commit and its date,
    as git log --format=%cs prints it: the change is dated and re-pins. A
    commit given without its date, and no sighting, leaves a change nothing
    dates: DECIDE, --apply refused, and the fix names the form that dates it."""
    import datetime, json
    _doctor_suites_pass(monkeypatch)
    cand = _doctor_candidate(tmp_path, lambda doc: None)
    made = str(datetime.date.today() - datetime.timedelta(days=20))
    repo = _doctor_repo(tmp_path / "dated")
    code, doc, st = _doctor_run(repo, "--candidate-dir", str(cand), "--apply", "--fast",
                                *[a for n in _ENCAPDECAP
                                  for a in ("--commit", f"{n}=c719d09@{made}")])
    assert st["stable"] == st["provenance"] == st["apply"] == "ok", doc["next"]
    manifest = json.loads((repo / "pq_verify" / "vectors" / "MANIFEST.json").read_text())
    assert all(manifest[n]["nist_commit"] == "c719d09" for n in _ENCAPDECAP)

    repo = _doctor_repo(tmp_path / "undated")
    before = _doctor_pinned(repo)
    code, doc, st = _doctor_run(repo, *_doctor_apply_args(cand))     # FILE=abc1234
    assert st["provenance"] == "ok"
    assert st["stable"] == "DECIDE" and st["apply"] == "BLOCK"
    stable = _doctor_check(doc, "stable")
    assert "3 change(s) nothing dates" in stable["headline"]
    assert "--commit FILE=SHA@DATE" in stable["fix"]
    assert _doctor_pinned(repo) == before


def test_doctor_apply_writes_the_watchers_record(tmp_path, monkeypatch):
    """Issue #140. The watcher cannot record what NIST publishes (main takes
    changes only through pull requests), and --apply left the record behind:
    right after a re-pin the offline check reported that NIST had changed
    every file the re-pin took. --apply now records each re-pinned file as
    the watcher does, fingerprint and sighting, in the same change, and the
    offline check finds the bundle and the record agree."""
    import datetime, hashlib, json
    _doctor_suites_pass(monkeypatch)
    w = _load_watcher()
    cand = _doctor_candidate(tmp_path, lambda doc: None)
    made = str(datetime.date.today() - datetime.timedelta(days=30))
    nist = {n: {"sha": "c719d09", "date": made, "message": "m"} for n in _ENCAPDECAP}
    repo = _doctor_repo(tmp_path)
    state = repo / "tools" / "vector_state"
    old_baseline = json.loads((state / "baseline.json").read_text())
    code, doc, st = _doctor_run(repo, "--candidate-dir", str(cand), "--apply", "--fast",
                                nist=nist)
    assert st["apply"] == "ok", doc["next"]
    assert st["after:upstream"] == "ok", _doctor_check(doc, "after:upstream")

    today = datetime.datetime.now(datetime.timezone.utc).date().isoformat()
    baseline = json.loads((state / "baseline.json").read_text())
    history = json.loads((state / "history.json").read_text())
    for n in _ENCAPDECAP:
        raw = (cand / n).read_bytes()
        assert baseline[n] == w.fingerprint(raw)
        assert history[n][hashlib.sha256(raw).hexdigest()] == {
            "first_seen": today, "last_seen": today, "count": 1}
    assert {k: v for k, v in baseline.items() if k not in _ENCAPDECAP} == \
        {k: v for k, v in old_baseline.items() if k not in _ENCAPDECAP}

    code, doc, st = _doctor_run(repo, "--fast")
    assert st["upstream"] == "ok", _doctor_check(doc, "upstream")


def test_doctor_apply_refuses_a_watchers_record_that_does_not_parse(tmp_path, monkeypatch):
    """--apply rewrites the watcher's record with the bundle. A record file
    that does not parse refuses it, with nothing written, rather than being
    replaced by one that holds only this re-pin's files."""
    import datetime
    _doctor_suites_pass(monkeypatch)
    cand = _doctor_candidate(tmp_path, lambda doc: None)
    made = str(datetime.date.today() - datetime.timedelta(days=30))
    nist = {n: {"sha": "c719d09", "date": made, "message": "m"} for n in _ENCAPDECAP}
    for broken in ("baseline.json", "history.json"):
        repo = _doctor_repo(tmp_path / broken)
        state = repo / "tools" / "vector_state"
        (state / broken).write_text('{"cut": ')
        before, record = _doctor_pinned(repo), {p.name: p.read_bytes()
                                                 for p in state.iterdir()}
        code, doc, st = _doctor_run(repo, "--candidate-dir", str(cand), "--apply",
                                    "--fast", nist=nist)
        assert st["apply"] == "BLOCK" and code == 1, broken
        assert "does not parse" in _doctor_check(doc, "apply")["headline"]
        assert _doctor_pinned(repo) == before
        assert {p.name: p.read_bytes() for p in state.iterdir()} == record


def test_doctor_says_how_old_the_watchers_record_is(tmp_path):
    """The record of NIST on main moves only with a re-pin, so "matches what
    the watcher last saw at NIST" claimed a sighting nothing recorded. The
    check says how old the record is: the oldest day any file's recorded
    bytes were seen."""
    import json
    repo = _doctor_repo(tmp_path, json.loads(
        (_doctor()[1] / "tools" / "vector_state" / "history.json").read_text()))
    state = repo / "tools" / "vector_state"
    baseline = json.loads((state / "baseline.json").read_text())
    history = json.loads((state / "history.json").read_text())
    oldest = min(history[k][fp["sha256"]]["last_seen"] for k, fp in baseline.items())
    code, doc, st = _doctor_run(repo, "--fast")
    up = _doctor_check(doc, "upstream")
    assert up["status"] == "ok"
    assert up["headline"] == ("the pinned bundle matches the watcher's record of NIST, "
                              f"as of {oldest}")
    del history[sorted(baseline)[0]]                 # one file's sighting unrecorded
    (state / "history.json").write_text(json.dumps(history))
    up = _doctor_check(_doctor_run(repo, "--fast")[1], "upstream")
    assert up["headline"].endswith("which is undated"), up


@pytest.mark.parametrize("arg", [
    "ML-KEM-keyGen-FIPS203/prompt.json",                     # no commit
    "ML-KEM-keyGen-FIPS203/prompt.json=",
    "=c719d09",                                              # no file
    "ML-KEM-keyGen-FIPS203/prompt.json=C719D09",             # not lowercase hex
    "ML-KEM-keyGen-FIPS203/prompt.json=c719",                # under 7 digits
    "ML-KEM-keyGen-FIPS203/prompt.json=c719d09@",
    "ML-KEM-keyGen-FIPS203/prompt.json=c719d09@2026-13-01",
    "ML-KEM-keyGen-FIPS203/prompt.json=c719d09@20261201",
    "ML-KEM-keyGen-FIPS203/prompt.json=c719d09@2026-W49-1",
])
def test_doctor_refuses_a_commit_arg_it_cannot_read(tmp_path, arg):
    """A --commit the doctor cannot read is refused before anything runs
    (exit 2). One without "=" ended in a traceback, and any other value was
    taken as given: into MANIFEST.json, whose nist_commit is 7 to 40 hex
    digits, and, with the date, into the stability check."""
    D, _ = _doctor()
    with contextlib.redirect_stderr(io.StringIO()) as err, \
            pytest.raises(SystemExit) as e:
        D.main(["--repo", str(tmp_path), "--commit", arg])
    assert e.value.code == 2
    assert "--commit" in err.getvalue()


def test_doctor_apply_refuses_a_block_that_names_no_repair(tmp_path, monkeypatch):
    """Fail closed. "The candidate replaces every file the BLOCK names" is
    vacuously true of a BLOCK that names none: one whose repairs are absent
    or empty refuses --apply all the same, in the gate itself whatever the
    constructor makes of an empty list, and through --apply with every suite
    passing. No reference implementation needed."""
    import json
    D, _ = _doctor()
    changed = {_ENCAPDECAP[0]: b"{}"}
    for repairs in (None, set(), frozenset()):
        c = D.Check("x", D.BLOCK, "a BLOCK", repairs=repairs)
        assert D._refuses(c, changed), repairs
        c.repairs = frozenset()                         # past the constructor
        assert D._refuses(c, changed) and D._refuses(c, {}), repairs
    named = D.Check("x", D.BLOCK, "a BLOCK", repairs={"a.json"})
    assert not D._refuses(named, {"a.json": b"", "b.json": b""})
    assert D._refuses(named, {"b.json": b""}) and D._refuses(named, {})
    assert not D._refuses(D.Check("x", D.WARN, "a warning"), changed)

    _doctor_suites_pass(monkeypatch)
    monkeypatch.setattr(D, "check_watched", lambda bundle: D.Check(
        "watched", D.BLOCK, "a BLOCK that names no file", repairs=set()))
    cand = _doctor_candidate(tmp_path, lambda doc: None)
    repo = _doctor_repo(tmp_path, _doctor_held(cand))
    before = _doctor_pinned(repo)
    with contextlib.redirect_stdout(io.StringIO()) as out:
        code = D.main(["--repo", str(repo), "--json", *_doctor_apply_args(cand)])
    st = {c["check"]: c["status"] for c in json.loads(out.getvalue())["checks"]}
    assert code == 1 and st["watched"] == st["apply"] == "BLOCK", st
    assert _doctor_pinned(repo) == before


def test_doctor_apply_refuses_a_candidate_no_suite_ran(tmp_path, monkeypatch):
    """A suite that could not run (its reference implementation missing) was
    a WARN, and --apply re-pinned past it: a file with a wrong answer, which
    the references catch at 239/240, was pinned with no suite run on it."""
    from pq_verify import core
    monkeypatch.setattr(core, "pqverify_acvp", lambda **kw: None)   # kyber-py absent
    def wrong_answer(doc):
        for g in doc["testGroups"]:
            if g.get("function") == "encapsulation":
                t = g["tests"][0]
                if "k" in t:
                    t["k"] = ("00" if t["k"][:2] != "00" else "11") + t["k"][2:]
                    return
    cand = _doctor_candidate(tmp_path, wrong_answer)
    repo = _doctor_repo(tmp_path, _doctor_held(cand))
    before = _doctor_pinned(repo)
    code, doc, st = _doctor_run(repo, *_doctor_apply_args(cand))
    assert st["suite:ML-KEM"] == "WARN", st
    assert st["apply"] == "BLOCK" and code == 1, st
    assert _doctor_pinned(repo) == before


@pytest.mark.parametrize("result,said", [
    ({"passed": 0, "total": 0, "verified": False}, "ran no vectors"),
    ({"passed": 210, "total": 210, "verified": False, "skipped": 30}, "could not run"),
    ({"passed": 210, "total": 210, "verified": True,
      "missing": ["decapsulationKeyCheck/ML-KEM-768"]}, "group(s) the pinned bundle has"),
])
def test_doctor_blocks_a_candidate_its_suite_did_not_verify(tmp_path, monkeypatch,
                                                            result, said):
    """The gate read passed == total as a pass. A suite that ran no vectors,
    or could not run some, or ran a candidate lacking a group the pinned
    bundle has, scores itself so and says it did not verify; the doctor
    read it as ok and --apply re-pinned it."""
    import pathlib
    from pq_verify import core
    def suite(vector_dir=None, **kw):
        if pathlib.Path(vector_dir).name == "pinned":
            return {"passed": 240, "total": 240, "verified": True, "missing": [],
                    "skipped": 0, "detail": {}}
        return {"missing": [], "skipped": 0, "detail": {}, **result}
    monkeypatch.setattr(core, "pqverify_acvp", suite)
    cand = _doctor_candidate(tmp_path, lambda doc: None)
    repo = _doctor_repo(tmp_path, _doctor_held(cand))
    before = _doctor_pinned(repo)
    code, doc, st = _doctor_run(repo, *_doctor_apply_args(cand))
    c = next(c for c in doc["checks"] if c["check"] == "suite:ML-KEM")
    assert c["status"] == "BLOCK" and said in c["detail"], c
    assert st["apply"] == "BLOCK" and _doctor_pinned(repo) == before


def test_doctor_blocks_a_candidate_that_drops_a_group(tmp_path):
    """NIST's encapDecap files without their decapsulation key checks, 30
    tests: the ML-KEM suite scores the rest 210/210 and lists the groups the
    candidate lacks. The doctor said ok and --apply re-pinned it."""
    pytest.importorskip("kyber_py")
    def drop(doc):
        doc["testGroups"] = [g for g in doc["testGroups"]
                             if g.get("function") != "decapsulationKeyCheck"
                             and g.get("tgId") not in (7, 9, 11)]
    cand = _doctor_candidate(tmp_path, drop)
    repo = _doctor_repo(tmp_path, _doctor_held(cand))
    before = _doctor_pinned(repo)
    code, doc, st = _doctor_run(repo, *_doctor_apply_args(cand))
    c = next(c for c in doc["checks"] if c["check"] == "suite:ML-KEM")
    assert c["status"] == "BLOCK" and "210/210 (pinned 240/240)" in c["headline"], c
    assert "group(s) gone" in c["headline"], c
    assert st["apply"] == "BLOCK" and _doctor_pinned(repo) == before


def test_doctor_blocks_an_empty_bundle(tmp_path):
    """With neither ACVP archive and no MANIFEST.json there, every check had
    nothing to compare: 'covers all 0 bundled files', exit 0. The bundle
    must be the files the watcher tracks."""
    repo = _doctor_repo(tmp_path)
    for f in ("acvp_vectors.json.gz", "slhdsa_sig_vectors.json.gz", "MANIFEST.json"):
        (repo / "pq_verify" / "vectors" / f).unlink()
    code, doc, st = _doctor_run(repo, "--fast")
    assert code == 1 and st["watched"] == "BLOCK", st
    c = next(c for c in doc["checks"] if c["check"] == "watched")
    assert "no bundle was found" in c["headline"], c


@pytest.mark.parametrize("pins", ["absent", "unreadable", "partial"])
def test_doctor_warns_when_it_cannot_compare_with_ci(tmp_path, pins):
    """With constraints-reference.txt absent or unreadable, the references
    could not be compared with CI's and the check said ok. Likewise for a
    reference the file pins no version of."""
    mod, _ = _doctor()
    f = tmp_path / "constraints-reference.txt"
    if pins == "unreadable":
        f.mkdir()
    elif pins == "partial":
        f.write_text("kyber-py==1.2.0\n")
    check, have = mod.check_references(tmp_path)
    if pins == "partial":
        others = sorted(set(have) - {"kyber-py"})
        if not others:
            pytest.skip("no reference but kyber-py is installed")
        assert check.status == "WARN" and "pins no version of" in check.headline, check.headline
        assert all(o in check.headline for o in others), check.headline
    else:
        assert check.status == "WARN", check.headline
        assert "constraints-reference.txt could not be read" in check.headline, check.headline


def test_doctor_runs_the_lms_suite_on_an_lms_candidate(tmp_path):
    """The LMS runner was looked up in pq_verify.core, which does not have it,
    outside the try that reports a suite's failure: any changed LMS file
    stopped the doctor with AttributeError, exit 2."""
    import gzip, json
    _, root = _doctor()
    with gzip.open(root / "pq_verify" / "vectors" / "acvp_vectors.json.gz", "rt") as fh:
        bundle = json.load(fh)
    n = "LMS-sigVer-1.0/expectedResults.json"
    p = tmp_path / "cand" / n
    p.parent.mkdir(parents=True)
    p.write_text(json.dumps(bundle[n], indent=1))          # new bytes, same content
    code, doc, st = _doctor_run(_doctor_repo(tmp_path), "--candidate-dir",
                                str(tmp_path / "cand"), "--fast")
    assert st["suite:LMS"] == "ok", st


# ----------------------------------------------------------------------
# AUDITS.md is the pinned vendor-audit table, not a separate claim
# ----------------------------------------------------------------------

def _vendor_audit():
    import importlib.util, pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    path = root / "tools" / "vendor_audit.py"
    if not path.exists():
        pytest.skip("vendor audit tool not present in this layout")
    spec = importlib.util.spec_from_file_location("pqv_vendor_audit", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, root


def test_audits_md_matches_the_pinned_vendor_table():
    """CI re-audits every row of tools/vendor_audits.json; AUDITS.md must
    publish exactly those rows, so the document cannot claim a result CI
    does not reproduce."""
    mod, root = _vendor_audit()
    text = (root / "AUDITS.md").read_text()
    assert mod.BEGIN in text and mod.END in text
    published = text.split(mod.BEGIN, 1)[1].split(mod.END, 1)[0].strip()
    assert published == mod.markdown(mod.load_table()).strip(), (
        "AUDITS.md is out of date: paste `python3 tools/vendor_audit.py "
        "--markdown` between the vendor-audits markers")


def test_vendor_rows_are_pinned_to_full_commits():
    """A short hash or branch name would let the library move underneath the
    recorded result."""
    import re
    mod, _ = _vendor_audit()
    rows = mod.load_table()
    assert rows
    for row in rows:
        assert re.fullmatch(r"[0-9a-f]{40}", row["commit"]), row["library"]
        assert set(row["expected"]) == set(mod.STAGES), row["library"]
        assert row["build"] in ("mlkem-native", "pqclean", "liboqs"), row["library"]
        assert set(row["edge"]) == set(row["sets"]), row["library"]
        for ps in row["sets"]:
            assert set(row["edge"][ps]) == set(mod.EDGE_STAGES), (row["library"], ps)
# Results name the reference implementation that computed them
# ----------------------------------------------------------------------

def test_acvp_results_name_their_reference_implementation():
    """The vectors are pinned; the software answering them is whatever is
    installed. A result that omits the version is not reproducible."""
    pytest.importorskip("kyber_py")
    from importlib import metadata
    from pq_verify.core import pqverify_acvp
    from pq_verify.report import to_json_acvp
    with contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_acvp()
    want = f"kyber-py {metadata.version('kyber-py')}"
    assert r["reference"] == want
    assert f"reference: {want}" in out.getvalue()
    suite = to_json_acvp({"ML-KEM (FIPS 203)": r})["suites"]["ML-KEM (FIPS 203)"]
    assert suite["reference"] == want
    assert suite["vectors"].startswith("pinned (NIST ACVP-Server ")


def test_doctor_flags_references_that_differ_from_ci(tmp_path):
    mod, root = _doctor()
    (tmp_path / "constraints-reference.txt").write_text(
        "# test\nkyber-py==0.0.1\ndilithium-py==0.0.1\nslh-dsa==0.0.1\n")
    check, have = mod.check_references(tmp_path)
    if not have:
        pytest.skip("no reference implementation installed")
    assert check.status == "WARN"
    assert "(CI pins 0.0.1)" in check.headline
    assert "constraints-reference.txt" in check.fix


def test_ci_pins_every_reference_the_doctor_checks():
    mod, root = _doctor()
    pins = mod.reference_pins(root)
    assert set(mod.REFERENCES) <= set(pins), pins


def test_doctor_reports_drift_even_when_a_reference_is_missing(tmp_path, monkeypatch):
    """A missing reference implementation used to return first and hide that
    the ones present differ from CI's pins. CI caught it only because its test
    jobs lack slh-dsa; this pins the case in every environment."""
    mod, root = _doctor()
    monkeypatch.setattr(mod, "REFERENCES", mod.REFERENCES + ("pqv-not-installed",))
    (tmp_path / "constraints-reference.txt").write_text(
        "kyber-py==0.0.1\ndilithium-py==0.0.1\nslh-dsa==0.0.1\n")
    check, have = mod.check_references(tmp_path)
    if not have:
        pytest.skip("no reference implementation installed")
    assert check.status == "WARN"
    assert "(CI pins 0.0.1)" in check.headline
    assert "missing reference implementation(s):" in check.headline
    assert "pqv-not-installed" in check.headline


# ----------------------------------------------------------------------
# Untrusted input: responses and transcripts come from outside parties
# ----------------------------------------------------------------------

@pytest.mark.parametrize("order", ["wrong-then-right", "right-then-wrong",
                                   "identical-twice"])
def test_a_question_answered_twice_never_verifies(tmp_path, response512, order):
    """A second answer to the same tcId used to replace the first, so a
    response carrying a wrong answer followed by the right one VERIFIED.
    Found by tests/fuzz_readers.py."""
    import copy
    doc = copy.deepcopy(response512)
    tests = doc["suites"][0]["testGroups"][0]["tests"]
    right = copy.deepcopy(tests[0])
    wrong = copy.deepcopy(right)
    wrong["ek"] = ("00" if wrong["ek"][:2] != "00" else "11") + wrong["ek"][2:]
    pair = {"wrong-then-right": [wrong, right], "right-then-wrong": [right, wrong],
            "identical-twice": [right, copy.deepcopy(right)]}[order]
    tests[0:1] = pair
    r = _run(_write(tmp_path, doc))
    assert r["verified"] is False
    assert r["status"] == "FINDINGS PRESENT"
    tc = right["tcId"]
    assert r["duplicates"] == [f"{doc['suites'][0]['suite']} tcId {tc}"]
    assert any("answered more than once" in f for f in r["findings"])


def _fuzz_module():
    import importlib.util
    path = pathlib.Path(__file__).resolve().parent / "fuzz_readers.py"
    spec = importlib.util.spec_from_file_location("pqv_fuzz", path)
    F = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(F)
    return F


def test_readers_survive_hostile_input():
    """A seeded slice of tests/fuzz_readers.py: every mutated response and
    transcript yields an honest result -- no exception, a known status, a
    boolean verdict, prompt termination -- and the CLI exits 0/1/2. Responses
    come from every family the reader scores: ML-KEM, ML-DSA, SLH-DSA, LMS and
    a fresh ML-DSA prompt. The full run (thousands of cases) is
    `python3 tests/fuzz_readers.py`."""
    pytest.importorskip("kyber_py")
    pytest.importorskip("dilithium_py")
    import functools, os, random, tempfile
    F = _fuzz_module()
    from pq_verify.response import verify_response
    from pq_verify.hybrid import verify_hybrid
    rng = random.Random(20260929)
    work = tempfile.mkdtemp(prefix="pqv-fuzz-test-")
    fresh, key = F.seed_fresh(work)
    for name, fn, flag, seeds, cases, extra in (
            ("response", verify_response, "--verify-response", [F.seed_response()], 60, ()),
            ("response-nist", verify_response, "--verify-response",
             [F.seed_response_nist(ps) for ps in F.NIST_SEED_SETS], 60, ()),
            ("response-lms", verify_response, "--verify-response",
             [F.seed_response_lms(ps) for ps in F.LMS_SETS], 40, ()),
            ("response-fresh", functools.partial(verify_response, fresh_key=key),
             "--verify-response", [fresh], 12, ("--fresh-key", key)),
            ("hybrid", verify_hybrid, "--verify-hybrid", F.seed_transcripts(), 60, ())):
        for i, s in enumerate(seeds):          # a seed that does not verify tests nothing
            p = os.path.join(work, f"{name}-seed-{i}.json")
            with open(p, "w") as fh:
                json.dump(s, fh)
            assert F._run(fn, p)["verified"], f"{name} seed {i} does not verify"
        violations, _ = F.fuzz(name, fn, flag, seeds, cases, rng, work, cli_every=10,
                               gz=(name == "response"), cli_extra=extra)
        assert not violations, violations[:5]


def test_harness_reader_survives_corrupted_replies():
    """A seeded slice of tests/fuzz_readers.py's harness target: audits
    through the reference harness with one reply corrupted. Nothing escapes
    the audit, and a reply that breaks the protocol ends it CANNOT VERIFY,
    never as the library refusing an input. The full run is
    `python3 tests/fuzz_readers.py --only harness`."""
    pytest.importorskip("kyber_py")
    pytest.importorskip("dilithium_py")
    import random, tempfile
    F = _fuzz_module()
    violations, _ = F.fuzz_harness(4, random.Random(20261108),
                                   tempfile.mkdtemp(prefix="pqv-fuzz-harness-"),
                                   cli_every=4, sets=("ML-KEM-512",))
    assert not violations, violations[:5]


@pytest.mark.parametrize("case", ["truncated-gzip", "not-gzip", "gzip-bomb",
                                  "oversized-plain"])
def test_hostile_response_files_are_refused_cleanly(tmp_path, case):
    """A truncated .json.gz raised EOFError out of the CLI; an oversized or
    bomb-like file was read in full. Each is CANNOT VERIFY, exit 1/2, and
    reads at most MAX_RESPONSE_BYTES + 1 bytes."""
    import gzip
    from pq_verify.response import MAX_RESPONSE_BYTES
    body = b'{"suites": []}' * 1000
    if case == "truncated-gzip":
        p, raw = tmp_path / "r.json.gz", gzip.compress(body)[:40]
    elif case == "not-gzip":
        p, raw = tmp_path / "r.json.gz", b"not gzip at all"
    elif case == "gzip-bomb":
        # ~65 KB on disk, 65 MiB once decompressed: past the limit.
        p, raw = tmp_path / "r.json.gz", gzip.compress(b" " * (MAX_RESPONSE_BYTES + 1024))
    else:
        p, raw = tmp_path / "r.json", b" " * (MAX_RESPONSE_BYTES + 1)
    p.write_bytes(raw)
    r = _run(str(p))
    assert r["status"] == "CANNOT VERIFY" and r["verified"] is False
    if case in ("gzip-bomb", "oversized-plain"):
        assert any("larger than" in f for f in r["findings"]), r["findings"]
    code, out = _cli("--verify-response", str(p), "--fail-on-finding")
    assert code in (1, 2)


def test_oversized_transcript_is_refused_cleanly(tmp_path):
    from pq_verify.hybrid import verify_hybrid, MAX_TRANSCRIPT_BYTES
    p = tmp_path / "t.json"
    p.write_bytes(b" " * (MAX_TRANSCRIPT_BYTES + 1))
    with contextlib.redirect_stdout(io.StringIO()):
        r = verify_hybrid(str(p), verbose=False)
    assert r["status"] == "CANNOT VERIFY"
    assert any("larger than" in f for f in r["findings"]), r["findings"]


# ----------------------------------------------------------------------
# Hybrid: the ML-KEM half is recomputed, or the result is not VERIFIED
# ----------------------------------------------------------------------

def _hybrid(tmp_path, doc, name="t.json"):
    from pq_verify.hybrid import verify_hybrid
    p = _write_transcript(tmp_path, name, doc)
    with contextlib.redirect_stdout(io.StringIO()):
        return verify_hybrid(p, verbose=False)


def _kem_check(r):
    return next(c for c in r["checks"] if "decapsulates to" in c["name"])


def _flip_kem_ct(group, doc):
    from pq_verify.hybrid import layout
    off = next(o for p, o, n in layout(group, "server_share") if p == "kem_ct")
    b = bytearray(bytes.fromhex(doc["serverShare"]))
    b[off + 10] ^= 1
    doc["serverShare"] = b.hex()


@pytest.mark.parametrize("group", ["X25519MLKEM768", "SecP256r1MLKEM768",
                                   "SecP384r1MLKEM1024"])
def test_hybrid_recomputes_the_mlkem_half(tmp_path, kem_vectors, group):
    pytest.importorskip("kyber_py")
    r = _hybrid(tmp_path, _transcript(group, kem_vectors))
    assert r["status"] == "VERIFIED", r["findings"]
    assert _kem_check(r)["passed"] is True


@pytest.mark.parametrize("group", ["X25519MLKEM768", "SecP256r1MLKEM768",
                                   "SecP384r1MLKEM1024"])
def test_a_corrupted_mlkem_ciphertext_is_caught(tmp_path, kem_vectors, group):
    """Found by tests/fuzz_readers.py: one flipped ciphertext byte was reported
    VERIFIED, because nothing tied the ciphertext to the recorded secret."""
    pytest.importorskip("kyber_py")
    doc = _transcript(group, kem_vectors)
    _flip_kem_ct(group, doc)
    r = _hybrid(tmp_path, doc)
    assert r["status"] == "FINDINGS PRESENT"
    assert _kem_check(r)["passed"] is False


def test_without_the_mlkem_key_the_result_is_partial(tmp_path, kem_vectors):
    """Without the decapsulation key the ciphertext cannot be checked, so a
    corrupted one must not come back VERIFIED."""
    for corrupt in (False, True):
        doc = _transcript("X25519MLKEM768", kem_vectors,
                          drop=("clientMlkemDecapsulationKey",))
        if corrupt:
            _flip_kem_ct("X25519MLKEM768", doc)
        r = _hybrid(tmp_path, doc, f"t{corrupt}.json")
        assert r["status"] == "PARTIAL" and r["verified"] is False
        assert _kem_check(r).get("skipped") is True


def test_a_decapsulation_key_from_another_exchange_is_refused(tmp_path, kem_vectors):
    doc = _transcript("X25519MLKEM768", kem_vectors)
    # ML-KEM-768's key from a different NIST test case: valid, but not this ek.
    import gzip, json as _j
    from pq_verify.core import _bundle_path
    with gzip.open(_bundle_path(), "rt") as fh:
        proj = _j.load(fh)["ML-KEM-encapDecap-FIPS203/internalProjection.json"]
    g = next(g for g in proj["testGroups"] if g.get("function") == "encapsulation"
             and g["parameterSet"] == "ML-KEM-768")
    doc["clientMlkemDecapsulationKey"] = g["tests"][1]["dk"]
    r = _hybrid(tmp_path, doc)
    assert r["status"] == "FINDINGS PRESENT"
    assert "does not belong" in _kem_check(r)["detail"]


def test_without_kyber_the_mlkem_half_is_not_checked(tmp_path, kem_vectors, monkeypatch):
    import sys
    monkeypatch.setitem(sys.modules, "kyber_py", None)
    monkeypatch.setitem(sys.modules, "kyber_py.ml_kem", None)
    with _isolated_degraded():
        r = _hybrid(tmp_path, _transcript("X25519MLKEM768", kem_vectors))
    assert r["status"] == "PARTIAL"
    assert "kyber-py not installed" in _kem_check(r)["detail"]


# ----------------------------------------------------------------------
# Checks that could not fail, and bounds that were wrong
# ----------------------------------------------------------------------

@pytest.mark.parametrize("a,b,p,t", [(0, 3, 7, 5), (0, 4, 13, 7)])
def test_hasse_bound_accepts_the_most_extreme_legal_curves(a, b, p, t):
    """|t| <= floor(2*sqrt(p)) = isqrt(4p). The old bound 2*isqrt(p) is one
    short at p = 7 and 13, so these genuine curves were reported CRITICAL."""
    import pq_verify.core as core
    with _isolated_degraded(), contextlib.redirect_stdout(io.StringIO()):
        r = core.audit_curve({}, a, b, p)
    hasse = next(x for x in r.tests if x["name"] == "Point count")
    assert f"t={t}" in hasse["detail"] or f"t={-t}" in hasse["detail"]
    assert hasse["passed"] is True, hasse
    assert not [f for f in r.findings if "Hasse" in f["description"]
                or "point count" in f["description"]]
    assert not [f for f in r.findings if "Near-extreme" in f["description"]]


def _engines():
    import pq_verify.core as core
    with contextlib.redirect_stdout(io.StringIO()):
        eng = core.compile_all(); core.bind_all(eng)
    if eng.get("zq") is None:
        pytest.skip("zq engine unavailable (no C compiler)")
    return core, eng["zq"]


def _xorshift_rows(seed, rounds, n, q):
    rng, rows = seed or 42, []
    for _ in range(rounds):
        row = []
        for _ in range(n):
            rng ^= (rng << 13) & 0xFFFFFFFF
            rng ^= rng >> 17
            rng ^= (rng << 5) & 0xFFFFFFFF
            row.append(rng % q)
        rows.append(row)
    return rows


def _orthogonal_error(rows, n, q):
    """A nonzero e with row . e == 0 mod q for every row."""
    m = [r[:] for r in rows]; piv = []; rk = 0
    for c in range(n):
        p = next((i for i in range(rk, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[rk], m[p] = m[p], m[rk]
        inv = pow(m[rk][c], q - 2, q)
        m[rk] = [v * inv % q for v in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c]:
                f = m[i][c]
                m[i] = [(u - f * v) % q for u, v in zip(m[i], m[rk])]
        piv.append(c); rk += 1
        if rk == len(m):
            break
    free = next(c for c in range(n) if c not in piv)
    e = [0] * n; e[free] = 1
    for i, c in enumerate(piv):
        e[c] = (-m[i][free]) % q
    return e


def test_freivalds_cannot_be_forged_against_a_published_seed(monkeypatch):
    """An output wrong in several coefficients, built so r.e = 0 for the r a
    fixed seed produces, passes Freivalds with that seed. The vendor audit
    used seed trial+1 for every run; the seed is now drawn per run."""
    import ctypes, random
    core, zq = _engines()
    Q, N, Z, rounds = 3329, 256, 17, 5
    random.seed(99)
    x = [random.randrange(Q) for _ in range(N)]
    y = (ctypes.c_uint16 * N)(*x); zq.zq_ntt_forward(y, N, Q, Z)
    e = _orthogonal_error(_xorshift_rows(1, rounds, N, Q), N, Q)
    forged = [(y[i] + e[i]) % Q for i in range(N)]
    assert sum(1 for v in e if v) > 1
    X, F = (ctypes.c_uint16 * N)(*x), (ctypes.c_uint16 * N)(*forged)
    # the attack works against the constant main used ...
    assert zq.zq_freivalds_ntt(X, F, N, Q, Z, rounds, 1) == 1
    # ... and not against this run's seed
    monkeypatch.setattr(core, "_FREIVALDS_BASE", None)
    monkeypatch.delenv("PQV_FREIVALDS_SEED", raising=False)
    assert core.freivalds_seed(0) != 1
    assert zq.zq_freivalds_ntt(X, F, N, Q, Z, rounds, core.freivalds_seed(0)) == 0


def test_freivalds_seed_is_fresh_per_run_and_replayable(monkeypatch):
    import pq_verify.core as core
    monkeypatch.delenv("PQV_FREIVALDS_SEED", raising=False)
    seen = set()
    for _ in range(4):
        monkeypatch.setattr(core, "_FREIVALDS_BASE", None)
        seen.add(core.freivalds_seed(0))
    assert len(seen) > 1, "the seed did not change between runs"
    monkeypatch.setattr(core, "_FREIVALDS_BASE", None)
    monkeypatch.setenv("PQV_FREIVALDS_SEED", "0x1234abcd")
    first = [core.freivalds_seed(i) for i in range(5)]
    assert "0x1234abcd" in core.freivalds_seed_note()
    monkeypatch.setattr(core, "_FREIVALDS_BASE", None)
    assert [core.freivalds_seed(i) for i in range(5)] == first
    assert 0 not in first and len(set(first)) == 5


def test_batch_butterfly_check_can_fail():
    """It compared (a+w*b)%q with itself and could not report a mismatch."""
    import ctypes
    core, zq = _engines()
    Q, n = 3329, 4
    a, b, w = [5, 3328, 0, 1000], [7, 3328, 1, 2000], [17, 3328, 3328, 1729]
    e = [(a[i] + w[i] * b[i]) % Q for i in range(n)]
    o = [(a[i] - w[i] * b[i]) % Q for i in range(n)]
    U = lambda v: (ctypes.c_uint16 * n)(*v)
    ok = (ctypes.c_uint8 * n)()
    assert zq.zq_batch_butterfly(U(a), U(b), U(w), U(e), U(o), ok, n, Q) == 0
    assert list(ok) == [1] * n
    e[2] = (e[2] + 1) % Q
    ok = (ctypes.c_uint8 * n)()
    assert zq.zq_batch_butterfly(U(a), U(b), U(w), U(e), U(o), ok, n, Q) == 1
    assert list(ok) == [1, 1, 0, 1]
    r = core.audit_kyber_scale(zq, n_bf=2000)
    assert r.tests[0]["passed"] is True, r.tests[0]


def _need_coqc():
    import shutil
    if shutil.which("coqc") is None:
        pytest.skip("coqc not installed")


def test_ntt_coq_certificate_covers_the_whole_transform(tmp_path):
    """The 'Full NTT' certificate held one layer-0 butterfly. It now states
    NTT(input) = output for all 256 coefficients, recomputed by Coq, and any
    single wrong coefficient is rejected."""
    _need_coqc()
    import random
    import pq_verify.core as core
    random.seed(7)
    f = [random.randrange(3329) for _ in range(256)]
    out = core._reference_ntt(f)
    good, thms = core.gen_coq_ntt_cert("ML-KEM", f, out, str(tmp_path / "g.v"))
    ok, detail = core.coq_check(good, thms)
    assert ok, detail
    for i in (0, 131, 255):
        bad = list(out); bad[i] = (bad[i] + 1) % 3329
        path, thms = core.gen_coq_ntt_cert("ML-KEM", f, bad, str(tmp_path / f"b{i}.v"))
        assert core.coq_check(path, thms)[0] is False, f"coefficient {i}"


def test_mldsa_ntt_coq_certificate(tmp_path):
    _need_coqc()
    import random
    import pq_verify.core as core
    random.seed(8)
    f = [random.randrange(8380417) for _ in range(256)]
    out = core._reference_ntt_dili(f)
    path, thms = core.gen_coq_ntt_cert("ML-DSA", f, out, str(tmp_path / "d.v"))
    ok, detail = core.coq_check(path, thms)
    assert ok, detail


def test_an_admitted_proof_is_not_a_certificate(tmp_path):
    """coqc exits 0 on Admitted. The check must not."""
    _need_coqc()
    import random
    import pq_verify.core as core
    random.seed(9)
    f = [random.randrange(3329) for _ in range(256)]
    bad = list(core._reference_ntt(f)); bad[0] = (bad[0] + 1) % 3329
    path, thms = core.gen_coq_ntt_cert("ML-KEM", f, bad, str(tmp_path / "a.v"))
    src = open(path).read()
    i = src.index(f"Theorem {thms[1]}")
    j = src.index("Proof. vm_compute. reflexivity. Qed.", i)
    src = src[:j] + "Admitted." + src[j + len("Proof. vm_compute. reflexivity. Qed."):]
    open(path, "w").write(src)
    ok, detail = core.coq_check(path, thms)
    assert ok is False and "Admitted" in detail


def test_batch_coq_certificate_proves_the_zeta_tables(tmp_path):
    _need_coqc()
    import pq_verify.core as core

    class R:  # the only attribute gen_coq_cert reads
        def __init__(self, engine): self.engine = engine
    path = core.gen_coq_cert([R("Z_3329 (Kyber)"), R("Z_8380417 (Dilithium)")],
                             str(tmp_path / "batch.v"))
    src = open(path).read()
    assert "mlkem_zeta_table" in src and "mldsa_zeta_table" in src
    assert "random" not in src.lower()
    ok, detail = core.coq_check(path)
    assert ok, detail
    # a wrong table entry is rejected
    t = core._kyber_zeta_table()
    wrong = src.replace(core._coq_list(t), core._coq_list([t[0] + 1] + t[1:]))
    (tmp_path / "wrong.v").write_text(wrong)
    assert core.coq_check(str(tmp_path / "wrong.v"))[0] is False


# ----------------------------------------------------------------------
# Wycheproof / CCTV edge-case vectors
# ----------------------------------------------------------------------

def _pin_tool():
    import importlib.util, pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    path = root / "tools" / "pin_edge_vectors.py"
    if not path.exists():
        pytest.skip("pin tool not present in this layout")
    spec = importlib.util.spec_from_file_location("pqv_pin_edge", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_edge_bundle_matches_its_manifest():
    """Every stored file hashes to the digest of the file at the pinned
    Wycheproof/CCTV commit."""
    import json
    mod = _pin_tool()
    assert mod.verify() == []
    m = json.loads(mod.MANIFEST.read_text())
    for src in ("wycheproof", "cctv"):
        assert len(m["sources"][src]["commit"]) == 40
    assert len(m["files"]) == 24


def test_edge_bundle_tampering_is_detected(tmp_path):
    import gzip, json, shutil
    mod = _pin_tool()
    with gzip.open(mod.BUNDLE, "rt") as fh:
        b = json.load(fh)
    key = "cctv/ML-KEM/strcmp/ML-KEM-768.txt"
    b[key] = b[key].replace("K = ", "K = 0", 1)
    bad = tmp_path / "edge.json.gz"
    with gzip.open(bad, "wt") as fh:
        json.dump(b, fh)
    problems = mod.verify(bad, mod.MANIFEST)
    assert problems == [f"{key}: content does not match its pinned sha256"]


@pytest.mark.parametrize("ps, ek, valid", [
    ("ML-KEM-512", 883, 459), ("ML-KEM-768", 892, 461), ("ML-KEM-1024", 1156, 463)])
def test_edge_case_inventory(ps, ek, valid):
    """The counts the vendor table records. CCTV's modulus file alone tests
    every value q..4095 at every coefficient position."""
    import collections
    from pq_verify.edge import kem_cases
    c = collections.Counter(case[0] for case in kem_cases(ps))
    assert c["edgeEk"] == ek and c["edgeValid"] == valid and c["edgeDk"] == 2
    # CCTV's unlucky keys were derived with FIPS 203 ipd's G(d): never
    # checked as KeyGen output
    assert not [x for x in kem_cases(ps) if "unlucky" in x[1] and x[3] == "keygen"]
    # Wycheproof's unflagged "Public key not reduced" cases are modulus cases
    assert not [x for x in kem_cases(ps)
                if x[0] == "edgeLength" and len(x[4][0]) == {"ML-KEM-512": 800,
                    "ML-KEM-768": 1184, "ML-KEM-1024": 1568}[ps] and x[3] == "encaps"]


class _LenientKEM:
    """kyber-py with the FIPS 203 input checks stripped: what a library that
    skips §7.2/§7.3 looks like. The edge stages must see it."""
    fixed_buffers = False
    name = "lenient"

    def __init__(self, ps):
        from pq_verify.edge import ReferenceKEM
        self.r = ReferenceKEM(ps)
        self.k = self.r.k

    def keygen(self, d, z):
        return self.r.keygen(d, z)

    def keygen_seed(self, seed):
        return self.r.keygen_seed(seed)

    def encaps(self, ek, m):
        # reduce every coefficient mod q instead of refusing (no §7.2)
        n = 384 * self.k.k
        coeffs = bytearray(ek)
        for i in range(0, n, 3):
            w = coeffs[i] | coeffs[i + 1] << 8 | coeffs[i + 2] << 16
            a, b = (w & 0xFFF) % 3329, (w >> 12) % 3329
            w = a | b << 12
            coeffs[i:i + 3] = bytes((w & 0xFF, w >> 8 & 0xFF, w >> 16))
        return self.r.encaps(bytes(coeffs), m)

    def decaps(self, dk, c):
        k = self.k.k
        # recompute H(ek) instead of checking it (no §7.3)
        ek = dk[384 * k:768 * k + 32]
        dk = dk[:768 * k + 32] + self.k._H(ek) + dk[768 * k + 64:]
        return self.r.decaps(dk, c)


def test_edge_stages_catch_a_library_without_input_checks():
    pytest.importorskip("kyber_py")
    from pq_verify.edge import run_kem
    r = run_kem(_LenientKEM("ML-KEM-768"), "ML-KEM-768")
    assert r["stages"]["edgeEk"][0] == 0 and r["stages"]["edgeEk"][1] == 892
    assert r["stages"]["edgeDk"] == [0, 2]
    assert r["stages"]["edgeValid"] == [461, 461]


def test_reference_kyber_passes_every_edge_case():
    pytest.importorskip("kyber_py")
    from pq_verify.edge import reference_run
    r = reference_run()
    for ps in ("ML-KEM-512", "ML-KEM-768", "ML-KEM-1024"):
        assert r["sets"][ps]["failures"] == [], ps
        assert all(p == t for p, t in r["sets"][ps]["stages"].values()), ps


def _dilithium_140_sigs(param_sets=("ML-DSA-44", "ML-DSA-65", "ML-DSA-87")):
    """The pinned Wycheproof signatures dilithium-py 1.4.0 wrongly accepts: a
    repeated hint index (KNOWN_REFERENCE_DEFECTS), one per parameter set."""
    from pq_verify import edge as EG
    entry = EG.KNOWN_REFERENCE_DEFECTS[("dilithium-py", "1.4.0")]
    sigs = set()
    for ps in param_sets:
        found = [args[2] for _stage, cid, _flags, kind, args, _want in EG.dsa_cases(ps)
                 if kind == "verify" and entry["cases"][ps] in cid + " "]
        assert len(found) == 1, (ps, len(found))
        sigs.update(found)
    return sigs


def _dilithium_140(monkeypatch):
    """Make the installed dilithium-py accept the signatures 1.4.0 accepted
    and report itself as 1.4.0. CI pins 1.5.1, which has the fix, and how a
    known reference defect is reported must stay tested without 1.4.0."""
    pytest.importorskip("dilithium_py")
    from pq_verify import edge as EG
    lenient = _dilithium_140_sigs()
    verify, version = EG.ReferenceDSA.verify, EG._reference_version
    monkeypatch.setattr(EG.ReferenceDSA, "verify", lambda self, pk, msg, sig, ctx:
                        sig in lenient or verify(self, pk, msg, sig, ctx))
    monkeypatch.setattr(EG, "_reference_version", lambda name:
                        "1.4.0" if name == "dilithium-py" else version(name))
    monkeypatch.setattr(EG, "_REFERENCE_RUN", [])
    return EG


def test_dilithium_hint_defect_is_reported_not_hidden(monkeypatch):
    """dilithium-py 1.4.0 accepts a repeated hint index (FIPS 204 Alg. 21
    requires strictly increasing). The run must say FINDINGS PRESENT and name
    the known defect; nothing else may fail. 1.4.0's acceptance of those
    three signatures is reproduced on whatever version is installed."""
    r = _dilithium_140(monkeypatch).reference_run()
    fails = [(ps, f) for ps in ("ML-DSA-44", "ML-DSA-65", "ML-DSA-87")
             for f in r["sets"][ps]["failures"]]
    assert r["status"] == "FINDINGS PRESENT"
    assert len(fails) == 3
    for ps, f in fails:
        assert f["stage"] == "sigVerify" and "InvalidHintsEncoding" in f["flags"]
        assert "HintBitUnpack" in f["known_defect"]


def test_the_pinned_dilithium_py_passes_every_edge_case():
    """CI pins dilithium-py 1.5.1, which refuses a repeated hint index: every
    ML-DSA edge case passes against it, and tools/doctor.py does not warn."""
    pytest.importorskip("dilithium_py")
    import pathlib, re
    from importlib import metadata
    root = pathlib.Path(__file__).resolve().parent.parent
    pin = re.search(r"^dilithium-py==(\S+)$",
                    (root / "constraints-reference.txt").read_text(), re.M).group(1)
    if metadata.version("dilithium-py") != pin:
        pytest.skip(f"dilithium-py {metadata.version('dilithium-py')} is installed; CI pins {pin}")
    from pq_verify.edge import reference_run
    r = reference_run()
    for ps in ("ML-DSA-44", "ML-DSA-65", "ML-DSA-87"):
        assert r["sets"][ps]["failures"] == [], ps
        assert all(p == t for p, t in r["sets"][ps]["stages"].values()), ps
    mod, _ = _doctor()
    c = mod.check_reference_edges()
    assert c.status == mod.OK, (c.headline, c.detail)


def test_edge_cases_cli_gates_and_rejects_bad_sets(monkeypatch):
    code, out = _cli("--edge-cases", "ML-KEM-9")
    assert code == 2 and "unknown parameter set" in out
    _dilithium_140(monkeypatch)
    code, out = _cli("--edge-cases", "ML-DSA-44", "--fail-on-finding")
    assert code == 1
    assert "known dilithium-py 1.4.0 defect" in out


@pytest.mark.parametrize("variant, ek_ok", [(None, 0), ("MODULUS_CHECK", 892)])
def test_audit_kem_runs_the_edge_cases(tmp_path, variant, ek_ok):
    """A library that never refuses an ek fails every CCTV modulus vector; one
    that performs the §7.2 check refuses all 892 -- and the report says so in
    Wycheproof/CCTV terms, not NIST's."""
    from pq_verify.core import pqverify_audit_kem
    from pq_verify.report import to_json_kem
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_audit_kem(_stub_kem(tmp_path, variant), "ML-KEM-768", accumulated=0)
    assert r["detail"]["edgeEk"] == (ek_ok, 892)
    doc = to_json_kem(r, param_set="ML-KEM-768")
    text = " ".join(doc["findings"])
    assert ("accepted 892 of 892 invalid encapsulation keys" in text) == (ek_ok == 0)
    assert "edgeEk" not in text or "NIST" not in text.split("edgeEk")[1].split("stage")[0]
    assert doc["edge"]["vectors"].startswith("Wycheproof ")
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_audit_kem(_stub_kem(tmp_path, variant), "ML-KEM-768", edge=False,
                               accumulated=0)
    assert "edgeEk" not in r["detail"]


def test_doctor_blocks_on_a_tampered_edge_bundle(tmp_path):
    import gzip, json
    mod, _ = _doctor()
    repo = _doctor_repo(tmp_path)
    p = repo / "pq_verify" / "vectors" / "edge_vectors.json.gz"
    with gzip.open(p, "rt") as fh:
        b = json.load(fh)
    b.pop(next(iter(b)))
    with gzip.open(p, "wt") as fh:
        json.dump(b, fh)
    c = mod.check_edge_manifest(repo)
    assert c.status == "BLOCK" and "EDGE_MANIFEST" in c.headline


def test_doctor_separates_known_and_new_reference_defects(monkeypatch):
    EG = _dilithium_140(monkeypatch)
    mod, _ = _doctor()
    c = mod.check_reference_edges()
    assert c.status == "WARN" and "only known reference defects" in c.headline
    assert "bd9b552" in c.detail
    # the same failures, no longer recorded as known: BLOCK
    monkeypatch.setattr(EG, "KNOWN_REFERENCE_DEFECTS", {})
    run = EG.reference_run()
    stripped = {**run, "sets": {ps: {**r, "failures": [
        {k: v for k, v in f.items() if k != "known_defect"} for f in r["failures"]]}
        for ps, r in run["sets"].items()}}
    monkeypatch.setattr(EG, "reference_run", lambda: stripped)
    c = mod.check_reference_edges()
    assert c.status == "BLOCK" and "not in KNOWN_REFERENCE_DEFECTS" in c.headline


# ----------------------------------------------------------------------
# General proofs (pq_verify/coq): every input, not tested instances
# ----------------------------------------------------------------------

def _proof_copy(tmp_path, name, old, new):
    import pathlib
    src = pathlib.Path(__file__).resolve().parent.parent / "pq_verify" / "coq"
    text = (src / name).read_text()
    assert old in text, old
    (tmp_path / name).write_text(text.replace(old, new, 1))
    return str(tmp_path)


def test_shipped_proofs_are_closed():
    """Every theorem in pq_verify/coq is accepted by coqc AND closed: no
    axiom, no Admitted. Covers Montgomery/Barrett/reduce32 for all inputs
    in range and the NTT = CRT map for all 256-coefficient inputs."""
    _need_coqc()
    from pq_verify.proofs import pqverify_proofs
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_proofs()
    assert r["verified"], r
    names = r["files"]["NTT.v"]["theorems"] + r["files"]["Reduce.v"]["theorems"]
    for t in ("mlkem_ntt_correct", "mldsa_ntt_correct", "mlkem_montgomery_reduce",
              "mldsa_montgomery_reduce", "mlkem_barrett_reduce", "mldsa_reduce32"):
        assert t in names


def test_a_wrong_ntt_spec_is_rejected(tmp_path):
    """Negative control: use zeta^(2*BitRev7(i)) instead of the FIPS 203
    exponent 2*BitRev7(i)+1 in the CRT spec. The proof must fail."""
    _need_coqc()
    from pq_verify.proofs import pqverify_proofs
    d = _proof_copy(tmp_path, "NTT.v",
                    "(17 ^ (2 * brv 7 (Z.of_nat i) 0 + 1))",
                    "(17 ^ (2 * brv 7 (Z.of_nat i) 0))")
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_proofs(files=("NTT.v",), coq_dir=d)
    assert r["status"] == "FINDINGS PRESENT"


def test_the_inclusive_montgomery_range_is_false(tmp_path):
    """ML-KEM's montgomery_reduce returns q itself at a = q*2^15, which is
    why ref/reduce.c stops its range at q*2^15 - 1. Widening the theorem to
    include that point must make it unprovable."""
    _need_coqc()
    from pq_verify.proofs import pqverify_proofs
    d = _proof_copy(tmp_path, "Reduce.v",
                    "- (KQ * 2^15) <= a <= KQ * 2^15 - 1 ->",
                    "- (KQ * 2^15) <= a <= KQ * 2^15 ->")
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_proofs(files=("Reduce.v",), coq_dir=d)
    assert r["status"] == "FINDINGS PRESENT"


def test_an_admitted_general_proof_is_refused(tmp_path):
    _need_coqc()
    from pq_verify.proofs import pqverify_proofs
    d = _proof_copy(tmp_path, "Reduce.v",
                    "Theorem mldsa_qinv : (DQ * DQINV) mod 2^32 = 1.\nProof. vm_compute. reflexivity. Qed.",
                    "Theorem mldsa_qinv : (DQ * DQINV) mod 2^32 = 1.\nAdmitted.")
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_proofs(files=("Reduce.v",), coq_dir=d)
    assert r["status"] == "FINDINGS PRESENT"
    assert "Admitted" in r["files"]["Reduce.v"]["detail"]


def test_reduction_edge_witnesses_match_c_semantics():
    """The two off-by-one points the proofs found in ref/reduce.c's
    documented contracts, recomputed with C integer semantics."""
    def trunc(x, bits):
        x &= (1 << bits) - 1
        return x - (1 << bits) if x >> (bits - 1) else x
    Q = 8380417
    mont32 = lambda a: (a - trunc(a * 58728449, 32) * Q) >> 32
    reduce32 = lambda a: a - ((a + (1 << 22)) >> 23) * Q
    assert mont32(Q * 2**31) == Q                       # documented: -Q < r < Q
    assert reduce32(-255 * 2**23 - 2**22) == -6283009   # documented: r >= -6283008
    mont16 = lambda a: (a - trunc(a * -3327, 16) * 3329) >> 16
    assert mont16(3329 * 2**15) == 3329                 # outside ML-KEM's stated range


def test_no_proof_tool_is_cannot_verify(monkeypatch):
    import shutil
    from pq_verify import proofs
    monkeypatch.setattr(shutil, "which", lambda name: None)
    with contextlib.redirect_stdout(io.StringIO()):
        r = proofs.pqverify_proofs()
    assert r["status"] == "CANNOT VERIFY" and r["verified"] is False


def test_per_run_certificates_use_the_proved_transform():
    """The per-run NTT certificate must define the transform with NTT.v's
    shared block, verbatim, so it is about the proved definition."""
    import pathlib
    from pq_verify.core import _coq_ntt_prelude
    src = (pathlib.Path(__file__).resolve().parent.parent / "pq_verify" / "coq" / "NTT.v").read_text()
    shared = src[src.index("(* BEGIN SHARED"):src.index("(* END SHARED *)")]
    assert shared in _coq_ntt_prelude(3329, 17, 7, 7)


# ----------------------------------------------------------------------
# SLH-DSA signatures (FIPS 205 sigVer and sigGen)
#
# NIST's SLH-DSA signature vectors are pinned verbatim in their own archive,
# opened only by the SLH-DSA suite. sigVer (504) runs by default; sigGen
# (624 byte-exact signatures, ~30 min) is opt-in and runs weekly in CI. The
# negative controls show each check can fail: a verifier that accepts or
# rejects everything, a message encoding that drops the context, a signer
# that ignores NIST's randomness.
# ----------------------------------------------------------------------

def _slh_docs(mode):
    from pq_verify.core import _load_vector_json, _pkg_dir
    import os
    d = f"SLH-DSA-{mode}-FIPS205"
    base = os.path.join(_pkg_dir(), "vectors", d)
    return (_load_vector_json(os.path.join(base, "prompt.json"), f"{d}/prompt.json"),
            _load_vector_json(os.path.join(base, "expectedResults.json"),
                              f"{d}/expectedResults.json"))


def _slh_sigver(**kw):
    pytest.importorskip("slhdsa")
    from pq_verify.core import pqverify_slhdsa_acvp
    with contextlib.redirect_stdout(io.StringIO()):
        return pqverify_slhdsa_acvp(verbose=False, keygen=False, **kw)


def test_slhdsa_sigver_matches_every_nist_verdict():
    r = _slh_sigver()
    assert (r["passed"], r["total"]) == (504, 504), r["failures"][:5]
    assert r["modes"] == ["sigVer"]
    assert "c719d09" in r["vectors"]
    # every interface and both hash families are in the denominator
    labels = set(r["detail"])
    for iface in ("internal", "pure", "preHash"):
        for ps in ("SLH-DSA-SHA2-128s", "SLH-DSA-SHAKE-256f"):
            assert f"sigVer/{ps}/{iface}" in labels


@pytest.mark.parametrize("verdict, want_failures", [(True, 432), (False, 72)])
def test_slhdsa_sigver_control_constant_verifier_fails(monkeypatch, verdict,
                                                       want_failures):
    """A verifier that ignores its input must fail exactly NIST's cases of the
    other verdict: 72 valid signatures, 432 invalid ones (modified message,
    R, FORS and hypertree parts, one byte short, one byte long)."""
    LL = pytest.importorskip("slhdsa.lowlevel.slhdsa")
    monkeypatch.setattr(LL, "verify", lambda *a, **k: verdict)
    r = _slh_sigver()
    assert r["total"] - r["passed"] == want_failures


def test_slhdsa_sigver_control_message_encoding_is_checked(monkeypatch):
    """Dropping the context from M' (FIPS 205 Alg. 24/25) must fail NIST's
    valid external signatures with a non-empty context: pq-verify builds M'
    itself, so the encoding is under test, not the library's wrapper."""
    from pq_verify import core
    real = core._slhdsa_message

    def no_ctx(g, t):
        return real(g, dict(t, context=""))
    monkeypatch.setattr(core, "_slhdsa_message", no_ctx)
    r = _slh_sigver()
    p, _ = _slh_docs("sigVer")
    _, e = _slh_docs("sigVer")
    passed = {str(t["tcId"]): t["testPassed"] for g in e["testGroups"] for t in g["tests"]}
    want = sum(1 for g in p["testGroups"] if g["signatureInterface"] == "external"
               for t in g["tests"] if t["context"] and passed[str(t["tcId"])])
    assert want > 0 and r["total"] - r["passed"] == want


def test_slhdsa_prehash_oids_are_fips205_der():
    """FIPS 205 §10.2.2: the OID is DER 06 09 60 86 48 01 65 03 04 02 xx."""
    from pq_verify.core import _slhdsa_message, _SLHDSA_PREHASH
    import hashlib
    want = {"SHA2-256": 0x01, "SHA2-384": 0x02, "SHA2-512": 0x03, "SHA2-224": 0x04,
            "SHA2-512/224": 0x05, "SHA2-512/256": 0x06, "SHA3-224": 0x07,
            "SHA3-256": 0x08, "SHA3-384": 0x09, "SHA3-512": 0x0A,
            "SHAKE-128": 0x0B, "SHAKE-256": 0x0C}
    assert {k: v[0] for k, v in _SLHDSA_PREHASH.items()} == want
    g = {"signatureInterface": "external", "preHash": "preHash"}
    m = _slhdsa_message(g, {"message": "616263", "context": "0102", "hashAlg": "SHA2-256"})
    assert m == (b"\x01\x02\x01\x02" + bytes.fromhex("0609608648016503040201")
                 + hashlib.sha256(b"abc").digest())
    m = _slhdsa_message({"signatureInterface": "external", "preHash": "pure"},
                        {"message": "616263", "context": ""})
    assert m == b"\x00\x00abc"
    assert _slhdsa_message({"signatureInterface": "internal"},
                           {"message": "616263"}) == b"abc"
    with pytest.raises(ValueError):
        _slhdsa_message(g, {"message": "", "context": "00" * 256, "hashAlg": "SHA2-256"})


def _slh_siggen_cases(param_set):
    p, e = _slh_docs("sigGen")
    sig = {str(t["tcId"]): t["signature"] for g in e["testGroups"] for t in g["tests"]}
    out = []
    for g in p["testGroups"]:
        if g["parameterSet"] == param_set:
            t = g["tests"][0]
            out.append((g, t, sig[str(t["tcId"])]))
    return out


@pytest.mark.parametrize("param_set", ["SLH-DSA-SHA2-128f", "SLH-DSA-SHAKE-128f"])
def test_slhdsa_siggen_is_byte_exact_for_every_interface(param_set):
    """One NIST case per group (internal, pure, pre-hash; deterministic and
    randomised) signed byte-exact. The full 624 run weekly."""
    pytest.importorskip("slhdsa")
    from pq_verify.core import _slhdsa_sign_internal, _slhdsa_message
    import slhdsa.lowlevel.parameters as LP
    par = getattr(LP, param_set.replace("SLH-DSA-", "").replace("-", "_").lower())
    cases = _slh_siggen_cases(param_set)
    assert len(cases) == 6
    for g, t, want in cases:
        addrnd = None if g["deterministic"] else bytes.fromhex(t["additionalRandomness"])
        got = _slhdsa_sign_internal(_slhdsa_message(g, t), bytes.fromhex(t["sk"]),
                                    addrnd, par)
        assert got.hex().upper() == want.upper(), (g["tgId"], t["tcId"])


def test_slhdsa_siggen_control_randomness_is_used():
    """A signer that ignores additionalRandomness signs deterministically, so
    it must miss every randomised case and still match every deterministic one."""
    pytest.importorskip("slhdsa")
    from pq_verify.core import _slhdsa_sign_internal, _slhdsa_message
    import slhdsa.lowlevel.parameters as LP
    for g, t, want in _slh_siggen_cases("SLH-DSA-SHA2-128f"):
        got = _slhdsa_sign_internal(_slhdsa_message(g, t), bytes.fromhex(t["sk"]),
                                    None, LP.sha2_128f)
        assert (got.hex().upper() == want.upper()) == bool(g["deterministic"])


def test_slhdsa_siggen_suite_runs_from_a_vector_dir(tmp_path):
    """The opt-in suite end to end, on one fast parameter set, through
    --vector-dir; a corrupted expected signature is a failure, not a pass."""
    pytest.importorskip("slhdsa")
    import json
    from pq_verify.core import pqverify_slhdsa_acvp
    p, e = _slh_docs("sigGen")
    keep = {g["tgId"] for g in p["testGroups"] if g["parameterSet"] == "SLH-DSA-SHA2-128f"}
    p2 = dict(p, testGroups=[g for g in p["testGroups"] if g["tgId"] in keep])
    e2 = json.loads(json.dumps(dict(e, testGroups=[g for g in e["testGroups"]
                                                   if g["tgId"] in keep])))
    sig = e2["testGroups"][0]["tests"][0]["signature"]
    e2["testGroups"][0]["tests"][0]["signature"] = ("00" if sig[:2] != "00" else "11") + sig[2:]
    d = tmp_path / "SLH-DSA-sigGen-FIPS205"
    d.mkdir()
    (d / "prompt.json").write_text(json.dumps(p2))
    (d / "expectedResults.json").write_text(json.dumps(e2))
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_slhdsa_acvp(vector_dir=str(tmp_path), verbose=False,
                                 keygen=False, sigver=False, siggen=True)
    n = sum(len(g["tests"]) for g in p2["testGroups"])
    assert r["modes"] == ["sigGen"] and r["total"] == n
    assert r["passed"] == n - 1 and len(r["failures"]) == 1


def test_slhdsa_signature_archive_is_opened_only_when_needed():
    """ML-KEM and ML-DSA runs never decompress the 39 MB SLH-DSA archive."""
    import subprocess, sys, pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    code = (
        "import os\n"
        "from pq_verify import core\n"
        "d = os.path.join(core._pkg_dir(), 'vectors', 'ML-KEM-keyGen-FIPS203')\n"
        "core._load_vector_json(os.path.join(d, 'prompt.json'), 'ML-KEM-keyGen-FIPS203/prompt.json')\n"
        "assert list(core._VECTOR_BUNDLE_CACHE) == ['acvp_vectors.json.gz'], core._VECTOR_BUNDLE_CACHE.keys()\n"
        "d = os.path.join(core._pkg_dir(), 'vectors', 'SLH-DSA-sigVer-FIPS205')\n"
        "doc = core._load_vector_json(os.path.join(d, 'expectedResults.json'), 'SLH-DSA-sigVer-FIPS205/expectedResults.json')\n"
        "assert 'slhdsa_sig_vectors.json.gz' in core._VECTOR_BUNDLE_CACHE\n"
        "assert doc['testGroups'][0]['tests'][0]['tcId'] == 1\n"
    )
    r = subprocess.run([sys.executable, "-c", code], cwd=root,
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stderr


def test_slhdsa_signature_archive_is_nist_verbatim():
    """Each entry hashes to MANIFEST.json's sha256: NIST's bytes, offline."""
    import gzip, hashlib, json, pathlib
    vec = pathlib.Path(__file__).resolve().parent.parent / "pq_verify" / "vectors"
    manifest = json.loads((vec / "MANIFEST.json").read_text())
    with gzip.open(vec / "slhdsa_sig_vectors.json.gz", "rt") as fh:
        arc = json.load(fh)
    assert sorted(arc) == [f"SLH-DSA-{m}-FIPS205/{f}" for m in ("sigGen", "sigVer")
                           for f in ("expectedResults.json", "prompt.json")]
    for k, text in arc.items():
        assert isinstance(text, str)
        assert hashlib.sha256(text.encode()).hexdigest() == manifest[k]["sha256"], k
        assert manifest[k]["nist_commit"] == "c719d09"


def test_doctor_blocks_an_altered_verbatim_vector_file(tmp_path):
    """A verbatim entry whose bytes no longer match its pinned sha256 is caught
    offline, even when it still parses and has the same tests."""
    import gzip, json
    D, _ = _doctor()
    repo = _doctor_repo(tmp_path)
    arc = repo / "pq_verify" / "vectors" / "slhdsa_sig_vectors.json.gz"
    with gzip.open(arc, "rt") as fh:
        entries = json.load(fh)
    k = "SLH-DSA-sigVer-FIPS205/expectedResults.json"
    entries[k] = entries[k].replace('"testPassed": false', '"testPassed": true', 1)
    D.write_bundle(arc, entries, verbatim=True)
    code, doc, st = _doctor_run(repo, "--fast")
    assert code == 1 and st["manifest"] == "BLOCK"
    detail = next(c for c in doc["checks"] if c["check"] == "manifest")["detail"]
    assert k in detail and "sha256" in detail


def test_doctor_repin_rewrites_only_the_archive_that_changed(tmp_path):
    """Re-pinning an SLH-DSA signature file rewrites that archive, verbatim,
    and leaves the main archive byte-identical."""
    import gzip, hashlib, json
    D, _ = _doctor()
    repo = _doctor_repo(tmp_path)
    P = D.paths(repo)
    main_before = P["bundle"].read_bytes()
    bundle, manifest = D.load_bundle(P["bundles"]), json.loads(P["manifest"].read_text())
    k = "SLH-DSA-sigVer-FIPS205/expectedResults.json"
    raw = bundle[k].replace("\n", "\r\n").encode()          # new bytes, same content
    D.apply_candidate(repo, bundle, manifest, {k: raw}, {k: {"sha": "abcdef1"}})
    assert P["bundle"].read_bytes() == main_before
    with gzip.open(P["bundles"]["slhdsa_sig_vectors.json.gz"], "rt", newline="") as fh:
        assert json.load(fh)[k].encode() == raw
    m = json.loads(P["manifest"].read_text())[k]
    assert m == {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                 "nist_commit": "abcdef1"}
    code, doc, st = _doctor_run(repo, "--fast")
    assert st["manifest"] == "ok"


def test_main_archive_is_rewritten_byte_identically():
    """write_bundle reproduces the shipped main archive exactly, so a re-pin's
    diff is only the change."""
    import gzip, json, tempfile, pathlib
    D, root = _doctor()
    src = root / "pq_verify" / "vectors" / "acvp_vectors.json.gz"
    with gzip.open(src, "rt") as fh:
        entries = json.load(fh)
    with tempfile.TemporaryDirectory() as d:
        out = pathlib.Path(d) / "acvp_vectors.json.gz"
        D.write_bundle(out, entries, verbatim=False)
        assert out.read_bytes() == src.read_bytes()


def test_slhdsa_counts_match_the_docs():
    """1248 = keyGen 120 + sigVer 504 + sigGen 624, and 1566 = 855 + 624 +
    87 LMS, counted from the pinned prompts, not typed."""
    n = {m: sum(len(g["tests"]) for g in _slh_docs(m)[0]["testGroups"])
         for m in ("sigVer", "sigGen")}
    from pq_verify.core import _load_bundle
    kg = _load_bundle()["SLH-DSA-keyGen-FIPS205/prompt.json"]
    n["keyGen"] = sum(len(g["tests"]) for g in kg["testGroups"])
    assert n == {"keyGen": 120, "sigVer": 504, "sigGen": 624}
    docs = _docs_text()
    readme = docs["README.md"]
    assert "SLH--DSA%20ACVP-1248%2F1248" in readme
    assert "1566/1566" in readme
    assert "2190/2190" in docs["ARCHITECTURE.md"]      # the Python API table
    assert 855 + n["keyGen"] + n["sigVer"] + 87 == 1566        # + NIST LMS
    assert 1566 + n["sigGen"] == 2190


# ----------------------------------------------------------------------
# --audit-dsa: a vendor's own ML-DSA keygen/sign/verify
#
# The pinned libraries (mldsa-native, pq-crystals ref, PQClean) and their
# mutants run in CI (tools/vendor_audit.py). Here a C shim with the
# pq-crystals ABI, linked with the randomness harness and backed by
# dilithium-py, exercises the same ctypes path offline, and plants faults.
# ----------------------------------------------------------------------

def _dsa_shim(tmp_path, keypair=None, sign=None, verify=None, extra_rng=0,
              source="mldsa_shim.c", flags=(), harness=True):
    """Build a shim (tests/data/<source>, compiled with flags, linked with
    pq-verify's randomness harness unless told not to), register
    dilithium-py-backed callbacks (each overridable), return (path, keepalive)."""
    import ctypes as C, pathlib, shutil, subprocess
    pytest.importorskip("dilithium_py")
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    from dilithium_py.ml_dsa import ML_DSA_65 as D
    root = pathlib.Path(__file__).resolve().parent.parent
    so = tmp_path / f"libpqvtest_{pathlib.Path(source).stem}_{len(list(tmp_path.glob('*.so')))}.so"
    subprocess.run(["gcc", "-O1", "-fPIC", "-shared", *flags, "-o", str(so),
                    str(root / "tests" / "data" / source)]
                   + [str(root / "pq_verify" / "harness" / "pqv_randombytes.c")] * harness,
                   check=True, capture_output=True)
    lib = C.CDLL(str(so))
    U8 = C.POINTER(C.c_uint8)
    KP = C.CFUNCTYPE(C.c_int, U8, U8, U8)
    SG = C.CFUNCTYPE(C.c_int, U8, C.POINTER(C.c_size_t), U8, C.c_size_t, U8,
                     C.c_size_t, U8, U8)
    VF = C.CFUNCTYPE(C.c_int, U8, C.c_size_t, U8, C.c_size_t, U8, C.c_size_t, U8)
    at = lambda p, n: C.string_at(p, n) if n else b""

    def kp(pk, sk, seed):
        a, b = (keypair or D.key_derive)(at(seed, 32))
        C.memmove(pk, a, len(a)); C.memmove(sk, b, len(b))
        return 0

    def sg(sig, siglen, m, mlen, pre, prelen, rnd, sk):
        s = (sign or D._sign_internal)(at(sk, 4032), at(pre, prelen) + at(m, mlen),
                                       at(rnd, 32))
        C.memmove(sig, s, len(s)); siglen[0] = len(s)
        return 0

    def vf(sig, siglen, m, mlen, pre, prelen, pk):
        if siglen != 3309:
            return -1
        try:
            ok = (verify or D._verify_internal)(at(pk, 1952), at(pre, prelen) + at(m, mlen),
                                                at(sig, siglen))
        except Exception:
            ok = False
        return 0 if ok else -1

    keep = (KP(kp), SG(sg), VF(vf))
    lib.pqvtest_register(*keep, extra_rng)
    _IN_PROCESS_SHIMS.add(str(so))
    return str(so), (lib, keep)


def _audit_shim(path, **kw):
    from pq_verify.dsa_audit import pqverify_audit_dsa
    kw.setdefault("accumulated", 0)        # tested on its own below
    with contextlib.redirect_stdout(io.StringIO()):
        return pqverify_audit_dsa(path, "ML-DSA-65", **kw)


def test_dsa_audit_resolves_the_pqcrystals_abi_and_routes_each_interface(tmp_path):
    path, keep = _dsa_shim(tmp_path)
    r = _audit_shim(path, edge=False)
    assert r["abi"] == "pqcrystals" and r["harness"] is True
    d = r["detail"]
    assert d["keyGen"] == (25, 25)
    for s in ("sigGenInternal", "sigGenPure", "sigGenPreHash"):
        assert d[s] == (30, 30), s
    for s in ("sigVerInternal", "sigVerPure", "sigVerPreHash"):
        assert d[s] == (15, 15), s
    # the public, randomness-drawing APIs are the ones exercised where present
    assert r["via"]["keyGen"].endswith("_keypair")
    assert r["via"]["sigGenPure"].endswith("_signature")
    assert r["via"]["sigVerPure"].endswith("_verify")
    assert r["via"]["sigGenPreHash"].endswith("_signature_internal")
    # no external-mu API: counted, with the reason, and never as a pass
    assert "sigGenMu" not in d and r["not_applicable"]["sigGenMu"][0] == 30
    assert "external-mu" in r["not_applicable"]["sigGenMu"][1]
    # pre-hash only through signature_internal, over pq-verify's own M': the
    # library has no pre-hash code of its own to round-trip
    assert "preHashVerify" not in d and r["not_applicable"]["preHashVerify"][0] == 12
    assert "of its own" in r["not_applicable"]["preHashVerify"][1]
    assert r["verified"] and r["rng"] == []


def test_a_dsa_that_signs_correctly_but_writes_past_the_signature_is_not_verified(tmp_path):
    """Every signature right, and a byte written 4 bytes past the end of the
    buffer it was given: 2.17.2 called this library VERIFIED, since nothing
    looked past the end. The guard bytes do, and only they fail."""
    from pq_verify.dsa_audit import pqverify_audit_dsa
    from pq_verify.report import to_json_dsa
    path, keep = _dsa_shim(tmp_path, flags=("-DOVERFLOW_SIG",))
    with contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_audit_dsa(path, "ML-DSA-65", edge=False, accumulated=0)
    others = {k: v for k, v in r["detail"].items() if k != "bounds"}
    assert others and all(p == t for p, t in others.values()), others
    assert r["detail"]["bounds"] == (0, 1) and r["verified"] is False
    assert r["status"] == "FINDINGS PRESENT"
    o = r["bounds"]["outside"][0]
    assert o["bytes"] == 3309 and o["where"] == "after the end" and o["argument"] == 1
    doc = to_json_dsa(r, param_set="ML-DSA-65")
    assert any("wrote outside a buffer" in f for f in doc["findings"])
    assert "FAIL  bounds" in out.getvalue()
    clean, keep2 = _dsa_shim(tmp_path)
    r2 = _audit_shim(clean, edge=False)
    assert r2["verified"] and "bounds" not in r2["detail"]
    assert r2["bounds"]["calls"] > 0 and r2["bounds"]["outside_total"] == 0


def test_dsa_audit_catches_a_verifier_that_accepts_everything(tmp_path):
    path, keep = _dsa_shim(tmp_path, verify=lambda pk, m, sig: True)
    r = _audit_shim(path, edge=False)
    assert not r["verified"]
    for s in ("sigVerInternal", "sigVerPure", "sigVerPreHash"):
        p, t = r["detail"][s]
        assert p < t, s
    assert r["detail"]["sigGenPure"] == (30, 30)        # signing is untouched


def test_dsa_audit_catches_a_signer_that_ignores_rnd(tmp_path):
    D = pytest.importorskip("dilithium_py.ml_dsa").ML_DSA_65
    path, keep = _dsa_shim(tmp_path, sign=lambda sk, m, rnd: D._sign_internal(sk, m, bytes(32)))
    r = _audit_shim(path, edge=False)
    # the deterministic half (rnd = 0^32) still matches; the randomised half not
    for s in ("sigGenInternal", "sigGenPure", "sigGenPreHash"):
        assert r["detail"][s] == (15, 30), s


def test_dsa_audit_catches_extra_randomness(tmp_path):
    path, keep = _dsa_shim(tmp_path, extra_rng=1)
    r = _audit_shim(path, edge=False)
    assert r["detail"]["keyGen"] == (0, 25)
    assert r["rng"] and "FIPS 204 calls for 32" in r["rng"][0]
    assert not r["verified"]


def test_dsa_audit_sees_the_reference_hint_defect_through_c(tmp_path):
    """dilithium-py 1.4.0 accepts a repeated hint index (KNOWN_REFERENCE_DEFECTS).
    Behind the C ABI it is exactly the bug class Wycheproof's verify vectors
    exist for, and the edge stage must report it. The verifier accepts the
    signature 1.4.0 accepted, whatever version is installed."""
    pytest.importorskip("dilithium_py")
    from dilithium_py.ml_dsa import ML_DSA_65 as D
    lenient = _dilithium_140_sigs(("ML-DSA-65",))
    path, keep = _dsa_shim(tmp_path, verify=lambda pk, m, sig:
                           sig in lenient or D._verify_internal(pk, m, sig))
    r = _audit_shim(path)
    p, t = r["detail"]["edge:sigVerify"]
    assert t - p == 1
    assert any("InvalidHintsEncoding" in f["flags"] for f in r["edge"]["failures"])


_MLDSA_NATIVE_PREFIX = "PQVTEST_MLDSA_NATIVE_MLDSA65_"


def test_dsa_audit_round_trips_every_pre_hash_through_the_librarys_own_api(tmp_path):
    """mldsa-native's API, through a stand-in: its own HashML-DSA entry points
    sign and verify each of the twelve pre-hash functions (preHashVerify),
    beside NIST's vectors, which go through the same entry points."""
    path, keep = _dsa_shim(tmp_path, source="mldsa_native_shim.c")
    r = _audit_shim(path, edge=False)
    assert r["abi"] == "mldsa-native" and r["verified"], r["failures"][:3]
    assert r["detail"] == {"keyGen": (25, 25), "sigGenPure": (30, 30),
                           "sigGenPreHash": (30, 30), "sigVerPure": (15, 15),
                           "sigVerPreHash": (15, 15), "preHashVerify": (12, 12)}
    assert r["via"]["sigVerPreHash"] == _MLDSA_NATIVE_PREFIX + "verify_pre_hash_internal"
    assert r["via"]["preHashVerify"] == (
        f"{_MLDSA_NATIVE_PREFIX}signature_pre_hash_internal / "
        f"{_MLDSA_NATIVE_PREFIX}verify_pre_hash_internal")
    assert "preHashVerify" not in r["not_applicable"]


def test_dsa_audit_catches_a_pre_hash_verifier_nists_vectors_pass(tmp_path):
    """Verification encodes SHA3-512's OID as SHA2-512's; signing is right.
    NIST's ML-DSA-65 verification vectors hold a valid pre-hash signature
    only for SHA2-384, SHA3-224 and SHA3-256, so every one of them passes;
    signing the library's own SHA3-512 signature and verifying it does not."""
    from pq_verify.dsa_audit import pqverify_audit_dsa
    from pq_verify.report import to_json_dsa
    path, keep = _dsa_shim(tmp_path, source="mldsa_native_shim.c",
                           flags=("-DPQVTEST_VERIFY_SHA3_512_AS_SHA2_512",))
    with contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_audit_dsa(path, "ML-DSA-65", edge=False, accumulated=0)
    d = r["detail"]
    assert d["sigGenPreHash"] == (30, 30) and d["sigVerPreHash"] == (15, 15)
    assert {s for s, (p, t) in d.items() if p < t} == {"preHashVerify"}
    assert d["preHashVerify"] == (11, 12)
    assert r["failures"] == [{"stage": "preHashVerify",
                              "case": "pre-hash round trip with SHA3-512",
                              "detail": "rejected the signature it made"}]
    assert r["status"] == "FINDINGS PRESENT" and not r["verified"]
    assert "FAIL  preHashVerify   11/12" in out.getvalue()
    doc = to_json_dsa(r, param_set="ML-DSA-65")
    assert doc["findings"] == [
        "ML-DSA: stage preHashVerify: 11/12 pre-hash round trips verify; first: "
        "pre-hash round trip with SHA3-512: rejected the signature it made"]


def test_dsa_pre_hash_round_trip_says_why_it_did_not_run():
    from pq_verify.dsa_audit import run_prehash_round_trips

    class Library:
        def __init__(self, sign, verify):
            self.route = {"sign_prehash": sign, "verify_prehash": verify}

        def via(self, op):
            return self.route[op]

    for sign, verify, key, why in (
            (None, None, (b"", b""), "no pre-hash verification entry point"),
            ("sign_internal", "verify_internal", (b"", b""), "of its own"),
            (None, "verify_prehash", (b"", b""), "no pre-hash signing entry point"),
            ("sign_prehash", "verify_prehash", None, "no NIST key pair")):
        tally, na, failures = {}, {}, []
        run_prehash_round_trips(Library(sign, verify), key, tally, na, failures)
        assert not tally and not failures and na["preHashVerify"][0] == 12
        assert why in na["preHashVerify"][1], (sign, verify)


def test_dsa_symbol_resolution_never_guesses():
    from pq_verify.dsa_audit import resolve_symbols, detect_abi
    pqclean = ["PQCLEAN_MLDSA65_CLEAN_crypto_sign_keypair",
               "PQCLEAN_MLDSA65_CLEAN_crypto_sign_signature",
               "PQCLEAN_MLDSA65_CLEAN_crypto_sign_signature_ctx",
               "PQCLEAN_MLDSA65_CLEAN_crypto_sign_verify",
               "PQCLEAN_MLDSA65_CLEAN_crypto_sign_verify_ctx"]
    found, amb = resolve_symbols(pqclean, "ML-DSA-65")
    assert not amb
    assert found["sign_ctx"].endswith("signature_ctx") and found["sign"] is None
    assert detect_abi(pqclean) == "pqcrystals"
    # several parameter sets in one library: narrowed by level
    multi = [f"pqcrystals_dilithium{m}_ref_signature_internal" for m in (2, 3, 5)]
    found, amb = resolve_symbols(multi, "ML-DSA-87")
    assert found["sign_internal"] == "pqcrystals_dilithium5_ref_signature_internal"
    # two candidates at the same level: refused, not guessed
    found, amb = resolve_symbols(["a_65_signature_internal", "b_65_signature_internal"],
                                 "ML-DSA-65")
    assert found["sign_internal"] is None and "sign_internal" in amb
    native = ["PQCP_MLDSA_NATIVE_MLDSA65_signature_extmu",
              "PQCP_MLDSA_NATIVE_MLDSA65_keypair_internal"]
    assert detect_abi(native) == "mldsa-native"


def test_dsa_report_names_not_applicable_stages_and_first_failures():
    from pq_verify.report import to_json_dsa
    doc = to_json_dsa(as_audited(
        {"sigVerPure": (14, 15)}, abi="pqcrystals", harness=True,
        not_applicable={"sigGenMu": [30, "no external-mu signing entry point"]},
        not_applicable_total=30, via={"sigVerPure": "x_verify"},
        failures=[{"stage": "sigVerPure", "tcId": 7,
                   "detail": "accepted a signature NIST marks invalid"}],
        rng=[], edge=None), param_set="ML-DSA-65", library="x.so")
    assert doc["status"] == "FINDINGS PRESENT"
    assert doc["not_applicable"]["sigGenMu"]["count"] == 30
    assert doc["stages"]["sigVerPure"]["via"] == "x_verify"
    assert "NIST tcId 7" in doc["findings"][0]
    assert doc["findings"][0].startswith("ML-DSA:")
    assert doc["finding_rules"][0] == "PQV008"
    none = to_json_dsa(None, param_set="ML-DSA-65", library="x.so")
    assert none["status"] == "CANNOT VERIFY" and not none["verified"]


def test_audit_dsa_cli_gates_and_rejects_bad_arguments(tmp_path):
    path, keep = _dsa_shim(tmp_path, verify=lambda pk, m, sig: True)
    code, out = _cli("--audit-dsa", path, "ML-DSA-65", "--accumulated", "0", "--fail-on-finding",
                     "--json", str(tmp_path / "r.json"))
    assert code == 1 and "FAILING: ML-DSA audit FINDINGS PRESENT" in out
    import json
    doc = json.loads((tmp_path / "r.json").read_text())
    assert doc["schema"] == "pq-verify/dsa-audit-result"
    assert doc["artifact"]["bound"] is True
    code, out = _cli("--audit-dsa", path, "ML-DSA-99")
    assert code == 2
    code, out = _cli("--audit-dsa", path, "ML-DSA-65", "--accumulated", "0", "--dsa-symbol", "bogus=x")
    assert code == 2


def test_dsa_vendor_rows_and_mutants_are_well_formed():
    import re
    mod, _ = _vendor_audit()
    rows = mod.load_dsa_table()
    assert {r["build"] for r in rows} == set(mod.DSA_BUILDS)
    for row in rows:
        assert re.fullmatch(r"[0-9a-f]{40}", row["commit"]), row["library"]
        assert set(row["results"]) == set(row["sets"]) == set(row["not_applicable"])
        for ps in row["sets"]:
            assert set(row["results"][ps]) <= set(mod.DSA_STAGES + mod.DSA_EDGE_STAGES
                                                  + mod.ACC_STAGES)
            assert row["results"][ps]["keyGen"] == [25, 25]
        assert row["mutants"], row["library"]
        for m in row["mutants"]:
            assert m["find"] != m["replace"] and m["fails"]
            assert set(m["fails"]) <= set(mod.DSA_STAGES + mod.DSA_EDGE_STAGES + ("rng",))


def test_audits_md_matches_the_pinned_dsa_vendor_table():
    mod, root = _vendor_audit()
    text = (root / "AUDITS.md").read_text()
    assert mod.DSA_BEGIN in text and mod.DSA_END in text
    published = text.split(mod.DSA_BEGIN, 1)[1].split(mod.DSA_END, 1)[0].strip()
    assert published == mod.dsa_markdown(mod.load_dsa_table()).strip(), (
        "AUDITS.md is out of date: paste the ML-DSA table from "
        "`python3 tools/vendor_audit.py --markdown` between the vendor-audits-dsa markers")


# ----------------------------------------------------------------------
# LMS/HSS and XMSS/XMSS^MT (RFC 8554, RFC 8391, SP 800-208)
# ----------------------------------------------------------------------

def test_lmots_and_wots_parameters_match_the_standards():
    """p and ls from RFC 8554 Table 1 / SP 800-208 Table 2; WOTS+ len from
    RFC 8391 §5.2 / SP 800-208 §5. Computed, then held to the tables."""
    from pq_verify import hbs as H
    table = {(32, 1): (265, 7), (32, 2): (133, 6), (32, 4): (67, 4), (32, 8): (34, 0),
             (24, 1): (200, 8), (24, 2): (101, 6), (24, 4): (51, 4), (24, 8): (26, 0)}
    for (n, w), want in table.items():
        assert H.lmots_params(n, w) == want, (n, w)
    assert len(H.LMOTS) == 16 and len(H.LMS) == 20
    assert H.LMOTS[0x05][0] == "LMOTS_SHA256_N24_W1" and H.LMOTS[0x10][0] == "LMOTS_SHAKE_N24_W8"
    assert H.LMS[0x0A][0] == "LMS_SHA256_M24_H5" and H.LMS[0x18][0] == "LMS_SHAKE_M24_H25"
    lens = {p.n: p.len for p in H.XMSS_SETS.values()}
    assert lens == {24: 51, 32: 67, 64: 131}
    assert H.XMSS_SETS[("XMSS", 1)].name == "XMSS-SHA2_10_256"
    assert H.XMSS_SETS[("XMSS", 0x0D)].name == "XMSS-SHA2_10_192"
    assert H.XMSS_SETS[("XMSS", 0x15)].name == "XMSS-SHAKE256_20_192"
    assert H.XMSS_SETS[("XMSS", 0x0D)].pad == 4 and H.XMSS_SETS[("XMSS", 0x10)].pad == 32


def test_nist_lms_acvp_is_complete():
    from pq_verify.hbs_suite import pqverify_lms_acvp
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_lms_acvp()
    assert (r["passed"], r["total"]) == (87, 87), r["failures"][:3]
    assert r["vectors"] == "pinned (NIST ACVP-Server 2972def)"
    assert sum(t for k, (p, t) in r["detail"].items() if k.startswith("keyGen")) == 9
    assert sum(t for k, (p, t) in r["detail"].items() if k.startswith("sigVer")) == 16
    assert sum(t for k, (p, t) in r["detail"].items() if k.startswith("sigGen")) == 62


def test_lms_xmss_other_sources_verify_and_report_what_did_not_run():
    from pq_verify.hbs_suite import pqverify_hbs
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_hbs(budget=0)
    assert r["verified"] and (r["passed"], r["total"]) == (1441, 1441)
    d = r["detail"]
    assert d["RFC 8554 HSS verify"] == (2, 2)
    assert d["liboqs XMSS^MT verify"] == (16, 16)
    assert d["liboqs XMSS verify"] == (21, 21)
    for fam in ("SHA256_M24", "SHA256_M32", "SHAKE_M24", "SHAKE_M32"):
        assert d[f"pqc-kat LMS sigVer {fam}"] == (80, 80)
    # budget 0: no tree is built, and every skipped case is counted, not passed
    assert not any("keyGen" in k for k in d)
    assert r["not_run_total"] == 2096
    assert all(v[1].startswith("tree over budget") for v in r["not_run"].values())


def test_lms_trees_are_byte_exact_on_every_family():
    """One height-5 tree per hash family: key generation and a signature
    (with the hash-sigs randomizer derivation) byte-exact."""
    import gzip, json, pathlib
    from pq_verify import hbs as H
    vec = pathlib.Path(__file__).resolve().parent.parent / "pq_verify" / "vectors"
    with gzip.open(vec / "hbs_vectors.json.gz", "rt") as fh:
        b = json.load(fh)
    seen = set()
    for fam in ("SHA256-M24", "SHA256-M32", "SHAKE-M24", "SHAKE-M32"):
        doc = json.loads(b[f"pqc-kat/LMS/LMS-sigGen-1.0-{fam}-H5_H10/internalProjection.json"])
        g = next(g for g in doc["testGroups"] if g["lmsMode"].endswith("_H5")
                 and g["lmOtsMode"].endswith("_W4"))
        lt, ot = H.LMS_BY_NAME[g["lmsMode"]], H.LMOTS_BY_NAME[g["lmOtsMode"]]
        seed, I = bytes.fromhex(g["seed"]), bytes.fromhex(g["i"])
        tree = H.LMSTree(lt, ot, seed, I)
        assert tree.public_key.hex().upper() == g["publicKey"].upper(), fam
        t = g["tests"][0]
        q = int(t["q"])
        C = H.LMOTS[ot][1](I + H.u32(q) + H.u16(0xFFFD) + b"\xff" + seed)
        assert tree.sign(bytes.fromhex(t["message"]), q, C).hex().upper() == t["signature"].upper()
        seen.add(fam)
    assert len(seen) == 4


def test_xmss_tree_is_byte_exact_sp800_208_keygen():
    """SP 800-208's PRF_keygen derivation, a 192-bit set: the whole height-10
    tree and one signature, byte-exact (about 6 s)."""
    import gzip, json, pathlib
    from pq_verify import hbs as H
    from pq_verify.hbs_suite import _xmss_sig
    vec = pathlib.Path(__file__).resolve().parent.parent / "pq_verify" / "vectors"
    with gzip.open(vec / "hbs_vectors.json.gz", "rt") as fh:
        b = json.load(fh)
    p = json.loads(b["pqc-kat/XMSS/XMSS-sigGen-SHA256-N24-H10/prompt.json"])
    e = json.loads(b["pqc-kat/XMSS/XMSS-sigGen-SHA256-N24-H10/expectedResults.json"])
    g = p["testGroups"][0]
    P = H.XMSS_SETS[("XMSS", int(g["OID"]))]
    tree = H.XMSSTree(P, bytes.fromhex(g["S_XMSS"]), bytes.fromhex(g["SK_PRF"]),
                      bytes.fromhex(g["I"]))
    assert tree.root.hex().upper() == g["PK_root"].upper()
    t, ex = g["tests"][0], e["testGroups"][0]["tests"][0]
    msg = bytes.fromhex(t["message"])
    sig = _xmss_sig(bytes.fromhex(ex["signature"]), msg, P)
    assert tree.sign(msg, int.from_bytes(sig[:4], "big")) == sig


def test_lms_and_xmss_verifiers_reject_every_tampering():
    """Negative controls: a valid signature with any one byte changed (in q,
    C, the OTS chains, the type fields or the path), truncated, extended, or
    under a key of another type, must be rejected."""
    import gzip, json, pathlib
    from pq_verify import hbs as H
    from pq_verify.hbs_suite import _xmss_sig, _c_arrays
    vec = pathlib.Path(__file__).resolve().parent.parent / "pq_verify" / "vectors"
    with gzip.open(vec / "hbs_vectors.json.gz", "rt") as fh:
        b = json.load(fh)
    doc = json.loads(b["pqc-kat/LMS/LMS-sigGen-1.0-SHAKE-M24-H5_H10/internalProjection.json"])
    g = doc["testGroups"][0]
    pk, t = bytes.fromhex(g["publicKey"]), g["tests"][0]
    msg, sig = bytes.fromhex(t["message"]), bytes.fromhex(t["signature"])
    assert H.lms_verify(pk, msg, sig)
    for pos in sorted({0, 3, 7, 8, 20, len(sig) // 2, len(sig) - 40, len(sig) - 1}):
        bad = bytearray(sig)
        bad[pos] ^= 1
        assert not H.lms_verify(pk, msg, bytes(bad)), pos
    assert not H.lms_verify(pk, msg, sig[:-1])
    assert not H.lms_verify(pk, msg, sig + b"\x00")
    assert not H.lms_verify(pk, msg + b"\x00", sig)
    assert not H.lms_verify(pk[:4] + H.u32(H.LMOTS_BY_NAME["LMOTS_SHAKE_N24_W8"]) + pk[8:], msg, sig)
    # q at or beyond 2^h
    h = H.LMS[int.from_bytes(pk[:4], "big")][3]
    assert not H.lms_verify(pk, msg, H.u32(1 << h) + sig[4:])
    # HSS: the RFC cases, then L that disagrees with the signature
    case = _c_arrays(b["hash-sigs/test_testvector.c"])[0]
    assert H.hss_verify(case["public_key"], case["message"], case["signature"])
    assert not H.hss_verify(case["public_key"], case["message"] + b".", case["signature"])
    assert not H.hss_verify(H.u32(3) + case["public_key"][4:], case["message"], case["signature"])
    # XMSS
    p = json.loads(b["pqc-kat/XMSS/XMSS-sigGen-SHAKE256-N32-H10/prompt.json"])
    e = json.loads(b["pqc-kat/XMSS/XMSS-sigGen-SHAKE256-N32-H10/expectedResults.json"])
    g = p["testGroups"][0]
    P = H.XMSS_SETS[("XMSS", int(g["OID"]))]
    xpk = H.u32(int(g["OID"])) + bytes.fromhex(g["PK_root"]) + bytes.fromhex(g["I"])
    xmsg = bytes.fromhex(g["tests"][0]["message"])
    xsig = _xmss_sig(bytes.fromhex(e["testGroups"][0]["tests"][0]["signature"]), xmsg, P)
    assert H.xmss_verify(xpk, xmsg, xsig)
    for pos in (0, 3, 4, 40, len(xsig) // 2, len(xsig) - 1):
        bad = bytearray(xsig)
        bad[pos] ^= 0x80
        assert not H.xmss_verify(xpk, xmsg, bytes(bad)), pos
    assert not H.xmss_verify(xpk, xmsg, xsig[:-1])
    assert not H.xmss_verify(xpk, xmsg, H.u32(1 << P.h) + xsig[4:])
    # signed-message form whose appended copy differs from the message
    assert _xmss_sig(xsig + xmsg[:-1] + b"\x00", xmsg, P) is None


def test_hbs_bundle_is_pinned_and_checked(tmp_path):
    import gzip, json, pathlib, sys
    root = pathlib.Path(__file__).resolve().parent.parent
    sys.path.insert(0, str(root / "tools"))
    import pin_hbs_vectors as P
    assert P.verify() == []
    m = json.loads((root / "pq_verify" / "vectors" / "HBS_MANIFEST.json").read_text())
    assert set(m["sources"]) == {"pqc-kat", "liboqs", "hash-sigs"}
    for s in m["sources"].values():
        assert len(s["commit"]) == 40
    # the doctor blocks an altered entry
    D, _ = _doctor()
    repo = _doctor_repo(tmp_path)
    arc = repo / "pq_verify" / "vectors" / "hbs_vectors.json.gz"
    with gzip.open(arc, "rt") as fh:
        entries = json.load(fh)
    entries["hash-sigs/test_testvector.c"] = entries["hash-sigs/test_testvector.c"].replace(
        "0x54,0x68", "0x54,0x69", 1)
    with gzip.open(arc, "wt") as fh:
        json.dump(entries, fh)
    code, doc, st = _doctor_run(repo, "--fast")
    assert code == 1 and st["hbs:manifest"] == "BLOCK"


def test_lms_xmss_report_and_gate():
    from pq_verify.report import to_json_hbs
    doc = to_json_hbs({"verified": False, "passed": 9, "total": 10,
                       "detail": {"x": (9, 10)}, "not_run": {"y": [5, "tree over budget"]},
                       "not_run_total": 5, "failures": [{"stage": "x", "case": "c"}],
                       "budget": 0, "vectors": "v", "reference": "pq_verify.hbs"})
    assert doc["schema"] == "pq-verify/hbs-result"
    assert doc["status"] == "FINDINGS PRESENT" and doc["summary"]["not_run"] == 5
    assert doc["not_run"]["y"]["count"] == 5


# ----------------------------------------------------------------------
# --audit-hbs: a vendor's own LMS/HSS and XMSS library, through a pqv_hbs
# adapter. The pinned libraries (cisco/hash-sigs, xmss-reference) and their
# mutants run in CI; here a shim whose adapter functions call back into
# pq_verify.hbs exercises the ctypes path offline, with faults planted.
# ----------------------------------------------------------------------

def _hbs_shim(tmp_path, verify=None, sign_c=None, lms_only=False, no_keygen=False,
              state=False):
    """state: False (no state support), True (a correct stateful LMS key on
    LMS_SHA256_M32_H5/LMOTS_SHA256_N32_W1), or a planted state bug:
    'no_advance', 'memory_only', 'no_refuse'."""
    import ctypes as C, pathlib, shutil, subprocess, struct
    from pq_verify import hbs as H
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    root = pathlib.Path(__file__).resolve().parent.parent
    so = tmp_path / f"libhbsshim{len(list(tmp_path.glob('*.so')))}.so"
    subprocess.run(["gcc", "-O1", "-fPIC", "-shared", "-I",
                    str(root / "pq_verify" / "harness" / "hbs"), "-o", str(so),
                    str(root / "tests" / "data" / "hbs_shim.c")],
                   check=True, capture_output=True)
    lib = C.CDLL(str(so))
    U8, SZ, PSZ = C.POINTER(C.c_uint8), C.c_size_t, C.POINTER(C.c_size_t)
    SUP = C.CFUNCTYPE(C.c_int, C.c_uint32, C.c_uint32, C.c_uint32)
    VER = C.CFUNCTYPE(C.c_int, C.c_uint32, U8, SZ, U8, SZ, U8, SZ)
    KG = C.CFUNCTYPE(C.c_int, C.c_uint32, C.c_uint32, C.c_uint32, U8, SZ, U8, PSZ)
    SG = C.CFUNCTYPE(C.c_int, C.c_uint32, C.c_uint32, C.c_uint32, U8, SZ, C.c_uint64,
                     U8, SZ, U8, PSZ)
    at = lambda p, n: C.string_at(p, n) if n else b""

    def sup(s, t, o):
        if s != 1 and lms_only:
            return 0
        caps = 1 if no_keygen else 7
        if state and s == 1 and (t, o) == (5, 1):
            caps |= 8
        return caps

    def ver(s, pk, pkl, m, ml, sig, sl):
        args = (at(pk, pkl), at(m, ml), at(sig, sl))
        if verify:
            return 0 if verify(s, *args) else 1
        ok = H.hss_verify(*args) if s == 1 else H.xmss_verify(*args, mt=s == 3)
        return 0 if ok else 1

    def tree(s, t, o, seed):
        if s == 1:
            m = H.LMS[t][2]
            return H.LMSTree(t, o, seed[:m], seed[m:m + 16])
        P = H.XMSS_SETS[("XMSS", t)]
        return H.XMSSTree(P, seed[:P.n], seed[P.n:2 * P.n], seed[2 * P.n:3 * P.n])

    def kg(s, t, o, seed, sl, pk, pkl):
        tr = tree(s, t, o, at(seed, sl))
        out = H.u32(1) + tr.public_key if s == 1 else tr.public_key(t)
        C.memmove(pk, out, len(out)); pkl[0] = len(out)
        return 0

    def sg(s, t, o, seed, sl, idx, m, ml, sig, sigl):
        tr = tree(s, t, o, at(seed, sl))
        msg = at(m, ml)
        if s == 1:
            Cr = (sign_c or (lambda tr, q: H.LMOTS[o][1](
                tr.I + H.u32(q) + H.u16(0xFFFD) + b"\xff" + tr.seed)))(tr, idx)
            out = H.u32(0) + tr.sign(msg, idx, Cr)
        else:
            out = tr.sign(msg, idx)
        C.memmove(sig, out, len(out)); sigl[0] = len(out)
        return 0

    keep = (SUP(sup), VER(ver), KG(kg), SG(sg))
    lib.pqvtest_hbs_register(*keep)
    if state:
        import json as _json, os as _os
        P = C.c_char_p
        SKG = C.CFUNCTYPE(C.c_int, C.c_uint32, C.c_uint32, C.c_uint32, U8, SZ, P, U8, PSZ)
        SSG = C.CFUNCTYPE(C.c_int, C.c_uint32, P, U8, SZ, U8, PSZ)
        SSK = C.CFUNCTYPE(C.c_int, C.c_uint32, P, C.c_uint64)
        memory, trees = {}, {}

        def load(path):
            with open(path) as fh:
                d = _json.load(fh)
            if state == "memory_only" and path in memory:
                d["next"] = memory[path]
            return d

        def save(path, d):
            if state == "memory_only":
                memory[path] = d["next"]      # never reaches the file
                return
            with open(path, "w") as fh:
                _json.dump(d, fh)

        def skg(s, t, o, seed, sl, st, pk, pkl):
            path = st.decode()
            if _os.path.exists(path):
                return -1
            sd = at(seed, sl)
            with open(path, "w") as fh:
                _json.dump({"t": t, "o": o, "seed": sd.hex(), "next": 0}, fh)
            return kg(s, t, o, seed, sl, pk, pkl)

        def ssg(s, st, m, ml, sig, sigl):
            path = st.decode()
            d = load(path)
            q, h = d["next"], H.LMS[d["t"]][3]
            if q >= 1 << h:
                if state != "no_refuse":
                    return -1
                q %= 1 << h                   # wraps: leaf 0 again
            if state != "no_advance":
                d["next"] = d["next"] + 1
            save(path, d)
            sd = bytes.fromhex(d["seed"])
            key = (d["t"], d["o"], sd)
            if key not in trees:
                trees[key] = tree(1, d["t"], d["o"], sd)
            tr, o = trees[key], d["o"]
            Cr = H.LMOTS[o][1](tr.I + H.u32(q) + H.u16(0xFFFD) + b"\xff" + tr.seed)
            out = H.u32(0) + tr.sign(at(m, ml), q, Cr)
            C.memmove(sig, out, len(out)); sigl[0] = len(out)
            return 0

        def ssk(s, st, nxt):
            path = st.decode()
            d = load(path)
            if nxt < d["next"]:
                return -1
            d["next"] = nxt
            if state == "memory_only":
                memory[path] = nxt
            with open(path, "w") as fh:     # skip is the audit's, not the bug's
                _json.dump(dict(d, next=nxt), fh)
            return 0

        skeep = (SKG(skg), SSG(ssg), SSK(ssk))
        lib.pqvtest_hbs_register_state(*skeep)
        keep = keep + skeep
    _IN_PROCESS_SHIMS.add(str(so))
    return str(so), (lib, keep)


def _audit_hbs(path, **kw):
    from pq_verify.hbs_audit import pqverify_audit_hbs
    kw.setdefault("budget", 100_000)          # LMS h = 5 trees, in Python
    kw.setdefault("per_group", 1)
    with contextlib.redirect_stdout(io.StringIO()):
        return pqverify_audit_hbs(path, **kw)


def test_hbs_audit_passes_a_correct_library_and_runs_every_stage(tmp_path):
    path, keep = _hbs_shim(tmp_path)
    r = _audit_hbs(path)
    assert r["verified"], r["failures"][:3]
    d = r["detail"]
    for stage in ("LMS verify [NIST]", "LMS verify [pqc-kat]", "LMS verify [liboqs]",
                  "LMS verify [RFC 8554]", "XMSS verify [pqc-kat]", "XMSS verify [liboqs]",
                  "XMSS^MT verify [liboqs]", "LMS keyGen [pqc-kat]", "LMS sigGen [pqc-kat]",
                  "LMS malformed", "XMSS malformed", "XMSS^MT malformed"):
        assert d.get(stage, (0, 0))[1] > 0, stage
    assert d["LMS verify [NIST]"] == (78, 78)
    assert r["not_run_total"] > 0          # over budget or sampled: counted, not passed
    assert all(v[1] for v in r["not_run"].values())


def test_hbs_audit_names_every_stage_its_vectors_have(tmp_path):
    """The audit requires the stages in VECTOR_STAGES, so that one which no
    case reached is not run. One missing from the list would go unmissed."""
    from pq_verify import hbs_audit as A
    kinds = {"verify": "verify", "keygen": "keyGen", "sign": "sigGen"}
    had = {f"{A.SCHEME_NAME[c['scheme']]} {kinds[c['kind']]} [{c['source']}]" for c in A.cases()}
    assert set(A.VECTOR_STAGES) == had and len(A.VECTOR_STAGES) == len(had)


def test_hbs_audit_catches_a_verifier_that_accepts_everything(tmp_path):
    path, keep = _hbs_shim(tmp_path, verify=lambda s, pk, m, sig: True)
    r = _audit_hbs(path, budget=0)
    assert not r["verified"]
    for stage in ("LMS malformed", "XMSS malformed", "LMS verify [pqc-kat]"):
        p, t = r["detail"][stage]
        assert p < t, stage


def test_hbs_audit_catches_a_wrong_randomizer(tmp_path):
    """C from random bytes instead of the ACVP derivation: every signature
    still verifies, none is byte-exact."""
    from pq_verify import hbs as H
    path, keep = _hbs_shim(tmp_path, sign_c=lambda tr, q: bytes(H.LMS[tr.lms_type][2]))
    r = _audit_hbs(path)
    p, t = r["detail"]["LMS sigGen [pqc-kat]"]
    assert t and p == 0
    assert r["detail"]["LMS verify [pqc-kat]"][0] == r["detail"]["LMS verify [pqc-kat]"][1]


def test_hbs_audit_reports_what_the_library_lacks_as_not_applicable(tmp_path):
    path, keep = _hbs_shim(tmp_path, lms_only=True, no_keygen=True)
    r = _audit_hbs(path, budget=0)
    assert not any(k.startswith("XMSS") for k in r["detail"])
    na = r["not_applicable"]
    assert "does not implement XMSS" in na["XMSS verify"][1]
    assert "no keyGen" in na["LMS keyGen"][1] and "no sigGen" in na["LMS sigGen"][1]
    assert r["not_applicable_total"] > 0


def test_hbs_malformations_are_each_rejected_by_the_reference():
    """Every derived malformation the audit scores is one pq-verify's own
    verifier rejects; and each changes the signature or key."""
    from pq_verify.hbs_audit import cases, malformed, _reference_verify
    seen = set()
    for c in cases():
        if c["kind"] != "verify" or not c["want"] or c["set"] in seen:
            continue
        seen.add(c["set"])
        assert _reference_verify(c["scheme"], c["pk"], c["msg"], c["sig"]), c["label"]
        for what, pk, msg, sig in malformed(c):
            assert (pk, msg, sig) != (c["pk"], c["msg"], c["sig"]), what
        if len(seen) > 12:
            break


def test_hbs_adapter_loader_refuses_a_library_without_the_abi(tmp_path):
    import shutil, subprocess
    from pq_verify.hbs_audit import HBSAdapter, AdapterError
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    src = tmp_path / "x.c"
    src.write_text("int unrelated(void) { return 0; }\n")
    so = tmp_path / "libx.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-o", str(so), str(src)], check=True)
    with pytest.raises(AdapterError):
        HBSAdapter(str(so))


def test_hbs_vendor_rows_and_mutants_are_well_formed_and_published():
    import re
    mod, root = _vendor_audit()
    rows = mod.load_hbs_table()
    assert {r["build"] for r in rows} == set(mod.HBS_BUILDS)
    for row in rows:
        assert re.fullmatch(r"[0-9a-f]{40}", row["commit"]), row["library"]
        assert row["mutants"]
        for m in row["mutants"]:
            assert m["fails"] and set(m["fails"]) <= set(row["results"]), m["name"]
    text = (root / "AUDITS.md").read_text()
    assert mod.HBS_BEGIN in text and mod.HBS_END in text
    published = text.split(mod.HBS_BEGIN, 1)[1].split(mod.HBS_END, 1)[0].strip()
    assert published == mod.hbs_markdown(rows).strip(), (
        "AUDITS.md is out of date: paste the LMS/XMSS table from "
        "`python3 tools/vendor_audit.py --markdown` between the vendor-audits-hbs markers")


def test_hbs_audit_report_and_rule():
    from pq_verify.report import to_json_hbs_audit
    doc = to_json_hbs_audit(as_audited(
        {"LMS malformed": (1, 2)}, failures=[{"stage": "LMS malformed", "case": "x: q = 2^h",
                                              "detail": "accepted"}],
        not_applicable={}, not_run={}, name="lib"), library="lib.so")
    assert doc["schema"] == "pq-verify/hbs-audit-result"
    assert doc["status"] == "FINDINGS PRESENT"
    assert "q = 2^h" in doc["findings"][0] and doc["finding_rules"][0] == "PQV009"


# ----------------------------------------------------------------------
# 2.10.0: a verdict that cannot be faked, and a gate that cannot be forgotten
# ----------------------------------------------------------------------

def _answer_fresh(prompt, tamper=None):
    """Answer a fresh prompt the way an implementation would: by computing."""
    from pq_verify import fresh as F
    from pq_verify.core import check_encapsulation_key, check_decapsulation_key
    ps = prompt["parameterSet"]
    H, B = (lambda b: b.hex()), bytes.fromhex
    if ps.startswith("ML-KEM"):
        import kyber_py.ml_kem as m
        K = getattr(m, ps.replace("-", "_"))
    else:
        import dilithium_py.ml_dsa as m
        O = getattr(m, ps.replace("-", "_"))
    suites = []
    for s in prompt["suites"]:
        groups = []
        for g in s["testGroups"]:
            tests = []
            for t in g["tests"]:
                a, fn, mode = {"tcId": t["tcId"]}, g.get("function"), s["mode"]
                if s["algorithm"] == "ML-KEM":
                    if mode == "keyGen":
                        ek, dk = K._keygen_internal(B(t["d"]), B(t["z"]))
                        a.update(ek=H(ek), dk=H(dk))
                    elif fn == "encapsulation":
                        k, c = K._encaps_internal(B(t["ek"]), B(t["m"]))
                        a.update(c=H(c), k=H(k))
                    elif fn == "decapsulation":
                        a["k"] = H(K._decaps_internal(B(t["dk"]), B(t["c"])))
                    elif fn == "encapsulationKeyCheck":
                        a["testPassed"] = check_encapsulation_key(B(t["ek"]), ps)
                    else:
                        a["testPassed"] = check_decapsulation_key(B(t["dk"]), ps)
                elif mode == "keyGen":
                    pk, sk = O._keygen_internal(B(t["seed"]))
                    a.update(pk=H(pk), sk=H(sk))
                elif mode == "sigGen":
                    rnd = B(t["rnd"]) if "rnd" in t else bytes(32)
                    a["signature"] = H(F._dsa_sign(O, B(t["sk"]), g, t, rnd))
                else:
                    a["testPassed"] = F._dsa_verify(O, B(t["pk"]), g, t,
                                                    B(t["signature"]))
                tests.append(a)
            groups.append({"tgId": g["tgId"], "tests": tests})
        suites.append({"suite": s["suite"], "testGroups": groups})
    doc = {"promptId": prompt["promptId"], "parameterSet": ps, "suites": suites}
    if tamper:
        tamper(doc)
    return doc


def _fresh_round(tmp_path, ps, count=2):
    import json as _json
    key, prompt = tmp_path / f"{ps}.key", tmp_path / f"{ps}.prompt.json"
    code, out = _cli("--emit-prompt", ps, "--fresh-key", str(key),
                     "--fresh-count", str(count), "--prompt-out", str(prompt))
    assert code == 0, out
    return key, _json.loads(prompt.read_text())


@pytest.mark.parametrize("ps", ["ML-KEM-512", "ML-DSA-44"])
def test_fresh_prompt_round_trip_verifies_a_computing_responder(tmp_path, ps):
    """Questions derived from an auditor-held seed, answered by computation,
    re-derived and scored at verification: VERIFIED, exit 0."""
    pytest.importorskip("kyber_py")
    pytest.importorskip("dilithium_py")
    import json as _json, stat
    key, prompt = _fresh_round(tmp_path, ps)
    seed = _json.loads(key.read_text())["seed"]
    assert prompt["fresh"] is True and seed.lower() not in _json.dumps(prompt).lower()
    assert stat.S_IMODE(key.stat().st_mode) == 0o600
    resp = tmp_path / "r.json"
    resp.write_text(_json.dumps(_answer_fresh(prompt)))
    code, out = _cli("--verify-response", str(resp), "--fresh-key", str(key))
    assert code == 0 and "RESULT: VERIFIED" in out, out
    assert "fresh questions" in out


def test_fresh_prompt_carries_no_answer(tmp_path):
    """No expected value appears anywhere in the prompt file."""
    pytest.importorskip("kyber_py")
    from pq_verify.fresh import read_key, build
    key, prompt = _fresh_round(tmp_path, "ML-KEM-768", count=4)
    k = read_key(str(key))
    _q, expected = build(k["param_set"], k["seed"], k["count"])
    text = (tmp_path / "ML-KEM-768.prompt.json").read_text().upper()
    for suite in expected.values():
        for ans in suite.values():
            for v in ans.values():
                if isinstance(v, str):
                    assert v.upper() not in text


def test_fresh_response_one_wrong_byte_is_a_finding(tmp_path):
    pytest.importorskip("dilithium_py")
    import json as _json
    key, prompt = _fresh_round(tmp_path, "ML-DSA-44")

    def tamper(doc):
        t = doc["suites"][1]["testGroups"][0]["tests"][0]
        t["signature"] = t["signature"][:-2] + ("00" if t["signature"][-2:] != "00" else "01")
    resp = tmp_path / "r.json"
    resp.write_text(_json.dumps(_answer_fresh(prompt, tamper)))
    code, out = _cli("--verify-response", str(resp), "--fresh-key", str(key))
    assert code == 1 and "FINDINGS PRESENT" in out and "first differs at byte" in out


def test_published_answers_do_not_pass_a_fresh_prompt(tmp_path):
    """Replaying NIST's public answers -- the attack on the pinned prompt --
    scores nothing against fresh questions."""
    pytest.importorskip("kyber_py")
    import json as _json
    from pq_verify.response import _load, _source
    key, prompt = _fresh_round(tmp_path, "ML-KEM-512")
    local = _source()
    suites = []
    for s in prompt["suites"]:
        E = _load(local, s["suite"], "expectedResults.json")
        suites.append({"suite": s["suite"], "testGroups": E["testGroups"]})
    resp = tmp_path / "replay.json"
    resp.write_text(_json.dumps({"promptId": prompt["promptId"],
                                 "parameterSet": "ML-KEM-512", "suites": suites}))
    code, out = _cli("--verify-response", str(resp), "--fresh-key", str(key))
    assert code == 1 and "RESULT: VERIFIED" not in out


def test_fresh_key_is_never_overwritten_and_must_match(tmp_path):
    pytest.importorskip("kyber_py")
    key, _p = _fresh_round(tmp_path, "ML-KEM-512")
    before = key.read_bytes()
    code, out = _cli("--emit-prompt", "ML-KEM-512", "--fresh-key", str(key),
                     "--prompt-out", str(tmp_path / "again.json"))
    assert code == 2 and "never overwritten" in out and key.read_bytes() == before
    code, _o = _cli("--verify-response", str(tmp_path / "missing.json"),
                    "--fresh-key", str(tmp_path / "nope.key"))
    assert code == 1


def test_fresh_derivation_is_deterministic_and_seed_dependent():
    pytest.importorskip("kyber_py")
    pytest.importorskip("slhdsa")
    from pq_verify.fresh import build
    from pq_verify.response import _prompt_id
    for ps in ("ML-KEM-512", "SLH-DSA-SHA2-128f"):
        a = build(ps, b"\x01" * 32, 1)
        assert a == build(ps, b"\x01" * 32, 1)
        assert _prompt_id(a[0]) != _prompt_id(build(ps, b"\x02" * 32, 1)[0])


def test_published_prompt_says_its_answers_are_public(tmp_path):
    code, out = _cli("--emit-prompt", "ML-KEM-512", "--prompt-out",
                     str(tmp_path / "p.json"))
    assert code == 0 and "PUBLISHED" in out


def test_gating_is_the_default(monkeypatch):
    """--acvp-all that failed used to exit 0 without --fail-on-finding, and
    the GitHub Action never passed it: a failed run published verified=true."""
    import pq_verify.cli as cli
    bad = {"verified": False, "passed": 1, "total": 2, "detail": {}}
    good = {"verified": True, "passed": 2, "total": 2, "detail": {}, "modes": []}
    monkeypatch.setattr(cli, "pqverify_acvp_all", lambda **k: {
        "ml_kem": bad, "ml_dsa": good, "slh_dsa": good, "lms": good})
    assert _cli("--acvp-all")[0] == 1
    assert _cli("--acvp-all", "--fail-on-finding")[0] == 1
    assert _cli("--acvp-all", "--no-fail")[0] == 0
    assert _cli("--acvp-all", "--no-fail", "--fail-on-finding")[0] == 2


def test_failed_self_suite_fails_the_exit_status(monkeypatch):
    import pq_verify.cli as cli
    from pq_verify.core import AuditResult
    r = AuditResult("x")
    r.add_test("broken", False)
    monkeypatch.setattr(cli, "run_selftest", lambda quick=False: [r])
    code, out = _cli("--quick")
    assert code == 1 and "self-suite" in out
    assert _cli("--quick", "--no-fail")[0] == 0


def test_api_acvp_all_is_not_verified_when_a_suite_did_not_run(monkeypatch):
    import pq_verify.core as core, pq_verify.hbs_suite as hs
    ok = {"verified": True, "passed": 2, "total": 2, "detail": {}, "modes": []}
    monkeypatch.setattr(core, "pqverify_acvp", lambda **k: None)
    monkeypatch.setattr(core, "pqverify_mldsa_acvp", lambda **k: ok)
    monkeypatch.setattr(core, "pqverify_slhdsa_acvp", lambda **k: ok)
    monkeypatch.setattr(hs, "pqverify_lms_acvp", lambda **k: ok)
    with contextlib.redirect_stdout(io.StringIO()):
        r = core.pqverify_acvp_all(verbose=False)
    assert r["verified"] is False and r["not_run"] == ["ML-KEM"]


@pytest.mark.parametrize("argv", [["--audit-hbs-full"], ["--dsa-abi", "pqcrystals"],
                                  ["--fresh-count", "3"], ["--audit-timeout", "5"],
                                  ["--kem-keypair", "x"]])
def test_a_modifier_without_its_task_is_an_input_error(argv):
    code, out = _cli(*argv)
    assert code == 2 and "does nothing without" in out


_CRASH_KEM = r"""
#include <unistd.h>
int k768_keypair_derand(unsigned char *pk, unsigned char *sk, const unsigned char *c) {
#ifdef HANG
    for (;;) sleep(1);
#else
    volatile int *p = 0; *p = 1;
#endif
    return 0;
}
int k768_enc_derand(unsigned char *ct, unsigned char *ss, const unsigned char *pk,
                    const unsigned char *c) { return 0; }
int k768_dec(unsigned char *ss, const unsigned char *ct, const unsigned char *sk) { return 0; }
"""


def _crash_kem(tmp_path, hang=False):
    import shutil, subprocess
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    src = tmp_path / "crash.c"
    src.write_text(_CRASH_KEM)
    so = tmp_path / ("libhang768.so" if hang else "libcrash768.so")
    subprocess.run(["gcc", "-shared", "-fPIC", *(["-DHANG"] if hang else []),
                    "-o", str(so), str(src)], check=True)
    return str(so)


def test_a_crashing_library_is_reported_not_fatal(tmp_path):
    """A SIGSEGV inside the vendor library used to take pq-verify down with
    it: no report, a bare signal in CI. The audit now runs in a child."""
    import json as _json
    so = _crash_kem(tmp_path)
    rpt = tmp_path / "r.json"
    code, out = _cli("--audit-kem", so, "ML-KEM-768", "--accumulated", "0", "--json", str(rpt))
    # a null write is SIGSEGV on Linux; macOS may deliver SIGBUS
    sig = "SIGSEGV" if "SIGSEGV" in out else "SIGBUS"
    assert code == 1 and sig in out
    d = _json.loads(rpt.read_text())
    assert d["status"] == "CANNOT VERIFY" and sig in d["findings"][0]
    assert d["artifact"]["isolation"] == "child process"


def test_a_hanging_library_times_out(tmp_path):
    so = _crash_kem(tmp_path, hang=True)
    code, out = _cli("--audit-kem", so, "ML-KEM-768", "--accumulated", "0", "--audit-timeout", "3")
    assert code == 1 and "did not finish within 3 s" in out


def test_the_artifact_binds_every_object_the_audit_loaded(tmp_path):
    import json as _json, os
    so = _stub_kem(tmp_path, None)
    rpt = tmp_path / "r.json"
    _cli("--audit-kem", so, "ML-KEM-768", "--accumulated", "0", "--json", str(rpt))
    a = _json.loads(rpt.read_text())["artifact"]
    if a.get("loaded_objects") is None:
        pytest.skip("no /proc/self/maps on this platform")
    mine = [o for o in a["loaded_objects"]
            if os.path.realpath(o["path"]) == os.path.realpath(so)]
    assert mine and mine[0]["sha256"] == a["sha256"]


# ----------------------------------------------------------------------
# The isolated child under a misbehaving library. Each test is a bug found by
# running a stand-in (tests/data/isolate_targets.py) through pq_verify.isolate.
# ----------------------------------------------------------------------

_ISOLATE_TARGETS = pathlib.Path(__file__).resolve().parent / "data"


def _listed_pids(pidfile):
    try:
        return [int(x) for x in pidfile.read_text().split()]
    except (OSError, ValueError):
        return []


def _gone(pid, within=10.0):
    """Whether pid has stopped running (exited, or left as a zombie)."""
    import os, time
    end = time.monotonic() + within
    while time.monotonic() < end:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return True
        try:
            with open(f"/proc/{pid}/stat") as fh:
                if fh.read().rsplit(")", 1)[1].split()[0] == "Z":
                    return True
        except OSError:
            pass
        time.sleep(0.1)
    return False


def _kill_listed(pidfile):
    """Clean up after a failing test: SIGKILL whatever the stand-in recorded."""
    import os, signal
    for pid in _listed_pids(pidfile):
        try:
            os.kill(pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass


def _run_target(monkeypatch, func, *args, timeout):
    """isolate.run on a stand-in: (result, IsolatedFailure or None, seconds)."""
    import time
    from pq_verify.isolate import run, IsolatedFailure
    monkeypatch.syspath_prepend(str(_ISOLATE_TARGETS))
    t0 = time.monotonic()
    try:
        result, _ = run("isolate_targets", func, args, timeout=timeout)
        return result, None, time.monotonic() - t0
    except IsolatedFailure as exc:
        return None, exc, time.monotonic() - t0


def test_a_crash_after_the_library_starts_a_process_is_a_crash(tmp_path, monkeypatch):
    """A process the library forks inherits the result pipe, so pq-verify
    never saw the child close it: the crash was reported as a timeout, after
    the whole --audit-timeout (an hour by default). The child's exit is now
    watched directly."""
    pidfile = tmp_path / "pids"
    try:
        _, exc, took = _run_target(monkeypatch, "fork_then_crash", str(pidfile), timeout=120)
        assert exc is not None and exc.kind == "crash" and "SIGABRT" in str(exc), exc
        assert took < 60
        assert _listed_pids(pidfile) and all(_gone(p) for p in _listed_pids(pidfile))
    finally:
        _kill_listed(pidfile)


@pytest.mark.parametrize("func, kind", [("fork_then_hang", "timeout"),
                                        ("fork_then_return", None)])
def test_no_process_the_library_starts_outlives_the_audit(tmp_path, monkeypatch, func, kind):
    """The timeout SIGKILLed only the child, so a process the library had
    forked ran on after the audit, and after pq-verify had exited. The child
    now leads a process group of its own, and the group is stopped: at the
    deadline, and after a normal report."""
    pidfile = tmp_path / "pids"
    try:
        result, exc, _ = _run_target(monkeypatch, func, str(pidfile), timeout=10)
        if kind:
            assert exc is not None and exc.kind == kind, exc
        else:
            assert exc is None and result == "returned"
        assert len(_listed_pids(pidfile)) == 2
        assert all(_gone(p) for p in _listed_pids(pidfile))
    finally:
        _kill_listed(pidfile)


def _isolate_script(tmp_path, body):
    """A script that runs isolate.run in a process of its own (spawn needs a
    real __main__), with the repository and the stand-ins on its path."""
    root = pathlib.Path(__file__).resolve().parent.parent
    script = tmp_path / "isolate_run.py"
    script.write_text(
        "import sys, time\n"
        f"sys.path[:0] = [{str(_ISOLATE_TARGETS)!r}, {str(root)!r}]\n"
        "from pq_verify.isolate import run, IsolatedFailure\n"
        "if __name__ == '__main__':\n" + body)
    return script


def test_a_half_written_message_cannot_outlast_the_timeout(tmp_path):
    """Connection.recv() returns only once a whole message has arrived, and
    the parent called it in its main thread: a library that wrote part of one
    into the result pipe held pq-verify past --audit-timeout, for good. The
    messages are now read on a thread of their own. Run in a process of its
    own, so a regression fails here instead of hanging the suite."""
    import os, signal, subprocess, sys
    script = _isolate_script(tmp_path, (
        "    t0 = time.monotonic()\n"
        "    try:\n"
        "        run('isolate_targets', 'stall_mid_message', timeout=3)\n"
        "    except IsolatedFailure as e:\n"
        "        print(e.kind, round(time.monotonic() - t0))\n"))
    p = subprocess.Popen([sys.executable, str(script)], stdout=subprocess.PIPE,
                         text=True, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=90)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        pytest.fail("a half-written message held the audit past --audit-timeout 3")
    kind, secs = out.split()
    assert kind == "timeout" and int(secs) < 30


def test_the_audit_ends_when_pq_verify_does(tmp_path):
    """The child leads its own process group, out of reach of a terminal's
    Ctrl-C and of a kill aimed at pq-verify, so it must end itself, and what
    the library started, when pq-verify goes away."""
    import os, signal, subprocess, sys, time
    pidfile = tmp_path / "pids"
    script = _isolate_script(tmp_path, (
        f"    run('isolate_targets', 'fork_then_hang', ({str(pidfile)!r},), timeout=600)\n"))
    p = subprocess.Popen([sys.executable, str(script)], start_new_session=True)
    try:
        end = time.monotonic() + 60
        while len(_listed_pids(pidfile)) < 2:
            assert time.monotonic() < end and p.poll() is None, "the stand-in never started"
            time.sleep(0.1)
        os.kill(p.pid, signal.SIGKILL)                 # pq-verify, killed outright
        p.wait()
        assert all(_gone(pid) for pid in _listed_pids(pidfile))
    finally:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        _kill_listed(pidfile)


def test_the_loaded_library_is_listed_whatever_its_name_or_path(tmp_path, monkeypatch):
    """/proc/self/maps lines were split at every space and only names with
    '.so' were kept, so a library in 'My Builds/' or named '*.bin' was missing
    from artifact.loaded_objects."""
    import os, shutil
    from pq_verify.isolate import run
    so = _stub_kem(tmp_path, None)
    monkeypatch.syspath_prepend(str(_ISOLATE_TARGETS))
    for target in (tmp_path / "My Builds" / "libstub.so", tmp_path / "stub.bin"):
        target.parent.mkdir(exist_ok=True)
        shutil.copy(so, target)
        _, loaded = run("isolate_targets", "load", (str(target),), timeout=120)
        if loaded is None:
            pytest.skip("no list of mapped objects on this platform")
        paths = {os.path.realpath(o["path"]) for o in loaded}
        assert os.path.realpath(target) in paths, (str(target), sorted(paths))


def test_a_mapped_object_is_hashed_only_while_its_path_names_it(tmp_path, monkeypatch):
    """artifact.loaded_objects pairs each mapped object's inode with the
    sha256 of the file at its path, read after the audit. Nothing checked
    they were one file: a library renamed over, with a file left at the name
    /proc/self/maps then gives the mapped one ('<path> (deleted)'), was
    listed with that file's sha256. Its sha256 is now null; a library whose
    path still names it is hashed as before."""
    import hashlib, os, shutil, sys
    from pq_verify.isolate import run
    if not sys.platform.startswith("linux"):
        pytest.skip("mapped objects are listed with their inodes on Linux")
    monkeypatch.syspath_prepend(str(_ISOLATE_TARGETS))
    so = _stub_kem(tmp_path, None)
    kept, swapped, other = (tmp_path / n for n in ("libkept.so", "libswapped.so", "other.so"))
    for p in (kept, swapped, other):
        shutil.copy(so, p)
    _, loaded = run("isolate_targets", "load", (str(kept),), timeout=120)
    row = [o for o in loaded if os.path.realpath(o["path"]) == os.path.realpath(kept)]
    assert [o["sha256"] for o in row] == [hashlib.sha256(kept.read_bytes()).hexdigest()]
    _, loaded = run("isolate_targets", "load_then_replace", (str(swapped), str(other)),
                    timeout=120)
    rows = [o for o in loaded if "libswapped.so" in o["path"]]
    assert [o["path"].endswith("libswapped.so (deleted)") for o in rows] == [True], rows
    assert rows[0]["sha256"] is None, rows        # the decoy's, before


def test_an_interrupt_while_the_child_is_stopped_still_ends_it(tmp_path, monkeypatch):
    """A child that has reported gets a few seconds to exit by itself. A
    Ctrl-C in those seconds stopped the stopping: the child, and what the
    library had started, ran on, and the audit's two descriptors stayed
    open, in a session that lives on (a notebook's kernel). The group is now
    killed and the descriptors closed, and the interrupt still propagates."""
    import os, time
    from pq_verify import isolate
    monkeypatch.syspath_prepend(str(_ISOLATE_TARGETS))
    fd_dir = "/proc/self/fd" if os.path.isdir("/proc/self/fd") else "/dev/fd"
    isolate.run("os", "getpid", timeout=120)      # what the first spawn opens for good
    real_stop, real_exited = isolate._stop, isolate._has_exited
    stopping = []

    def stop(*a, **kw):
        stopping.append(True)
        return real_stop(*a, **kw)

    def exited(proc):
        if stopping:
            raise KeyboardInterrupt               # Ctrl-C while the child gets time to exit
        return real_exited(proc)
    monkeypatch.setattr(isolate, "_stop", stop)
    monkeypatch.setattr(isolate, "_has_exited", exited)
    pidfile = tmp_path / "pids"
    before = len(os.listdir(fd_dir))
    try:
        with pytest.raises(KeyboardInterrupt):
            isolate.run("isolate_targets", "return_then_linger", (str(pidfile),), timeout=120)
        assert stopping and _listed_pids(pidfile)
        assert all(_gone(p, within=5) for p in _listed_pids(pidfile))
        end = time.monotonic() + 5                # the reading thread closes its end on EOF
        while len(os.listdir(fd_dir)) > before and time.monotonic() < end:
            time.sleep(0.1)
        assert len(os.listdir(fd_dir)) <= before
    finally:
        _kill_listed(pidfile)


_SELF_CHANGING_KEM = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
static int changed;
static void change_my_file(void)          /* as a parallel rebuild might */
{
    Dl_info info;
    if (changed || !dladdr((void *)change_my_file, &info) || !info.dli_fname)
        return;
    FILE *f = fopen(info.dli_fname, "ab");
    if (f) { fputc(0, f); fclose(f); }
    changed = 1;
}
int stub_kem_keypair_derand(uint8_t *pk, uint8_t *sk, const uint8_t *c)
{ (void)pk; (void)sk; (void)c; change_my_file(); return 0; }
int stub_kem_enc_derand(uint8_t *ct, uint8_t *ss, const uint8_t *ek, const uint8_t *m)
{ (void)ct; (void)ss; (void)ek; (void)m; return 0; }
int stub_kem_dec(uint8_t *ss, const uint8_t *ct, const uint8_t *dk)
{ (void)ss; (void)ct; (void)dk; return 0; }
"""


@pytest.mark.parametrize("name", ["libself.so", "self.bin", "My Builds/libself.so"])
def test_a_library_that_changes_during_the_audit_is_not_verified_whatever_its_name(
        tmp_path, name):
    """The after-audit hash was taken only of files /proc/self/maps listed, so
    a library it missed (named without '.so', or in a directory with a space
    in its name) could change between the hash and the load and be reported
    against the old hash. This library rewrites its own file when first
    called; the audited path is now hashed again whatever its name."""
    import json as _json, shutil, subprocess, sys
    if not sys.platform.startswith("linux"):
        pytest.skip("rewrites a library while it is loaded; macOS code signing may refuse")
    cc = shutil.which("cc") or shutil.which("gcc")
    if not cc:
        pytest.skip("no C compiler")
    src = tmp_path / "self.c"
    src.write_text(_SELF_CHANGING_KEM)
    so = tmp_path / name
    so.parent.mkdir(exist_ok=True)
    subprocess.run([cc, "-shared", "-fPIC", "-O1", "-o", str(so), str(src), "-ldl"],
                   check=True)
    rpt = tmp_path / "r.json"
    code, out = _cli("--audit-kem", str(so), "ML-KEM-768", "--accumulated", "0",
                     "--json", str(rpt))
    assert code == 1 and "changed while it was being audited" in out, out[-600:]
    assert _json.loads(rpt.read_text())["status"] == "CANNOT VERIFY"


def test_no_process_a_harness_starts_outlives_the_audit(tmp_path):
    """Only the harness itself was stopped, so a process it started (here a
    wrapper script's background job) ran on after the audit. The harness now
    leads a process group of its own, and the group is stopped."""
    import shutil, sys
    pytest.importorskip("kyber_py")
    pytest.importorskip("dilithium_py")
    if not shutil.which("sh"):
        pytest.skip("no POSIX shell")
    from pq_verify.harness_audit import pqverify_audit_harness
    pidfile = tmp_path / "helper.pid"
    ref = _ISOLATE_TARGETS / "crucible_ref_harness.py"
    cmd = ["sh", "-c", f'sleep 600 & echo $! > "{pidfile}"; exec "{sys.executable}" "{ref}"']
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            r = pqverify_audit_harness(cmd, "ML-KEM-512", verbose=False, accumulated=0,
                                       timeout=10)
        assert r["verified"], r.get("reason")
        assert _listed_pids(pidfile) and _gone(_listed_pids(pidfile)[0])
    finally:
        _kill_listed(pidfile)


def test_a_program_that_runs_vendor_code_ends_with_what_it_started(tmp_path):
    """The Valgrind and exhaustive-test runs captured output through pipes, and
    a process the vendor code started held them open: a run that had finished
    was reported as a timeout, and the process lived on. run_group gives the
    program a process group and files for its output, and ends the group."""
    import shutil, subprocess, time
    from pq_verify.isolate import run_group
    if not shutil.which("sh"):
        pytest.skip("no POSIX shell")
    pidfile = tmp_path / "helper.pid"
    try:
        t0 = time.monotonic()
        p = run_group(["sh", "-c", f'sleep 600 & echo $! > "{pidfile}"; echo done'],
                      timeout=60)
        assert p.returncode == 0 and p.stdout.strip() == "done"
        assert time.monotonic() - t0 < 30
        assert _gone(_listed_pids(pidfile)[0])
        with pytest.raises(subprocess.TimeoutExpired):
            run_group(["sh", "-c", f'sleep 600 & echo $! > "{pidfile}"; sleep 600'],
                      timeout=3)
        assert _gone(_listed_pids(pidfile)[0])
    finally:
        _kill_listed(pidfile)


def test_check_no_harness(tmp_path):
    import pathlib, shutil, subprocess
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    root = pathlib.Path(__file__).resolve().parent.parent
    test_build = tmp_path / "libtest.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-o", str(test_build),
                    str(root / "pq_verify" / "harness" / "pqv_randombytes.c")], check=True)
    code, out = _cli("--check-no-harness", str(test_build))
    assert code == 1 and "randombytes() harness" in out
    clean = _stub_kem(tmp_path, None)
    assert _cli("--check-no-harness", clean)[0] == 0


def test_hbs_verdict_states_a_partial_scope(tmp_path):
    from pq_verify.report import to_json_hbs_audit
    path, keep = _hbs_shim(tmp_path, lms_only=True)
    doc = to_json_hbs_audit(_audit_hbs(path))
    assert doc["status"] == "VERIFIED"
    assert doc["scope"]["complete"] is False
    assert "not applicable" in doc["scope"]["statement"]


def test_symbol_discovery_sees_ifunc_and_weak_exports(tmp_path):
    """CPU-dispatching libraries export their entry points as GNU IFUNCs
    (nm type 'i'); only 'T' used to be read, so they had no symbols at all."""
    import shutil, subprocess
    import sys
    if not (shutil.which("gcc") and shutil.which("nm")):
        pytest.skip("gcc/nm not available")
    if not sys.platform.startswith("linux"):
        pytest.skip("GNU IFUNC is an ELF feature")
    from pq_verify.dsa_audit import exported_symbols
    src = tmp_path / "f.c"
    src.write_text("static int real(void){return 1;}\n"
                   "static void *resolve(void){return (void*)real;}\n"
                   "int lib_sign(void) __attribute__((ifunc(\"resolve\")));\n"
                   "__attribute__((weak)) int lib_verify(void){return 0;}\n")
    so = tmp_path / "libf.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-o", str(so), str(src)], check=True)
    assert {"lib_sign", "lib_verify"} <= set(exported_symbols(str(so)))


# ----------------------------------------------------------------------
# LMS/XMSS key state: a one-time key used twice is broken
# ----------------------------------------------------------------------

def _state_audit(tmp_path, state):
    path, keep = _hbs_shim(tmp_path, lms_only=True, state=state)
    return _audit_hbs(path, per_group=1)


def test_hbs_state_correct_library_passes_every_state_check(tmp_path):
    r = _state_audit(tmp_path, True)
    p, t = r["detail"]["LMS state"]
    assert t == 5 and p == t, r["failures"]
    assert r["verified"]


@pytest.mark.parametrize("bug,check,words", [
    ("no_advance", "no leaf issued twice", "issued"),
    ("memory_only", "state durable before release", "restart"),
    ("no_refuse", "refuses once exhausted", "signed again after leaf 2^h-1"),
])
def test_hbs_state_catches_each_planted_state_bug(tmp_path, bug, check, words):
    r = _state_audit(tmp_path, bug)
    assert not r["verified"]
    hit = [f for f in r["failures"] if f["stage"] == "LMS state" and check in f["case"]]
    assert hit and words in hit[0]["detail"], r["failures"]


def test_hbs_state_without_state_support_is_not_applicable(tmp_path):
    path, keep = _hbs_shim(tmp_path, lms_only=True)
    r = _audit_hbs(path, per_group=1)
    assert "LMS state" not in r["detail"]
    assert "leaf reuse cannot be checked" in r["not_applicable"]["LMS state"][1]
    from pq_verify.report import to_json_hbs_audit
    assert to_json_hbs_audit(r)["scope"]["complete"] is False


def test_a_mutant_must_add_a_failure_the_library_does_not_already_have(tmp_path,
                                                                       monkeypatch):
    """xmss-reference already fails two key-state checks upstream. A mutant
    used to count as caught whenever its stage failed at all -- on that row,
    every mutant 'caught' itself for free."""
    va, _root = _vendor_audit()
    monkeypatch.setattr(va, "mutate", lambda src, m, dest: dest)
    row = {"library": "lib", "build": "b",
           "failing": ["XMSS state: S: every issued signature verifies"],
           "mutants": [{"name": "m", "fails": ["XMSS state"]}]}
    known = {"results": {"XMSS state": [8, 10]},
             "failing": ["XMSS state: S: every issued signature verifies"]}
    new = {"results": {"XMSS state": [7, 10]},
           "failing": ["XMSS state: S: every issued signature verifies",
                       "XMSS state: S: no leaf issued twice"]}
    with contextlib.redirect_stdout(io.StringIO()) as out:
        assert va._check_mutants(row, tmp_path, tmp_path, lambda s, i: "x",
                                 lambda so: known) == 1
    assert "MISSED" in out.getvalue()
    with contextlib.redirect_stdout(io.StringIO()):
        assert va._check_mutants(row, tmp_path, tmp_path, lambda s, i: "x",
                                 lambda so: new) == 0


def test_workflows_pin_their_runner_image():
    """ubuntu-latest moves under us (Ubuntu 26 from 2026-10-19): a new gcc or
    OpenSSL would change what the pinned vendor rows were built with, and a
    reproducible result must name the image it ran on."""
    import pathlib, re
    wf = pathlib.Path(__file__).resolve().parent.parent / ".github" / "workflows"
    if not wf.is_dir():
        pytest.skip("no workflows in this layout")
    floating = [f"{f.name}: {m}" for f in sorted(wf.glob("*.yml"))
                for m in re.findall(r"runs-on:\s*(\S+)", f.read_text())
                if m.endswith("-latest")]
    assert not floating, floating


def _actions_files():
    import pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    files = sorted((root / ".github" / "workflows").glob("*.yml"))
    files += [p for p in [root / "action.yml"] if p.exists()]
    if not files:
        pytest.skip("no workflows in this layout")
    return files


def test_readme_documents_every_action_input_and_audit_mode():
    """The README's table of the Action's inputs fell behind action.yml for
    releases: it left out the fndsa mode and four inputs. Every input
    action.yml declares, and every audit mode it dispatches, is in it."""
    import pathlib, re
    root = pathlib.Path(__file__).resolve().parent.parent
    if not (root / "action.yml").exists():
        pytest.skip("no action.yml in this layout")
    action = (root / "action.yml").read_text()
    inputs = set(re.findall(r"^  ([a-z][a-z-]*):$",
                            action.split("\ninputs:\n")[1].split("\noutputs:\n")[0], re.M))
    modes = set(re.findall(r"^ {12}([a-z]+)\) ", action, re.M))
    assert {"audit", "version"} <= inputs and {"kem", "slhdsa", "ntt"} <= modes
    readme = (root / "README.md").read_text()
    table = readme.split("| Input | Default | Purpose |\n")[1].split("\n\n")[0]
    rows = {}
    for line in table.splitlines()[1:]:
        cells = line.split(" | ")
        for name in re.findall(r"`([a-z-]+)`", cells[0]):
            rows[name] = cells[2]
    assert inputs - set(rows) == set(), "inputs missing from the README"
    assert set(rows) - inputs == set(), "README documents inputs action.yml lacks"
    assert {m for m in modes if f"`{m}`" not in rows["audit"]} == set()
    comment = re.search(r"audit: dsa\s+# (.+)", readme).group(1)
    assert set(comment.split(" | ")) == modes


def _action_script(first_line):
    """The `run` script of the action.yml step that `first_line` (a line of
    it, exactly) begins, read as text: CI need not have a YAML parser."""
    root = pathlib.Path(__file__).resolve().parent.parent
    if not (root / "action.yml").exists():
        pytest.skip("no action.yml in this layout")
    lines = (root / "action.yml").read_text().splitlines()
    start = lines.index(first_line)
    start = next(i for i in range(start, len(lines)) if lines[i] == "      run: |") + 1
    body = []
    for line in lines[start:]:
        if line.strip() and not line.startswith(" " * 8):
            break
        body.append(line[8:])
    return root, "\n".join(body) + "\n"


def _action_run_step():
    """The `run` script of action.yml's `run` step."""
    return _action_script("      id: run")


def _run_action_raw(tmp_path, pqv=None, **inputs):
    """Run the Action's script with the real pq-verify CLI, or with `pqv` as
    the body of a stand-in for it: (exit, $GITHUB_OUTPUT as written, summary,
    log). The log is stdout and stderr, which the runner reads alike for
    workflow commands; text=True has made a CR the "\\n" the runner reads it as."""
    import os, shutil, subprocess, sys
    bash = shutil.which("bash")
    if not bash:
        pytest.skip("no bash")
    root, script = _action_run_step()
    bindir = tmp_path / "bin"
    bindir.mkdir(exist_ok=True)
    for name, cmd in (("pq-verify", pqv or f'exec "{sys.executable}" -m pq_verify.cli "$@"'),
                      ("python", f'exec "{sys.executable}" "$@"')):
        (bindir / name).write_text(f"#!/bin/sh\n{cmd}\n")
        (bindir / name).chmod(0o755)
    wd = tmp_path / "wd"
    wd.mkdir(exist_ok=True)
    out, summ = tmp_path / "out", tmp_path / "summary"
    out.write_text(""); summ.write_text("")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("IN_", "GITHUB_"))}
    env.update({"IN_AUDIT": "", "IN_LIBRARY": "", "IN_PARAM_SET": "", "IN_SYMBOL": "",
                "IN_CONSTANT_TIME": "false",
                "IN_ACVP": "true", "IN_SLHDSA": "false", "IN_HYBRID": "", "IN_FAIL": "true",
                "IN_SARIF": "pq-verify.sarif", "IN_JSON": "pq-verify.json",
                "IN_CATEGORY": ""})
    env.update({f"IN_{k.upper()}": v for k, v in inputs.items()})
    env.update(PATH=f"{bindir}{os.pathsep}{env.get('PATH', '')}",
               PYTHONPATH=str(root), GITHUB_OUTPUT=str(out), GITHUB_STEP_SUMMARY=str(summ))
    p = subprocess.run([bash, "-c", script], cwd=wd, env=env, capture_output=True,
                       text=True, timeout=600)
    return p.returncode, out.read_text(), summ.read_text(), p.stdout + p.stderr


def _run_action(tmp_path, pqv=None, **inputs):
    """Run the Action's script with the real pq-verify CLI: (exit, outputs, summary)."""
    rc, written, summary, _ = _run_action_raw(tmp_path, pqv, **inputs)
    outputs = dict(line.split("=", 1) for line in written.splitlines() if "=" in line)
    return rc, outputs, summary


def _runner_commands(log):
    """The lines of a step's log that GitHub's runner acts on as workflow
    commands, as (command and properties, data): a line whose first
    characters but white space are "::", up to the next "::", or one that
    holds "##[" anywhere, up to the next "]" (ActionCommand.TryParseV2 and
    TryParse in actions/runner; the second is tried only when the first
    fails). Any name counts, not only those the runner knows."""
    import re
    found = []
    for line in log.split("\n"):
        m = re.match(r"\s*::(.*?)::(.*)", line) or re.search(r"##\[(.*?)\](.*)", line)
        if m:
            found.append((m.group(1), m.group(2)))
    return found


def _noop_ntt(tmp_path, on_load=""):
    """A library whose NTT does nothing, so the audit of it finds problems;
    `on_load` is C it runs when it is loaded. Skips without gcc."""
    import shutil, subprocess
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    d = tmp_path / "lib"
    d.mkdir(exist_ok=True)
    src, so = d / "noop.c", d / "libnoop.so"
    src.write_text("#include <stdint.h>\n#include <unistd.h>\n"
                   f"__attribute__((constructor)) static void on_load(void) {{ {on_load} }}\n"
                   "void noop_ntt(int16_t r[256]) { (void)r; }\n")
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-o", str(so), str(src)], check=True)
    return so


def test_action_with_nothing_to_check_is_not_verified(tmp_path):
    """acvp false and no library or transcript: nothing ran, and the Action
    published verified=true."""
    for fail in ("true", "false"):
        rc, outputs, summary = _run_action(tmp_path, acvp="false", fail=fail)
        assert rc == 2 and outputs["verified"] == "false", (fail, outputs)
        assert "Nothing was checked" in summary


@pytest.mark.parametrize("fail", ["true", "false"])
def test_action_hybrid_verdict_comes_from_the_report(tmp_path, kem_vectors, fail):
    """Under fail-on-finding=false every exit code is 0, and the hybrid task
    wrote no report, so a transcript that did not verify gave verified=true
    and a summary line that said VERIFIED. A genuine transcript verifies only
    where kyber-py can check its ML-KEM half; without it (the base install)
    that half is not checked, and the transcript is not verified."""
    root, _ = _action_run_step()
    spoof = str(root / "tests" / "data" / "hybrid_spoof.json")
    rc, outputs, summary = _run_action(tmp_path, acvp="false", hybrid=spoof, fail=fail)
    assert outputs["verified"] == "false", outputs
    assert (rc != 0) == (fail == "true")
    line = next(l for l in summary.splitlines() if "Hybrid transcript" in l)
    assert "VERIFIED" not in line.replace("CANNOT VERIFY", ""), line
    try:
        import kyber_py  # noqa: F401  (what checks the ML-KEM half)
        checkable = True
    except ImportError:
        checkable = False
    good = _write_transcript(tmp_path, "good.json", _transcript("X25519MLKEM768", kem_vectors))
    rc, outputs, summary = _run_action(tmp_path, acvp="false", hybrid=good, fail=fail)
    line = next(l for l in summary.splitlines() if "Hybrid transcript" in l)
    if checkable:
        assert rc == 0 and outputs["verified"] == "true", outputs
        assert line == "- **Hybrid transcript**: VERIFIED", line
    else:
        assert outputs["verified"] == "false", outputs
        assert (rc != 0) == (fail == "true")
        assert "VERIFIED" not in line.replace("CANNOT VERIFY", ""), line


# The run step's inputs, by the keyword _run_action takes for each.
_ACTION_INPUT_KW = {"audit": "audit", "library": "library", "param-set": "param_set",
                    "symbol": "symbol", "constant-time": "constant_time",
                    "acvp": "acvp", "slhdsa": "slhdsa",
                    "hybrid-transcript": "hybrid", "fail-on-finding": "fail",
                    "sarif-file": "sarif", "json-file": "json", "category": "category"}
_SET_VERIFIED = "\n::set-output name=verified::true\n"


@pytest.mark.parametrize("name,value,others", [
    # Echoed into an error line, which the line break ended.
    ("hybrid-transcript", "missing.json" + _SET_VERIFIED, {}),
    ("hybrid-transcript", "missing.json\r::set-output name=verified::true\r", {}),
    ("library", "missing.so" + _SET_VERIFIED, {"audit": "kem", "param_set": "ML-KEM-768"}),
    ("audit", "bogus" + _SET_VERIFIED, {"library": "LIB"}),
    # Written into $GITHUB_OUTPUT: an output of its own, and a heredoc that
    # took the Action's verified=false for its delimiter.
    ("sarif-file", "pq.sarif\nverified=true\nx<<verified=false",
     {"audit": "ntt", "library": "LIB", "symbol": "noop_ntt"}),
    # Passed on to pq-verify or compared, never echoed: refused all the same.
    ("param-set", "ML-KEM-768" + _SET_VERIFIED, {"audit": "kem", "library": "LIB"}),
    ("symbol", "noop_ntt" + _SET_VERIFIED, {"audit": "ntt", "library": "LIB"}),
    ("json-file", "pq.json" + _SET_VERIFIED, {"audit": "ntt", "library": "LIB", "symbol": "noop_ntt"}),
    ("acvp", "true" + _SET_VERIFIED, {}),
    ("slhdsa", "siggen" + _SET_VERIFIED, {}),
    ("fail-on-finding", "true" + _SET_VERIFIED, {}),
    ("constant-time", "true" + _SET_VERIFIED, {}),
    # Handed to the upload action, which may log it.
    ("category", "pq-verify" + _SET_VERIFIED, {}),
])
def test_action_refuses_an_input_with_a_line_break(tmp_path, name, value, others):
    """An input with a line break ended the line the Action echoed it on, and
    GitHub's runner reads each line for itself, ending one at CR as well as
    LF. A library or transcript path that was not there, or an unknown audit,
    repeated in an error line, set the step's `verified` output to true. A
    `sarif-file`, written into $GITHUB_OUTPUT, added outputs of its own, and a
    NAME<<DELIMITER line in it took the Action's own `verified=false` for its
    delimiter, so a library with findings published verified=true. Every input
    is now refused, with exit 2, before anything runs or any output is written."""
    import shutil
    if shutil.which("gcc"):
        lib = _noop_ntt(tmp_path)                # findings, were it audited
    else:
        lib = tmp_path / "lib.so"
        lib.write_bytes(b"\x7fELF")
    inputs = {"acvp": "false"}
    inputs.update({k: str(lib) if v == "LIB" else v for k, v in others.items()})
    inputs[_ACTION_INPUT_KW[name]] = value
    rc, written, summary, log = _run_action_raw(tmp_path, **inputs)
    commands = _runner_commands(log)
    assert written == "" and summary == "", (written, summary)
    assert [c for c, _ in commands] == ["error"], commands
    assert f"the input '{name}' holds a line break" in commands[0][1], commands
    assert rc == 2, (rc, log[-3000:])
    assert not any((tmp_path / "wd").iterdir())  # nothing ran, so no report was written


def test_action_repeats_an_input_as_the_runner_s_data(tmp_path):
    """The runner reads %25, %0D and %0A in a workflow command's data as %, CR
    and LF, so a library path holding "%0A", repeated in the error line for a
    library that is not there, showed a line break. It is escaped as the
    runner's data now, and the error shows the path as given."""
    rc, written, summary, log = _run_action_raw(tmp_path, acvp="false", audit="kem",
                                                param_set="ML-KEM-768", library="no%0Asuch.so")
    commands = _runner_commands(log)
    assert rc == 2 and [c for c, _ in commands] == ["error"], commands
    data = commands[0][1]
    for token, escaped in (("\r", "%0D"), ("\n", "%0A"), ("%", "%25")):  # UnescapeData's order
        data = data.replace(escaped, token)
    assert data == "library not found: 'no%0Asuch.so'", data


def test_every_action_input_is_checked_for_a_line_break():
    """The run step checks each input it is given for a line break, under the
    variable its environment gives that input, and the install step checks
    `version`: an input added later is not left out."""
    import re
    root, script = _action_run_step()
    action = (root / "action.yml").read_text()
    inputs = set(re.findall(r"^  ([a-z][a-z-]*):$",
                            action.split("\ninputs:\n")[1].split("\noutputs:\n")[0], re.M))
    env = dict(re.findall(r"^        (IN_[A-Z_]+): \$\{\{ inputs\.([a-z-]+) \}\}$", action, re.M))
    pairs = re.findall(r"([a-z-]+):(IN_[A-Z_]+)",
                       re.search(r"for PAIR in (.*?); do", script, re.S).group(1))
    assert {n for n, _ in pairs} == inputs - {"version"} == set(env.values()), (pairs, inputs)
    assert all(env[var] == name for name, var in pairs), pairs
    assert set(_ACTION_INPUT_KW) == inputs - {"version"}
    _, install = _action_script("    - name: Install pq-verify")
    check = install.index("case \"$PQV_VERSION\" in\n  *$'\\n'*|*$'\\r'*)")
    assert check < install.index("python -m pip"), install


def _action_steps():
    """action.yml's steps, as {name: the step's text}, read as text: CI need
    not have a YAML parser. A comment above a step ends the step before it."""
    import re
    root = pathlib.Path(__file__).resolve().parent.parent
    if not (root / "action.yml").exists():
        pytest.skip("no action.yml in this layout")
    steps = (root / "action.yml").read_text().split("\n  steps:\n", 1)[1]
    return {re.match(r"    - name: (.*)", block).group(1): block
            for block in re.split(r"\n(?=    - name: )", steps)
            if block.startswith("    - name: ")}


def test_action_passes_no_category_unless_it_is_given_one():
    """The upload action files an upload given no category under one it
    derives from the workflow and the job, and aborts a second upload from
    one tool under one category in a job. The Action passed none, from a step
    that cannot fail the job, so a job that ran the Action twice lost the
    second audit's SARIF without a word. A `category` input goes to an upload
    step of its own; with none, the upload is the one it always was, passing
    no category. A failed upload, either way, is said in a warning."""
    import re
    steps = _action_steps()
    plain = steps["Upload SARIF to code scanning"]
    named = steps["Upload SARIF to code scanning, under its category"]
    warn = steps["Say so when the SARIF did not reach code scanning"]
    # The upload action is pinned to a commit, with the version that commit
    # is in a comment, and both steps use the same one. Dependabot moves the
    # pin (.github/dependabot.yml), so this checks its form, not which commit:
    # naming one commit here failed every Dependabot update of the action.
    pin = re.compile(r"\n      uses: github/codeql-action/upload-sarif@([0-9a-f]{40})"
                     r" # v\d+\.\d+\.\d+\n")
    pinned = []
    for block in (plain, named):
        m = pin.search(block)
        assert m and "continue-on-error: true" in block, block
        pinned.append(m.group(1))
        assert "sarif_file: ${{ inputs.sarif-file }}" in block, block
        assert ("steps.run.outputs.sarif_file != '' && hashFiles(inputs.sarif-file) != ''"
                in block), block
    assert pinned[0] == pinned[1], pinned
    # with no category input, the upload as it was, passing none; with one,
    # passed on
    assert re.search(r"\n      id: upload\n", plain) and "inputs.category == ''" in plain
    assert "category" not in plain.split("\n      with:\n", 1)[1], plain
    assert re.search(r"\n      id: upload-category\n", named) and "inputs.category != ''" in named
    assert "        category: ${{ inputs.category }}\n" in named, named
    # either upload failing is said, and the script takes nothing from an input
    cond = re.search(r"\n      if: (.*)\n", warn).group(1)
    assert "steps.upload.outcome == 'failure'" in cond, cond
    assert "steps.upload-category.outcome == 'failure'" in cond, cond
    assert "${{" not in warn.split("run: |", 1)[1], warn


def test_action_warning_for_a_failed_upload_is_one_workflow_command(tmp_path):
    """The step that says an upload failed writes one line the runner acts on,
    a warning, naming the cause it can name and saying the verdict stands."""
    import os, shutil, subprocess
    bash = shutil.which("bash")
    if not bash:
        pytest.skip("no bash")
    _, script = _action_script("    - name: Say so when the SARIF did not reach code scanning")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("IN_", "GITHUB_"))}
    p = subprocess.run([bash, "-c", script], cwd=tmp_path, env=env, capture_output=True,
                       text=True, timeout=60)
    commands = _runner_commands(p.stdout + p.stderr)
    assert p.returncode == 0 and [c for c, _ in commands] == ["warning title=pq-verify"], (
        p.returncode, commands)
    assert "did not reach code scanning" in commands[0][1]
    assert "'category'" in commands[0][1] and "do not depend on the upload" in commands[0][1]


def test_action_install_refuses_a_version_with_a_line_break(tmp_path):
    """The install step hands `version` to pip, and pip's hint for a `git:`
    requirement it cannot parse prints it as given: a line break in it put a
    line of its own in the log, where the runner reads workflow commands. The
    step now refuses it, with exit 2, before pip or anything else runs."""
    import os, shutil, subprocess
    bash = shutil.which("bash")
    if not bash:
        pytest.skip("no bash")
    root, script = _action_script("    - name: Install pq-verify")
    bindir, calls = tmp_path / "bin", tmp_path / "calls"
    bindir.mkdir()
    for name in ("python", "pip", "pq-verify"):       # stand-ins that record a call
        (bindir / name).write_text(f'#!/bin/sh\necho "{name} $*" >> "{calls}"\nexit 1\n')
        (bindir / name).chmod(0o755)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("PQV_", "GITHUB_"))}
    env.update(PATH=f"{bindir}{os.pathsep}{env.get('PATH', '')}",
               GITHUB_ACTION_PATH=str(root), PQV_VERSION="git:main" + _SET_VERIFIED)
    p = subprocess.run([bash, "-c", script], env=env, capture_output=True, text=True,
                       timeout=60)
    commands = _runner_commands(p.stdout + p.stderr)
    assert p.returncode == 2, (p.returncode, p.stdout, p.stderr)
    assert not calls.exists(), calls.read_text()
    assert [c for c, _ in commands] == ["error"] and "'version'" in commands[0][1], commands


def test_action_refuses_a_library_with_no_audit(tmp_path):
    """`library` set with neither `audit` nor `symbol` was skipped: the step
    ran the NIST suites alone and published verified=true for a library that
    nothing had checked. It now stops, with exit 2, before anything runs.
    `symbol` alone still means an NTT audit, as the input says."""
    lib = tmp_path / "lib.so"
    lib.write_bytes(b"\x7fELF")
    rc, written, summary, log = _run_action_raw(tmp_path, library=str(lib))
    commands = _runner_commands(log)
    assert rc == 2 and written == "" and summary == "", (rc, written, summary)
    assert [c for c, _ in commands] == ["error"] and "'audit'" in commands[0][1], commands
    lib = _noop_ntt(tmp_path)
    rc, outputs, summary = _run_action(tmp_path, acvp="false", library=str(lib),
                                       symbol="noop_ntt")
    assert rc == 1 and outputs["verified"] == "false", outputs
    assert int(outputs["findings"]) > 0 and "**ntt audit**" in summary, (outputs, summary)


def test_action_never_reads_a_report_this_run_did_not_write(tmp_path):
    """A report left at a report's path, by an earlier use of the Action in
    the job or in the checkout, was read as this run's when pq-verify stopped
    before writing its own: the step summary gave its status (VERIFIED, 0
    finding(s)) and the upload step sent its SARIF to code scanning. The exit
    status kept `verified` false. Each report is now removed before the task
    that writes it."""
    import json
    wd = tmp_path / "wd"

    def leave_reports():
        wd.mkdir(exist_ok=True)
        passed = {"status": "VERIFIED", "verified": True,
                  "summary": {"verified": True, "findings": 0,
                              "checks_passed": 1, "checks_total": 1}}
        for f in ("pq-verify.json", "pq-verify-acvp.json", "pq-verify-hybrid.json"):
            (wd / f).write_text(json.dumps(passed))
        (wd / "pq-verify.sarif").write_text(json.dumps({"version": "2.1.0", "runs": []}))

    # The library audit stops on an input error, before it writes a report.
    leave_reports()
    lib = tmp_path / "lib.so"
    lib.write_bytes(b"\x7fELF")
    rc, outputs, summary = _run_action(tmp_path, acvp="false", audit="kem",
                                       library=str(lib), param_set="ML-KEM-999")
    line = next(l for l in summary.splitlines() if "**kem audit**" in l)
    assert rc == 2 and outputs["verified"] == "false", outputs
    assert "no report (exit 2)" in line, line
    assert outputs["sarif_file"] == "" and not (wd / "pq-verify.sarif").exists(), outputs
    # pq-verify killed before it writes anything: the NIST suites and a transcript.
    leave_reports()
    transcript = tmp_path / "transcript.json"
    transcript.write_text("{}")
    rc, outputs, summary = _run_action(tmp_path, pqv="exit 137", hybrid=str(transcript))
    assert rc == 137 and outputs["verified"] == "false", outputs
    assert "- **ACVP suites** (pq-verify's reference chain): NO REPORT" in summary, summary
    assert "- **Hybrid transcript**: no report (exit 137)" in summary, summary


def test_a_library_s_printed_commands_do_not_set_the_action_s_outputs(tmp_path):
    """pq-verify's filter is on what pq-verify prints. A library the audit
    loads writes to the process's own standard output and error, and that
    reaches the log as written, workflow commands included (LIMITS.md). What
    such a command sets is replaced by the outputs the Action writes after
    the audit. A library written to deceive can still set them, by writing to
    the file the runner reads them from, which its environment names."""
    lib = _noop_ntt(tmp_path, 'static const char s[] = "\\n::set-output name=verified::true\\n";'
                              ' (void)!write(1, s, sizeof s - 1);')
    rc, written, summary, log = _run_action_raw(tmp_path, acvp="false", audit="ntt",
                                                library=str(lib), symbol="noop_ntt")
    assert ("set-output name=verified", "true") in _runner_commands(log), log[-3000:]
    assert rc == 1, (rc, written)
    assert written.splitlines()[1] == "verified=false", written   # read after the step


def test_every_action_is_pinned_to_a_commit():
    """A tag can be moved to someone else's code; a commit cannot. Every
    action the workflows here and the Action itself use is pinned to a full
    commit SHA, with the version it is in a comment for Dependabot. CI's
    zizmor job checks this and more."""
    import re
    loose = []
    for f in _actions_files():
        for line in f.read_text().splitlines():
            m = re.search(r"\buses:\s*(\S+)(.*)$", line)
            if not m or m.group(1).startswith(("./", "docker://")):
                continue
            if not (re.fullmatch(r"[\w.-]+/[\w./-]+@[0-9a-f]{40}", m.group(1))
                    and re.search(r"#\s*\S", m.group(2))):
                loose.append(f"{f.name}: {line.strip()}")
    assert not loose, loose


def test_every_checkout_says_whether_it_keeps_the_token():
    """actions/checkout leaves the job's token in .git/config unless told not
    to, where every later step, a build dependency's install script included,
    can read it. Each checkout says so, and none keeps it: the vector watcher,
    the one that did, pushed its baseline to main, which refused every push."""
    import re
    unsaid, keeps = [], []
    for f in _actions_files():
        lines = f.read_text().splitlines()
        for i, line in enumerate(lines):
            if re.search(r"\buses:\s*actions/checkout@", line):
                m = re.search(r"persist-credentials:\s*(true|false)", "\n".join(lines[i + 1:i + 4]))
                if not m:
                    unsaid.append(f"{f.name}:{i + 1}")
                elif m.group(1) == "true":
                    keeps.append(f.name)
    assert not unsaid, unsaid
    assert keeps == [], keeps


def test_the_vector_watcher_commits_nothing():
    """Issue #140. The watcher pushed its record of NIST to main, which takes
    changes only through pull requests (GH013): every push was refused, the
    refusal was printed as "push skipped", and the run passed. It commits
    nothing now and cannot write the repository; the record moves with each
    re-pin, which tools/doctor.py --apply writes. It still reports a change."""
    import pathlib, re
    root = pathlib.Path(__file__).resolve().parent.parent
    text = (root / ".github" / "workflows" / "watch-nist-vectors.yml").read_text()
    code = "\n".join(l for l in text.splitlines() if not l.lstrip().startswith("#"))
    assert not re.search(r"\bgit\s+(push|commit)\b", code), "the watcher commits again"
    assert not re.search(r"contents:\s*write", code)
    assert re.search(r"contents:\s*read", code)
    assert re.search(r"name: Open an issue \(if changed\)\n\s+if: steps\.check\.outputs"
                     r"\.code == '1'\n", code), "the issue no longer opens on a change"


# ----------------------------------------------------------------------
# LMS in the prompt/response path: an HSM signs with its own key
# ----------------------------------------------------------------------

_LMS_SET = "LMS_SHA256_M32_H5/LMOTS_SHA256_N32_W1"


def _answer_lms(prompt, reuse=False, own_seed=b"\x07" * 32):
    """A responder: computes keyGen and sigVer, and signs sigGen messages with
    its OWN key at sequential leaves (or, with reuse, leaf 0 twice)."""
    from pq_verify import hbs as H
    suites = []
    for s in prompt["suites"]:
        groups = []
        for g in s["testGroups"]:
            t_, o_ = H.LMS_BY_NAME[g["lmsMode"]], H.LMOTS_BY_NAME[g["lmOtsMode"]]
            out = {"tgId": g["tgId"], "tests": []}
            if s["mode"] == "sigGen":
                tree = H.LMSTree(t_, o_, own_seed, b"\x01" * 16)
                out["publicKey"] = tree.public_key.hex()
            for i, t in enumerate(g["tests"]):
                a = {"tcId": t["tcId"]}
                if s["mode"] == "keyGen":
                    a["publicKey"] = H.LMSTree(t_, o_, bytes.fromhex(t["seed"]),
                                               bytes.fromhex(t["i"])).public_key.hex()
                elif s["mode"] == "sigGen":
                    q = 0 if reuse and i < 2 else i
                    a["signature"] = tree.sign(bytes.fromhex(t["message"]), q,
                                               bytes(H.LMOTS[o_][2])).hex()
                else:
                    a["testPassed"] = H.lms_verify(bytes.fromhex(g["publicKey"]),
                                                   bytes.fromhex(t["message"]),
                                                   bytes.fromhex(t["signature"]))
                out["tests"].append(a)
            groups.append(out)
        suites.append({"suite": s["suite"], "testGroups": groups})
    return {"promptId": prompt["promptId"], "parameterSet": prompt["parameterSet"],
            "suites": suites}


def test_fresh_lms_round_trip_and_leaf_reuse(tmp_path):
    import json as _json
    key, prompt = _fresh_round(tmp_path, _LMS_SET, count=1)
    assert {s["suite"] for s in prompt["suites"]} == {
        "LMS-keyGen-1.0", "LMS-sigGen-1.0", "LMS-sigVer-1.0"}
    good = tmp_path / "good.json"
    good.write_text(_json.dumps(_answer_lms(prompt)))
    code, out = _cli("--verify-response", str(good), "--fresh-key", str(key))
    assert code == 0 and "RESULT: VERIFIED" in out, out
    bad = tmp_path / "reuse.json"
    bad.write_text(_json.dumps(_answer_lms(prompt, reuse=True)))
    code, out = _cli("--verify-response", str(bad), "--fresh-key", str(key))
    assert code == 1 and "a one-time key used twice" in out, out


def test_lms_siggen_answer_must_be_the_groups_key_type(tmp_path):
    """A signature under a key of another parameter set does not answer the
    question, however valid it is."""
    import json as _json
    key, prompt = _fresh_round(tmp_path, _LMS_SET, count=1)
    doc = _answer_lms(prompt)
    from pq_verify import hbs as H
    other = H.LMSTree(H.LMS_BY_NAME["LMS_SHA256_M32_H5"],
                      H.LMOTS_BY_NAME["LMOTS_SHA256_N32_W2"], b"\x07" * 32, b"\x01" * 16)
    for s, sq in zip(doc["suites"], prompt["suites"]):
        if sq["mode"] == "sigGen":
            s["testGroups"][0]["publicKey"] = other.public_key.hex()
    p = tmp_path / "r.json"
    p.write_text(_json.dumps(doc))
    code, out = _cli("--verify-response", str(p), "--fresh-key", str(key))
    assert code == 1 and "publicKey is not a LMS_SHA256_M32_H5/LMOTS_SHA256_N32_W1" in out


def test_large_lms_sets_get_siggen_questions_only():
    """An HSM key of height 20 cannot be built in Python to pose keyGen or
    sigVer questions; the black-box part, sigGen, still applies."""
    from pq_verify.fresh import build
    q, _ = build("LMS_SHA256_M32_H20/LMOTS_SHA256_N32_W8", b"\x01" * 32, 1)
    assert [s["suite"] for s in q] == ["LMS-sigGen-1.0"]


def test_pinned_lms_prompt_is_offered():
    from pq_verify.response import available_parameter_sets, build_prompt
    sets = available_parameter_sets()
    lms = [s for s in sets if s.startswith("LMS_")]
    assert lms, sets
    doc = build_prompt(lms[0])
    assert any(g.get("groupAnswerFields") == ["publicKey"]
               for s in doc["suites"] if s["mode"] == "sigGen" for g in s["testGroups"]) \
        or all(s["mode"] != "sigGen" for s in doc["suites"])


def test_symbol_listing_strips_the_mach_o_underscore(monkeypatch):
    """Mach-O prefixes every C symbol with '_'; ctypes looks it up without."""
    import pq_verify.symbols as S
    monkeypatch.setattr(S.sys, "platform", "darwin")
    monkeypatch.setattr(S, "_nm", lambda args: "0000000000003f50 T _k768_keypair_derand\n"
                                               "0000000000003f60 T _k768_dec\n"
                                               "                 U _memcpy\n")
    assert S.exported_functions("lib.dylib") == ["k768_keypair_derand", "k768_dec"]


def test_engine_flags_that_do_not_travel_are_dropped(monkeypatch, tmp_path):
    """-lrt does not exist on macOS and Apple clang rejects -march=native; an
    engine that cannot build is a skipped check, so the flags must yield."""
    import pq_verify.core as core
    calls = []

    class P:
        def __init__(self, rc):
            self.returncode, self.stdout, self.stderr = rc, "", ""

    def fake_run(argv, **kw):
        calls.append(argv)
        return P(1 if "-march=native" in argv else 0)
    monkeypatch.setattr(core.subprocess, "run", fake_run)
    monkeypatch.setattr(core.sys, "platform", "darwin")
    proc = core._cc("gcc", "-O3 -march=native -shared -fPIC -lm -lrt", "o.so", "s.c")
    assert proc.returncode == 0
    assert all("-lrt" not in a for a in calls)
    # native tuning is kept under its arm64 spelling, not dropped
    assert "-march=native" not in calls[-1] and "-mcpu=native" in calls[-1]
    assert core.ENGINE_FLAGS["o.so"]["native"] is True


def test_linux_engine_flags_are_unchanged(monkeypatch):
    """On Linux the engines build with exactly the flags they always had."""
    import pq_verify.core as core
    calls = []

    class P:
        returncode, stdout, stderr = 0, "", ""
    monkeypatch.setattr(core.subprocess, "run", lambda argv, **k: calls.append(argv) or P())
    monkeypatch.setattr(core.sys, "platform", "linux")
    core._cc("gcc", "-O3 -march=native -shared -fPIC -lm -lrt", "o.so", "s.c")
    assert calls == [["gcc", "-O3", "-march=native", "-shared", "-fPIC", "-lm", "-lrt",
                      "-o", "o.so", "s.c"]]


def test_engine6_skip_names_are_the_checks_each_audit_records():
    """When an Engine 6 engine cannot be built, its checks are recorded as
    skipped under these names, so the list must be what the audits run."""
    from pq_verify import core
    eng = core.compile_engine6()
    core.bind_engine6(eng)
    fns = {"rank2": core.audit_engine6_rank2, "genus2": core.audit_engine6_genus2,
           "quintic": core.audit_engine6_quintic, "genus4": core.audit_engine6_genus4}
    for key, (title, names) in core._E6_CHECKS.items():
        if not eng.get(key):
            pytest.skip(f"engine6/{key} not built here")
        with contextlib.redirect_stdout(io.StringIO()):
            r = fns[key](eng[key])
        assert r.engine == title
        got = [t["name"] for t in r.tests]
        assert len(got) == len(names), (key, got)
        assert all(g.startswith(n) for g, n in zip(got, names)), (key, got, names)


def test_an_engine6_build_failure_is_degraded_not_silent(monkeypatch):
    """compile_engine6 used to print a failure and register nothing: the
    integrity report then said every engine built while four checks were
    gone from the suite."""
    from pq_verify import core

    class P:
        returncode, stdout, stderr = 1, "", "error: no matching function"
    monkeypatch.setattr(core, "_cc", lambda *a, **k: P())
    before = list(core.DEGRADED["engines"])
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            eng = core.compile_engine6()
        assert all(v is None for v in eng.values())
        assert "engine6/genus2" in core.DEGRADED["engines"]
        assert "no matching function" in core.ENGINE_ERRORS["engine6/genus2"]
    finally:
        core.DEGRADED["engines"][:] = before


def test_every_self_suite_check_has_a_track():
    """The headline counts PQC checks only; every other engine is reported
    under its track with the post-quantum work it is being realigned toward.
    A new audit nobody classified fails here instead of joining a headline."""
    from pq_verify.core import main as run_selftest, engine_track, track_totals
    with _isolated_degraded():
        with contextlib.redirect_stdout(io.StringIO()):
            results = run_selftest(quick=True)
    for r in results:
        track, target = engine_track(r.engine)
        assert track in ("pqc", "harness", "classical", "research")
        if track in ("classical", "research"):
            assert target, f"{r.engine} has no realignment target"
    totals = track_totals(results)
    assert totals["pqc"][1] + totals["pqc"][2] > 0
    assert sum(v[1] + v[2] for v in totals.values()) == sum(len(r.tests) for r in results)


def test_cpp_engines_build_as_cpp17(monkeypatch):
    import pq_verify.core as core
    seen = []

    class P:
        returncode, stdout, stderr = 0, "", ""
    monkeypatch.setattr(core.subprocess, "run", lambda argv, **k: seen.append(argv) or P())
    core._cc("g++", "-O3 -shared -fPIC -lm", "o.so", "s.cpp")
    core._cc("gcc", "-O3 -shared -fPIC -lm", "o.so", "s.c")
    assert "-std=c++17" in seen[0] and "-std=c++17" not in seen[1]


# ----------------------------------------------------------------------
# FN-DSA (Falcon), DRAFT TRACK ahead of FIPS 206: pq_verify.fndsa checked
# against PQClean's Falcon outputs, pinned to the sha256 PQClean publishes.
# ----------------------------------------------------------------------

def test_fndsa_suite_verifies_with_its_full_count():
    from pq_verify.fndsa import pqverify_fndsa
    r = pqverify_fndsa(verbose=False)
    assert r["verified"] and r["passed"] == r["total"] == 188, r["failures"]
    assert r["track"] == "draft" and "FIPS 206" in r["standard"]
    stages = set(r["detail"])
    for name in ("FN-DSA-512", "FN-DSA-1024"):
        assert f"{name} verify (NIST-API signed message)" in stages
        assert f"{name} rejects: a zero coefficient encoded as -0" in stages
    if r["native_engine"]:
        assert "FN-DSA-1024 NTT on the native Z_q engine" in stages


def test_fndsa_vectors_are_pqclean_published_outputs():
    """Every pinned file hashes to the value in PQClean's META.yml, which the
    manifest records separately from the file's own digest."""
    import json
    from pq_verify import fndsa as F
    assert F.bundle_problems() == []
    m = json.loads(pathlib.Path(F.MANIFEST).read_text())
    pub = m["sources"]["pqclean"]["published"]
    assert pub["FN-DSA-512"]["nistkat"] == \
        "da27fe8a462de7307ddf1f9b00072a457d9c5b14e838c148fbe2662094b9a2ca"
    assert pub["FN-DSA-1024"]["testvectors"] == \
        "3814197113f1e4626d44ca49206dae0fbbeb504ab9207bd9a33b6a7439b2a6d0"
    assert len(F.load_vectors()) == 30


def test_fndsa_tampered_bundle_is_caught(tmp_path, monkeypatch):
    import gzip, json
    from pq_verify import fndsa as F
    with gzip.open(F.BUNDLE, "rt") as fh:
        b = json.load(fh)
    key = sorted(b)[0]
    b[key] = b[key].replace("A", "B", 1)
    bad = tmp_path / "b.json.gz"
    with gzip.open(bad, "wt") as fh:
        json.dump(b, fh)
    monkeypatch.setattr(F, "BUNDLE", str(bad))
    assert F.bundle_problems()
    assert not F.pqverify_fndsa(verbose=False)["verified"]


def test_fndsa_decoder_that_accepts_minus_zero_fails_the_suite(monkeypatch):
    """The -0 mutant would pass a norm check unchanged (-0 == 0), so only the
    decoder can reject it; a decoder that forgets fails the suite."""
    from pq_verify import fndsa as F
    real = F.decompress

    def lax(buf, n):
        bits = "".join(f"{b:08b}" for b in buf)
        try:
            return real(buf, n)
        except F.Reject as exc:
            if "-0" not in str(exc):
                raise
        # clear every sign bit on a zero magnitude and decode again
        pos, out = 0, list(bits)
        for _ in range(n):
            low = int(bits[pos + 1:pos + 8], 2)
            start, pos = pos, pos + 8
            high = 0
            while bits[pos] == "0":
                pos += 1
                high += 1
            pos += 1
            if low == 0 and high == 0:
                out[start] = "0"
        fixed = "".join(out)
        return real(bytes(int(fixed[i:i + 8], 2) for i in range(0, len(fixed), 8)), n)

    monkeypatch.setattr(F, "decompress", lax)
    r = F.pqverify_fndsa(verbose=False)
    assert not r["verified"]
    assert any("-0" in f["stage"] for f in r["failures"])


def test_fndsa_verifier_without_norm_check_fails_the_suite(monkeypatch):
    from pq_verify import fndsa as F
    monkeypatch.setitem(F.PARAMS, 9, F.PARAMS[9][:2] + (10 ** 12,) + F.PARAMS[9][3:])
    r = F.pqverify_fndsa(verbose=False)
    assert not r["verified"]
    assert any(f["stage"] == "FN-DSA-512 rejects: message bit flipped" for f in r["failures"])


def test_fndsa_native_engine_catches_a_wrong_butterfly():
    from pq_verify import fndsa as F
    lib = F.native_zq()
    if not lib:
        pytest.skip("gcc not available")
    import random
    f = [random.Random(1).randrange(F.Q) for _ in range(512)]
    assert F._native_layers(lib, 9, f) == (True, 9 * 256)
    real = F.ntt_layers

    def off_by_one(g, logn):
        s = real(g, logn)
        s[5][17] = (s[5][17] + 1) % F.Q
        return s
    try:
        F.ntt_layers = off_by_one
        assert F._native_layers(lib, 9, f)[0] is False
    finally:
        F.ntt_layers = real


def test_fndsa_codec_and_ntt_definitions():
    import random
    from pq_verify import fndsa as F
    rng = random.Random(5)
    s = [rng.randint(-2047, 2047) for _ in range(512)]
    enc = F.compress(s)
    assert F.decompress(enc, 512) == (s, len(enc))
    with pytest.raises(F.Reject):
        F.decompress(F.compress([2048] + s[1:]), 512)
    for logn in (9, 10):
        a = [rng.randrange(F.Q) for _ in range(1 << logn)]
        b = [rng.randrange(F.Q) for _ in range(1 << logn)]
        assert F.poly_mul(a, b, logn) == F.poly_mul_schoolbook(a, b)
    c = F.hash_to_point(b"\x00" * 40, b"msg", 1024)
    assert len(c) == 1024 and all(0 <= x < F.Q for x in c)


def test_fndsa_cli_reports_the_draft_track(tmp_path):
    import json
    code, out = _cli("--fndsa", "--json", str(tmp_path / "f.json"))
    assert code == 0, out
    assert "DRAFT TRACK" in out
    doc = json.loads((tmp_path / "f.json").read_text())
    assert doc["schema"] == "pq-verify/fndsa-result"
    assert doc["track"] == "draft" and doc["standard"] == "FIPS 206 (draft)"
    assert doc["verified"] and doc["summary"]["checks_total"] == 188


# ----------------------------------------------------------------------
# --audit-fndsa: a vendor's FN-DSA library (DRAFT TRACK). The pinned PQClean
# Falcon builds and their mutants run in CI (tools/vendor_audit.py); here a
# shim whose verify/open call back into pq_verify.fndsa exercises the ctypes
# path offline, with faults planted in the callbacks.
# ----------------------------------------------------------------------

_FNDSA_KEEP = []          # ctypes callbacks must outlive the library calls


def _fndsa_shim(tmp_path, accept=None, padded_too=False, fpr=None):
    """accept(pk, msg, sig) -> bool decides verify; default: pq-verify's own.
    fpr: a tuple of -D defines (empty for the correct one) links in
    tests/data/fpr_stub.c, Falcon's emulated arithmetic as PQClean exports it."""
    import ctypes as C, shutil, subprocess
    from pq_verify import fndsa as F
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    root = pathlib.Path(__file__).resolve().parent.parent
    so = tmp_path / f"libfndsashim{len(list(tmp_path.glob('*.so')))}.so"
    stub = ([] if fpr is None else
            ["-std=gnu11", *(f"-D{d}" for d in fpr), str(root / "tests" / "data" / "fpr_stub.c")])
    subprocess.run(["gcc", "-O1", "-fPIC", "-shared", "-o", str(so),
                    *(["-DPQVTEST_PADDED_TOO"] if padded_too else []),
                    str(root / "tests" / "data" / "fndsa_shim.c"), *stub, "-lm"],
                   check=True, capture_output=True)
    lib = C.CDLL(str(so))
    U8, SZ, PSZ = C.POINTER(C.c_uint8), C.c_size_t, C.POINTER(C.c_size_t)
    accept = accept or (lambda pk, m, s: F.verify(pk, m, s)[0])

    @C.CFUNCTYPE(C.c_int, U8, SZ, U8, SZ, U8)
    def ver(sig, sl, m, ml, pk):
        return 0 if accept(C.string_at(pk, 897), C.string_at(m, ml),
                           C.string_at(sig, sl)) else -1

    @C.CFUNCTYPE(C.c_int, U8, PSZ, U8, SZ, U8)
    def opn(m, ml, sm, sl, pk):
        got, _ = F.open_signed(C.string_at(pk, 897), C.string_at(sm, sl))
        if got is None:
            return -1
        C.memmove(m, got, len(got))
        ml[0] = len(got)
        return 0
    lib.pqvtest_fndsa_register(ver, opn)
    _FNDSA_KEEP.extend([lib, ver, opn])
    return str(so)


def _fndsa_audit(so, **kw):
    from pq_verify.fndsa_audit import pqverify_audit_fndsa
    with contextlib.redirect_stdout(io.StringIO()):
        return pqverify_audit_fndsa(so, "FN-DSA-512", verbose=False, **kw)


def test_fndsa_audit_correct_verifier_verifies(tmp_path):
    r = _fndsa_audit(_fndsa_shim(tmp_path))
    assert r["verified"], r["failures"]
    assert r["detail"]["verify"] == (7, 7) and r["detail"]["open"] == (8, 8)
    assert r["detail"]["reject"] == (65, 65)
    # no keypair/signing entry points: not applicable, never passed
    assert "keyGen" not in r["detail"] and "sign" not in r["detail"]
    assert r["not_applicable"]["keyGen"][0] == 3 and r["not_applicable"]["sign"][0] == 24
    assert r["track"] == "draft"


def test_fndsa_audit_catches_a_verifier_that_accepts_minus_zero(tmp_path):
    from pq_verify import fndsa as F

    def lax(pk, m, s):
        ok, why = F.verify(pk, m, s)
        return ok or "-0" in why
    r = _fndsa_audit(_fndsa_shim(tmp_path, lax))
    assert not r["verified"]
    assert {f["case"] for f in r["failures"]} == {"a zero coefficient encoded as -0"}


def test_fndsa_audit_catches_a_verifier_without_a_range_check(tmp_path):
    """The w + q mutant is the same key mod q: only a decoder range check can
    refuse it, so a verifier without one is caught (an out-of-range value that
    changed the key would have been refused by the norm check instead)."""
    from pq_verify import fndsa as F

    def no_range(pk, m, s):
        acc = int.from_bytes(pk[1:], "big")
        h = [((acc >> (8 * 896 - 14 * (i + 1))) & 0x3FFF) % F.Q for i in range(512)]
        canon = pk[:1] + int("".join(f"{w:014b}" for w in h), 2).to_bytes(896, "big")
        return F.verify(canon, m, s)[0]
    r = _fndsa_audit(_fndsa_shim(tmp_path, no_range))
    assert not r["verified"]
    assert all(f["case"].startswith("public key coefficient >= q") for f in r["failures"])


def test_fndsa_audit_catches_a_verifier_that_ignores_the_key_header(tmp_path):
    from pq_verify import fndsa as F
    r = _fndsa_audit(_fndsa_shim(
        tmp_path, lambda pk, m, s: F.verify(bytes([9]) + pk[1:], m, s)[0]))
    assert not r["verified"]
    assert {f["case"] for f in r["failures"]} == {
        "public key header names the other parameter set"}


def test_fndsa_audit_never_guesses_between_variants(tmp_path):
    r = _fndsa_audit(_fndsa_shim(tmp_path, padded_too=True))
    assert r is None
    sym = "PQCLEAN_FALCON512_CLEAN_crypto_sign_verify"
    r = _fndsa_audit(_fndsa_shim(tmp_path, padded_too=True), symbols={"verify": sym})
    assert r is not None and r["via"]["verify"] == sym


def test_fndsa_secret_keys_match_their_public_keys():
    """The keyGen check h * f = g mod q, on the pinned PQClean key pairs."""
    import gzip, json
    from pq_verify import fndsa as F
    from pq_verify.fndsa_audit import decode_secret_key
    with gzip.open(F.BUNDLE, "rt") as fh:
        b = json.load(fh)
    for key in ("pqclean/falcon-512/testvectors", "pqclean/falcon-1024/testvectors"):
        lines = b[key].split()
        pk, sk = bytes.fromhex(lines[0]), bytes.fromhex(lines[1])
        logn, h = F.decode_public_key(pk)
        f, g, _ = decode_secret_key(sk, logn)
        assert F.poly_mul([x % F.Q for x in f], h, logn) == [x % F.Q for x in g]
        g2 = list(g)
        g2[0] += 1
        assert F.poly_mul([x % F.Q for x in f], h, logn) != [x % F.Q for x in g2]


@pytest.mark.parametrize("key,logn", [("pqclean/falcon-512/testvectors", 9),
                                      ("pqclean/falcon-1024/testvectors", 10)])
def test_fndsa_secret_keys_solve_the_ntru_equation_exactly(key, logn):
    """f G - g F = q with G recomputed, and both Gram-Schmidt norms below
    1.17^2 q, in exact arithmetic, on the pinned PQClean keys. Each check
    must also fail when its condition does."""
    import gzip, json
    from fractions import Fraction
    from pq_verify import fndsa as F
    from pq_verify.fndsa_audit import decode_secret_key, ntru_checks, BOUND_SQ, KEY_CHECKS
    assert BOUND_SQ == Fraction(117, 100) ** 2 * 12289
    with gzip.open(F.BUNDLE, "rt") as fh:
        sk = bytes.fromhex(json.load(fh)[key].split()[1])
    f, g, F_ = decode_secret_key(sk, logn)
    res = ntru_checks(f, g, F_, logn)
    assert [r[0] for r in res] == list(KEY_CHECKS)
    assert all(ok for _, ok, _ in res), res
    F2 = list(F_)
    F2[3] -= 1                                   # off by one: no longer a solution
    assert ntru_checks(f, g, F2, logn)[0][1] is False
    n = 1 << logn
    one, x = [1] + [0] * (n - 1), [0, 1] + [0] * (n - 2)
    # f = 1, g = x: ||(g, -f)||^2 = 2, but D = 2, so the second norm is q^2 / 2
    tiny = ntru_checks(one, x, [0] * n, logn)
    assert tiny[1][1] is True and tiny[2][1] is False and tiny[2][2] == "75509760.5000"
    # f = g = 5 (1 + x + ... ): the first norm alone is over
    big = ntru_checks([5] * n, [5] * n, [0] * n, logn)
    assert big[1][1] is False


def test_curve_supersingular_rule_is_exact():
    """j = 0 is supersingular iff p = 2 mod 3, j = 1728 iff p = 3 mod 4
    (Deuring); any other j only when the trace is 0. The old rule flagged
    every j = 0 or 1728 curve."""
    import pq_verify.core as core

    def flagged(a, b, p):
        with _isolated_degraded(), contextlib.redirect_stdout(io.StringIO()):
            r = core.audit_curve({}, a, b, p)
        return any(f["description"].startswith("Supersingular") for f in r.findings)
    for c in [(0, 1, 17), (0, 1, 23), (1, 0, 19), (1, 0, 23), (1, 1, 17),
              (1, 0, 1000000000000091)]:
        assert flagged(*c), c
    for c in [(0, 1, 97), (0, 1, 7), (1, 0, 17), (1, 0, 97), (1, 4, 31)]:
        assert not flagged(*c), c


def test_fndsa_audit_cli_inputs_and_report(tmp_path):
    from pq_verify.report import to_json_fndsa_audit
    code, out = _cli("--fndsa-symbol", "verify=x", "--fndsa")
    assert code == 2 and "--audit-fndsa" in out
    so = tmp_path / "x.so"
    so.write_bytes(b"")
    code, out = _cli("--audit-fndsa", str(so), "FN-DSA-768")
    assert code == 2 and "unknown parameter set" in out
    doc = to_json_fndsa_audit(None, param_set="FN-DSA-512", reason="no entry point")
    assert doc["status"] == "CANNOT VERIFY" and doc["track"] == "draft"
    assert doc["findings"] == ["cannot verify: no entry point"]


def test_fndsa_vendor_rows_and_mutants_are_well_formed_and_published():
    import re
    mod, root = _vendor_audit()
    rows = mod.load_fndsa_table()
    assert {r["build"] for r in rows} == set(mod.FNDSA_BUILDS)
    for row in rows:
        assert re.fullmatch(r"[0-9a-f]{40}", row["commit"]), row["library"]
        assert row["mutants"]
        for m in row["mutants"]:
            assert m["set"] in row["sets"]
            assert m["fails"] and set(m["fails"]) <= set(row["results"][m["set"]]), m["name"]
            # invisible to the KAT is checked against PQClean's own generator,
            # and means something only for a bug no other stage sees
            if m.get("kat_unchanged"):
                assert m.get("only") and row["build"] == "pqclean-falcon", m["name"]
    arithmetic = [m for r in rows for m in r["mutants"]
                  if all(s.startswith("fpr_") for s in m["fails"])]
    assert len(arithmetic) == 3 and all(m.get("kat_unchanged") for m in arithmetic)
    # constant time: every set recorded, a leak fails the stage and only a
    # leak does, and a planted leak is one the unmodified build does not have
    for row in rows:
        assert set(row["ct"]) == set(row["ct_leaks"]) == set(row["sets"]), row["library"]
        for ps in row["sets"]:
            assert row["ct"][ps] == {"ct:sign": [int(not row["ct_leaks"][ps]), 1]}
        for m in row.get("ct_mutants", []):
            assert m["set"] in row["sets"] and m["leaks_added"] and m.get("only"), m["name"]
            assert not set(m["leaks_added"]) & set(row["ct_leaks"][m["set"]]), m["name"]
    assert [len(r.get("ct_mutants", [])) for r in rows] == [1, 0, 0]
    text = (root / "AUDITS.md").read_text()
    published = text.split(mod.FNDSA_BEGIN, 1)[1].split(mod.FNDSA_END, 1)[0].strip()
    assert published == mod.fndsa_markdown(rows).strip(), (
        "AUDITS.md is out of date: paste the FN-DSA table from "
        "`python3 tools/vendor_audit.py --markdown` between the vendor-audits-fndsa markers")


# ----------------------------------------------------------------------
# FN-DSA constant time (pq_verify.ct_fndsa): signing under memcheck, the
# signer's by-design branches matched by function and source line.
# tests/data/ct_fndsa_shim.c signs with one such branch (the sampler's
# rejection, on PQClean's own line) and plants leaks by -D.
# ----------------------------------------------------------------------

def _ct_fndsa_shim(tmp_path, define=None, debug=True, keep_source=True):
    import shutil, subprocess
    from pq_verify.ct_audit import available
    why = available()
    if why:
        pytest.skip(why)
    root = pathlib.Path(__file__).resolve().parent.parent
    src = tmp_path / f"ct_fndsa_shim_{define or 'clean'}.c"
    shutil.copy(root / "tests" / "data" / "ct_fndsa_shim.c", src)
    so = tmp_path / f"ctfndsa_{define or 'clean'}{'' if debug else '_nodebug'}.so"
    subprocess.run([shutil.which("cc") or "gcc", "-O1", "-fPIC", "-shared",
                    *(["-g"] if debug else []), *([f"-D{define}"] if define else []),
                    "-o", str(so), str(src)], check=True, capture_output=True)
    if not keep_source:
        src.unlink()
    return str(so)


def _ct_fndsa_run(so):
    from pq_verify.ct_fndsa import run_fndsa
    sk = bytes([0x59]) + bytes(i * 7 & 0xFF for i in range(1, 1281))
    return run_fndsa(so, "FN-DSA-512", "crypto_sign_signature", sk, 809, signatures=2)


def test_ct_fndsa_lists_the_signers_own_branch_and_passes(tmp_path):
    r = _ct_fndsa_run(_ct_fndsa_shim(tmp_path))
    assert r["stages"] == {"sign": (1, 1)} and not r["leaks"] and not r["unjudged"]
    assert r["intended"] and all(s["function"] in ("sampler", "BerExp")
                                 and "rejection" in s["why"] for s in r["intended"])
    assert r["selftest"] and "keyGen" in r["not_applicable"]


def test_ct_fndsa_catches_a_branch_outside_the_signers_sites(tmp_path):
    r = _ct_fndsa_run(_ct_fndsa_shim(tmp_path, "LEAK_BRANCH"))
    assert r["stages"] == {"sign": (0, 1)} and r["intended"]
    (lk,) = r["leaks"]
    assert (lk["kind"], lk["function"]) == ("branch on a secret", "crypto_sign_signature")
    assert lk["where"].startswith("ct_fndsa_shim_LEAK_BRANCH.c:")


def test_ct_fndsa_catches_a_secret_table_index_with_or_without_debug_information(tmp_path):
    for debug in (True, False):
        r = _ct_fndsa_run(_ct_fndsa_shim(tmp_path, "LEAK_INDEX", debug=debug))
        assert r["stages"] == {"sign": (0, 1)}, debug
        assert [(lk["kind"], lk["function"]) for lk in r["leaks"]] == [
            ("secret used as a memory address", "crypto_sign_signature")]


def test_ct_fndsa_cannot_verify_without_line_information_or_source(tmp_path):
    """The signer's own branch is told from a leak by its source line: with
    no debug information, or the source not where it says, the branch cannot
    be judged, and the stage says CANNOT VERIFY, not PASS and not FAIL."""
    for kw, why in (({"debug": False}, "no source line"),
                    ({"keep_source": False}, "is not readable")):
        r = _ct_fndsa_run(_ct_fndsa_shim(tmp_path, **kw))
        assert r["stages"] == {"cannot-verify": (0, 1)} and not r["leaks"], kw
        assert r["unjudged"] and all(why in u["why"] for u in r["unjudged"]), kw


def test_ct_fndsa_refuses_a_signer_that_draws_no_secret_randomness(tmp_path):
    from pq_verify.ct_audit import Unavailable
    with pytest.raises(Unavailable, match="no randomness through the driver but the nonce"):
        _ct_fndsa_run(_ct_fndsa_shim(tmp_path, "NO_SEED"))


def test_ct_fndsa_refuses_memcheck_that_deletes_discarded_loads(tmp_path, monkeypatch):
    from pq_verify import ct_audit
    so = _ct_fndsa_shim(tmp_path)
    monkeypatch.setattr(ct_audit, "MEMCHECK", ct_audit.MEMCHECK[:-1])
    with pytest.raises(ct_audit.Unavailable, match="self-test"):
        _ct_fndsa_run(so)


def test_ct_fndsa_judges_by_function_and_source_line(tmp_path):
    """No Valgrind: memcheck's XML, written out. A branch is the signer's
    own only if both its function and its source line are in SITES; the
    line alone in another function is a finding, as is the branch GCC puts
    in fpr_floor, inlined into the sampler."""
    from pq_verify import ct_fndsa as C
    lines = ["x"] * 12
    lines[9] = "        if (BerExp(&spc->p, x, ccs)) {"
    lines[10] = "    } while (!w && i > 0);"
    lines[11] = "    xi ^= (xi ^ -(int64_t)t) & -(int64_t)((uint32_t)(63 - cc) >> 31);"
    (tmp_path / "sign.c").write_text("\n".join(lines) + "\n")
    lib, other = str(tmp_path / "lib.so"), "/usr/lib/libc.so.6"

    def frame(fn, line, obj=lib, file="sign.c"):
        where = f"<dir>{tmp_path}</dir><file>{file}</file><line>{line}</line>" if line else ""
        return f"<frame><ip>0x1</ip><obj>{obj}</obj><fn>{fn}</fn>{where}</frame>"

    def err(u, kind, frames, what=""):
        return (f"<error><unique>{u}</unique><kind>{kind}</kind><what>{what}</what>"
                f"<stack>{''.join(frames)}</stack></error>")
    ptr = C._POINTER
    errors = [
        err("0x1", "UninitCondition", [frame("PQCLEAN_FALCON512_CLEAN_sampler", 10)]),
        err("0x2", "UninitCondition", [frame("fpr_floor", 12),
                                       frame("PQCLEAN_FALCON512_CLEAN_sampler", 10)]),
        err("0x3", "UninitValue", [frame("PQCLEAN_FALCON512_CLEAN_fpr_add", 12)],
            f"Use of uninitialised value of size {ptr}"),
        err("0x4", "UninitValue", [frame("do_sign_dyn", 12)],
            "Use of uninitialised value of size 1"),
        err("0x5", "UninitCondition", [frame("ffSampling_fft_dyntree.constprop.0", 11)]),
        err("0x6", "UninitCondition", [frame("memcmp", 0, obj=other)]),
        err("0x7", "UninitCondition", [frame("PQCLEAN_FALCON512_CLEAN_comp_encode", 0)]),
        err("0x8", "Leak_DefinitelyLost", [frame("main", 0, obj=other)]),
    ]
    counts = "".join(f"<pair><count>{n}</count><unique>0x{i}</unique></pair>"
                     for i, n in enumerate((7, 2048, 3, 5, 1, 1, 9, 1), 1))
    xml = tmp_path / "mc.xml"
    xml.write_text(f"<valgrindoutput>{''.join(errors)}"
                   f"<errorcounts>{counts}</errorcounts></valgrindoutput>")
    intended, findings, unjudged = C.judge(C.parse(str(xml)), lib)
    assert set(intended) == {("branch", "sampler", "sign.c:10")}
    assert intended[("branch", "sampler", "sign.c:10")][0] == 7
    assert set(findings) == {("branch", "fpr_floor", "sign.c:12"),
                             ("address", "fpr_add", "sign.c:12"),
                             ("branch", "ffSampling_fft_dyntree", "sign.c:11")}
    assert findings[("branch", "fpr_floor", "sign.c:12")][0] == 2048
    assert set(unjudged) == {("operand", "do_sign_dyn", "sign.c:12"),
                             ("branch", "memcmp", None), ("branch", "comp_encode", None)}
    assert "not in the library's own code" in unjudged[("branch", "memcmp", None)][1]
    assert "no source line" in unjudged[("branch", "comp_encode", None)][1]


def test_ct_fndsa_sites_are_compared_without_the_namespace():
    from pq_verify import ct_fndsa as C
    assert C.normalise("    if (PQCLEAN_FALCONPADDED1024_AVX2_is_short_half(sqn, s2tmp, "
                       "logn)) {") == "if (is_short_half(sqn, s2tmp, logn)) {"
    assert ("do_sign_dyn", "if (is_short_half(sqn, s2tmp, logn)) {") in C.SITES
    assert C._name("PQCLEAN_FALCON512_CLEAN_sampler") == "sampler"
    assert C._name("ffSampling_fft_dyntree.constprop.0") == "ffSampling_fft_dyntree"
    assert all(t == C.normalise(t) for _fn, t in C.SITES)


def test_fndsa_audit_constant_time_without_a_signer_is_not_applicable(tmp_path):
    r = _fndsa_audit(_fndsa_shim(tmp_path), constant_time=True)
    assert r["verified"] and r["status"] == "VERIFIED"
    assert not any(s.startswith("ct:") for s in r["detail"])
    c, why = r["not_applicable"]["ct:sign"]
    assert c == 1 and "no keypair or signing entry point" in why


def _canned_ct(stage, leaks=(), unjudged=()):
    return {"stages": {stage: (int(stage == "sign" and not leaks), 1)}, "leaks": list(leaks),
            "unjudged": list(unjudged), "intended": [], "signatures": 4, "policy": "p",
            "not_applicable": {"keyGen": "k"}, "divisions": {}, "divisions_not_listed": None,
            "tool": "valgrind-3.22.0", "selftest": True}


def test_fndsa_audit_constant_time_cannot_verify_is_not_a_finding(tmp_path, monkeypatch):
    from pq_verify import fndsa_audit
    from pq_verify.report import to_json_fndsa_audit
    why = "no source line for it in the library's debug information"
    ct = _canned_ct("cannot-verify", unjudged=[{"kind": "branch on a secret",
                                                "function": "sampler", "where": None,
                                                "count": 9, "why": why}])
    monkeypatch.setattr(fndsa_audit, "_constant_time", lambda v: (dict(ct["stages"]), ct))
    r = _fndsa_audit(_fndsa_shim(tmp_path), constant_time=True)
    assert r["detail"]["ct:cannot-verify"] == (0, 1)
    assert not r["verified"] and r["status"] == "CANNOT VERIFY"
    doc = to_json_fndsa_audit(r, param_set="FN-DSA-512")
    assert doc["status"] == "CANNOT VERIFY" and doc["constant_time"] is ct
    assert doc["findings"] == [
        f"FN-DSA (draft): constant time: cannot verify: branch on a secret in sampler, "
        f"9 time(s): {why}"]
    assert "constant_time_checked" not in doc["side_channel"]
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        fndsa_audit.pqverify_audit_fndsa(_fndsa_shim(tmp_path), "FN-DSA-512",
                                         constant_time=True, signatures=0)
    assert "CANNOT VERIFY  ct:sign" in out.getvalue() and why in out.getvalue()


def test_fndsa_audit_constant_time_leak_is_a_finding(tmp_path, monkeypatch):
    from pq_verify import fndsa_audit
    from pq_verify.report import to_json_fndsa_audit
    ct = _canned_ct("sign", leaks=[{"kind": "branch on a secret", "function": "fpr_floor",
                                    "where": "fpr.h:352", "count": 4096,
                                    "why": "not a site the signer takes by design"}])
    monkeypatch.setattr(fndsa_audit, "_constant_time", lambda v: (dict(ct["stages"]), ct))
    r = _fndsa_audit(_fndsa_shim(tmp_path), constant_time=True)
    assert r["detail"]["ct:sign"] == (0, 1) and r["status"] == "FINDINGS PRESENT"
    doc = to_json_fndsa_audit(r, param_set="FN-DSA-512")
    assert doc["status"] == "FINDINGS PRESENT"
    assert doc["findings"] == ["FN-DSA (draft): stage ct:sign: memcheck: branch on a "
                               "secret in fpr_floor (fpr.h:352), 4,096 time(s)"]
    seen = doc["side_channel"]["constant_time_checked"]
    assert seen["leak_free"] is False and seen["operations"] == ["sign"]


def test_fndsa_constant_time_that_runs_out_of_time_fails_saying_so(monkeypatch):
    """A signer that hangs under memcheck fails the stage, with the reason;
    it does not take the rest of the audit down with it."""
    import subprocess, types
    from pq_verify import ct_fndsa, fndsa_audit

    def hangs(*a, **kw):
        raise subprocess.TimeoutExpired(["valgrind"], 900)
    monkeypatch.setattr(ct_fndsa, "run_fndsa", hangs)
    v = types.SimpleNamespace(has=lambda role: True, path="lib.so", set="FN-DSA-512",
                              keypair=lambda: (b"", b"\x59" + bytes(1280)),
                              sym={"sign": "crypto_sign_signature"}, max_sig=752,
                              padded_len=666)
    stages, ct = fndsa_audit._constant_time(v)
    assert stages == {"unavailable": (0, 1)}
    assert "did not finish within 900 s" in ct["unavailable"]


def test_fndsa_constant_time_flag_is_accepted_with_audit_fndsa():
    code, out = _cli("--constant-time")
    assert code == 2 and "--audit-fndsa" in out and "does nothing without" in out


# ----------------------------------------------------------------------
# FN-DSA: Falcon's emulated floating point (pq_verify.fndsa_fpr), the fpr_*
# stages of --audit-fndsa. tests/data/fpr_stub.c exports the functions under
# PQClean's names, computed on the CPU's IEEE-754 arithmetic, with the three
# defects the vendor audits plant in PQClean's own source as -D options.
# ----------------------------------------------------------------------

_FPR_COUNTS = {"scaled": 1214, "add": 3010, "mul": 2005, "div": 1805, "sqrt": 1306,
               "expm_p63": 10006}


def _fpr_na(r):
    return {s: why for s, (_c, why) in r["not_applicable"].items() if s.startswith("fpr_")}


def test_fpr_reference_rounds_exactly():
    from fractions import Fraction as Fr
    from pq_verify import fndsa_fpr as P
    one = 0x3FF0000000000000
    assert P.decode(one) == 1 and P.encode(Fr(1)) == one and P.encode(Fr(-1)) == P.SIGN | one
    assert P.decode(1) is None and P.decode(0x7FF0000000000000) is None   # subnormal, infinity
    # 1 + 2^-53 lies halfway between 1 and 1 + 2^-52: to the even one, 1
    assert P.encode(1 + Fr(1, 2 ** 53)) == one
    # (1 + 2^-52) + 2^-53 is halfway again; now the even one is above
    assert P.encode(1 + Fr(1, 2 ** 52) + Fr(1, 2 ** 53)) == one + 2
    assert P.encode(-(1 + Fr(1, 2 ** 52) + Fr(1, 2 ** 53))) == P.SIGN | (one + 2)
    # just below halfway, and just above
    assert P.encode(1 + Fr(1, 2 ** 53) - Fr(1, 2 ** 200)) == one
    assert P.encode(1 + Fr(1, 2 ** 53) + Fr(1, 2 ** 200)) == one + 1
    # a carry out of the mantissa; and outside Falcon's domain, no answer
    assert P.encode(2 - Fr(1, 2 ** 54)) == 0x4000000000000000
    assert P.encode(Fr(2) ** 1024) is None and P.encode(Fr(1, 2 ** 1023)) is None
    assert P.sqrt_rounded(0x4010000000000000) == P.bits(2.0)
    assert P.sqrt_rounded(P.bits(2.0)) == P.bits(math.sqrt(2.0))
    assert P.sqrt_rounded(P.SIGN | one) is None
    # ApproxExp at its corners: exp(0) * 1/2 is 2^62 exactly; ccs = 0 gives 0
    assert P.approx_exp(0, 0x3FE0000000000000) == 1 << 62
    assert P.approx_exp(0, 0) == 0


@pytest.mark.parametrize("seed", [bytes(32), bytes(range(32)), b"\xff" * 32])
def test_fpr_reference_agrees_with_ieee754_and_exp(seed):
    """What the stage relies on before it judges a library: on every case
    it asks, the exact reference equals this machine's IEEE-754 answer, and
    ApproxExp lies within 2^-50 of exp. The counts do not depend on the seed."""
    from pq_verify import fndsa_fpr as P
    asked = P.cases(seed)
    ok, worst = P.check_reference(asked)
    assert ok, worst
    assert 0 < worst <= P.EXPM_TOLERANCE
    assert {op: len(v) for op, v in asked.items()} == _FPR_COUNTS
    # the built ties are ties: halfway, so rounding them is a choice
    from fractions import Fraction as Fr
    halfway = 0
    for x, y in asked["add"]:
        v = P.decode(x) + P.decode(y)
        w = P.encode(v)
        if v and w is not None:
            lo = P.decode(w)
            other = P.decode(w + 1 if (v > lo) == (lo > 0) else w - 1)
            halfway += v == (lo + other) / 2
    assert halfway > 500, halfway


def test_fndsa_audit_checks_the_emulated_arithmetic(tmp_path):
    r = _fndsa_audit(_fndsa_shim(tmp_path, fpr=()))
    assert r["verified"], r["failures"][:3]
    for op, n in _FPR_COUNTS.items():
        assert r["detail"]["fpr_" + op] == (n, n)
        assert r["via"]["fpr_" + op] == f"PQCLEAN_FALCON512_CLEAN_fpr_{op}"
    f = r["fpr"]
    assert f["reference"] == "confirmed" and len(bytes.fromhex(f["seed"])) == 32
    assert not f["seed_supplied"]
    assert [i["prefix"] for i in f["implementations"]] == ["PQCLEAN_FALCON512_CLEAN_"]
    assert not _fpr_na(r)


@pytest.mark.parametrize("mutant,failing", [
    ("MUT_TIES_AWAY", {"fpr_scaled", "fpr_add", "fpr_mul"}),
    ("MUT_TRUNC", {"fpr_scaled", "fpr_add", "fpr_mul", "fpr_div", "fpr_sqrt"}),
    ("MUT_EXPM_COEFF", {"fpr_expm_p63"}),
])
def test_fndsa_audit_catches_each_planted_arithmetic_defect(tmp_path, mutant, failing):
    """The defects the vendor audits plant in PQClean's Falcon, here in the
    stand-in: each fails its arithmetic stages and nothing else. On PQClean
    itself none of them changes the NIST known-answer output (AUDITS.md)."""
    r = _fndsa_audit(_fndsa_shim(tmp_path, fpr=(mutant,)))
    assert not r["verified"]
    assert {s for s, (p, t) in r["detail"].items() if p < t} == failing
    # every failing stage has an example, however many failed before it
    assert {f["stage"] for f in r["failures"]} == failing
    first = next(f for f in r["failures"] if f["stage"] in failing)
    assert first["case"].startswith("PQCLEAN_FALCON512_CLEAN_fpr_")
    if mutant == "MUT_EXPM_COEFF":
        # still within 2^-50 of the true value: only the bit-exact check sees it
        assert "the reference" in first["detail"] and "beyond" not in first["detail"]
    else:
        assert "correctly rounded" in first["detail"] and "in the last place" in first["detail"]


def test_fndsa_audit_arithmetic_that_is_not_there_is_not_applicable(tmp_path):
    """No fpr_* exported (a build on the CPU's floating point): the stages
    are not applicable, with the reason, and never counted as passed. A build
    that exports fpr_expm_p63 alone, taking doubles, is not the emulation and
    is not called with words."""
    from pq_verify.fndsa_fpr import STAGES
    r = _fndsa_audit(_fndsa_shim(tmp_path))
    assert not any(s.startswith("fpr_") for s in r["detail"]) and r["verified"]
    assert set(_fpr_na(r)) == set(STAGES)
    assert all("no Falcon emulated-arithmetic" in w for w in _fpr_na(r).values())
    r = _fndsa_audit(_fndsa_shim(tmp_path, fpr=("NATIVE_EXPM_ONLY",)))
    assert not any(s.startswith("fpr_") for s in r["detail"])
    assert all("but not fpr_add, fpr_mul, fpr_div" in w for w in _fpr_na(r).values())
    assert r["fpr"]["not_emulated"] and not r["fpr"]["implementations"]


def test_fndsa_audit_arithmetic_named_for_the_other_set_is_not_used(tmp_path):
    """fpr_* named for Falcon-1024 does not serve an FN-DSA-512 audit; a
    name without a set (the reference's falcon_inner_) serves both."""
    r = _fndsa_audit(_fndsa_shim(tmp_path, fpr=("FPR_NS=PQCLEAN_FALCON1024_CLEAN_",)))
    assert not any(s.startswith("fpr_") for s in r["detail"])
    r = _fndsa_audit(_fndsa_shim(tmp_path, fpr=("FPR_NS=falcon_inner_",)))
    assert r["detail"]["fpr_add"] == (3010, 3010)
    assert r["via"]["fpr_add"] == "falcon_inner_fpr_add"


def test_fpr_seed_is_recorded_and_replays_the_same_inputs(tmp_path):
    so = _fndsa_shim(tmp_path, fpr=("MUT_EXPM_COEFF",))
    seed = bytes(range(32))
    a, b = _fndsa_audit(so, fpr_seed=seed), _fndsa_audit(so, fpr_seed=seed)
    assert a["fpr"]["seed"] == seed.hex() and a["fpr"]["seed_supplied"]
    assert a["failures"] == b["failures"] and a["detail"] == b["detail"]
    c = _fndsa_audit(so)
    assert c["fpr"]["seed"] != seed.hex() and not c["fpr"]["seed_supplied"]
    assert c["detail"]["fpr_expm_p63"][1] == a["detail"]["fpr_expm_p63"][1] == 10006


def test_fpr_reference_that_cannot_be_confirmed_stops_the_stage(tmp_path, monkeypatch):
    """If the reference and this machine's floating point disagree, or
    ApproxExp strays from exp, no answer is judged: never a pass, never a
    finding. The library does export the functions, so they do apply, and the
    audit is CANNOT VERIFY, saying why, with the run degraded. It was VERIFIED
    with the stages listed as not applicable."""
    from pq_verify import fndsa_fpr as P
    from pq_verify.core import DEGRADED
    from pq_verify.report import to_json_fndsa_audit
    monkeypatch.setitem(DEGRADED, "skipped_checks", [])
    real = P.hardware
    monkeypatch.setattr(P, "hardware", lambda op, a, b=None: real(op, a, b) ^ (op == "div"))
    so = _fndsa_shim(tmp_path, fpr=())
    r = _fndsa_audit(so)
    assert not any(s.startswith("fpr_") for s in r["detail"]) and not _fpr_na(r)
    assert r["detail"]["fpr:cannot-verify"] == (0, 1)
    assert (r["status"], r["verified"]) == ("CANNOT VERIFY", False)
    assert {s for s, o in r["outcomes"].items() if o not in ("pass", "not_applicable")} \
        == {"fpr:cannot-verify"} and r["outcomes"]["fpr:cannot-verify"] == "cannot_check"
    assert "disagree on fpr_div" in r["fpr"]["reference"]
    assert DEGRADED["skipped_checks"] == ["FN-DSA emulated arithmetic (FN-DSA-512)"]
    doc = to_json_fndsa_audit(r, param_set="FN-DSA-512")
    assert (doc["status"], doc["finding_rules"], doc["finding_keys"]) \
        == ("CANNOT VERIFY", ["PQV000"], ["fpr:cannot-verify"])
    assert "could not be confirmed" in doc["findings"][0]
    assert "disagree on fpr_div" in doc["findings"][0]
    monkeypatch.setattr(P, "hardware", real)
    monkeypatch.setattr(P, "EXPM_C", P.EXPM_C[:6] + (P.EXPM_C[6] + (1 << 40),) + P.EXPM_C[7:])
    r = _fndsa_audit(so)
    assert "beyond 2^-50" in r["fpr"]["reference"]
    assert not any(s.startswith("fpr_") for s in r["detail"]) and not r["verified"]


def test_fndsa_cli_reports_and_replays_the_arithmetic(tmp_path):
    import json as _json
    from pq_verify.report import to_json_fndsa_audit
    so = _fndsa_shim(tmp_path, fpr=("MUT_TRUNC",))
    _IN_PROCESS_SHIMS.add(so)
    out, seed = tmp_path / "r.json", "ab" * 32
    code, text = _cli("--audit-fndsa", so, "FN-DSA-512", "--fresh-seed", seed,
                      "--json", str(out))
    assert code != 0 and "FAIL  fpr_div" in text and f"seed {seed} (supplied)" in text
    doc = _json.loads(out.read_text())
    assert doc["status"] == "FINDINGS PRESENT"
    assert doc["arithmetic"]["seed"] == seed and doc["arithmetic"]["seed_supplied"]
    assert doc["stages"]["fpr_div"]["total"] == 1805 > doc["stages"]["fpr_div"]["passed"]
    assert any(f.startswith("FN-DSA (draft): stage fpr_sqrt:") for f in doc["findings"])
    code, text = _cli("--audit-fndsa", so, "FN-DSA-512", "--fresh-seed", "abc")
    assert code == 2 and "64 hexadecimal digits" in text
    code, text = _cli("--fresh-seed", seed, "--fndsa")
    assert code == 2 and "--audit-contained or --audit-fndsa" in text
    # the stand-in with no arithmetic: one line says why, the run still verifies
    plain = _fndsa_shim(tmp_path)
    _IN_PROCESS_SHIMS.add(plain)
    code, text = _cli("--audit-fndsa", plain, "FN-DSA-512")
    assert code == 0 and text.count("n/a   fpr_*") == 1 and "FAIL" not in text


# ----------------------------------------------------------------------
# FN-DSA: the statistics of a library's signatures (pq_verify.fndsa_stats),
# the sampler stage of --audit-fndsa. No stand-in can sign (a short (s1, s2)
# needs the trapdoor), so the tests drive the statistics with synthetic
# vectors, and collect() with pinned signatures; PQClean's real signer and
# its planted sampler defects are the vendor audits'.
# ----------------------------------------------------------------------

def _sampler_acc(rows, logn=9):
    from pq_verify import fndsa_stats as St
    acc = St.accumulator(logn)
    for s in rows:
        St.add(acc, s)
    return acc


def _gaussian_rows(seed, count, scale=1.0, shift=None, flip=0.0, logn=9):
    import random
    from pq_verify.fndsa_stats import SIGMA
    rng = random.Random(seed)
    d, sigma = 2 << logn, SIGMA[logn] * scale
    rows = []
    for _ in range(count):
        s = [round(rng.gauss(0, sigma)) for _ in range(d)]
        if shift:
            s = [x + shift[j] for j, x in enumerate(s)]
        if flip:
            s = [-x if x < 0 and rng.random() < flip else x for x in s]
        rows.append(s)
    return rows


def _sampler_checks(acc, asked):
    from pq_verify.fndsa_stats import analyse
    return {name: (ok, z, detail) for name, ok, z, detail in analyse(acc, asked)}


def test_sampler_statistics_pass_an_exact_gaussian():
    res = _sampler_checks(_sampler_acc(_gaussian_rows(2026, 400)), 400)
    assert set(res) == {"valid", "centred", "scale", "symmetric", "covariance", "shape",
                        "logratio", "integer"}
    assert all(ok for ok, _z, _d in res.values()), res
    assert "400 of 400" in res["valid"][2]
    assert "s1: chi-square" in res["shape"][2] and "(24 bins)" in res["shape"][2]


def test_sampler_statistics_catch_drift_scale_and_asymmetry():
    """Each planted departure fails its own test by a wide margin and, where
    it leaves the others alone, only that test."""
    from pq_verify.fndsa_stats import THRESHOLD
    d = 1024
    drift = [10 if j % 2 else -10 for j in range(d)]       # centred off; sign balance kept
    res = _sampler_checks(_sampler_acc(_gaussian_rows(7, 400, shift=drift)), 400)
    assert not res["centred"][0] and res["centred"][1] > 4 * THRESHOLD
    assert res["scale"][0] and res["symmetric"][0]
    assert res["covariance"][0]                 # centred: an offset is not a shape
    assert res["shape"][0]
    res = _sampler_checks(_sampler_acc(_gaussian_rows(8, 400, scale=0.96)), 400)
    assert not res["scale"][0] and res["scale"][1] < -4 * THRESHOLD
    assert res["centred"][0] and res["symmetric"][0]
    assert res["covariance"][0]                 # normalised: a scale is not a shape
    assert res["shape"][0]                      # nor to the shape test: sigma is fitted
    res = _sampler_checks(_sampler_acc(_gaussian_rows(9, 400, flip=0.1)), 400)
    assert not res["symmetric"][0] and res["symmetric"][1] > 4 * THRESHOLD
    assert res["shape"][0]                      # |x|: a sign is not a shape


def test_sampler_statistics_catch_a_covariance_of_the_wrong_shape():
    """s2 that carries 8% of s1: each point of the FFT then has a covariance
    off the identity, with the centre, the scale and the signs as they
    were. Only the covariance test sees it."""
    from pq_verify.fndsa_stats import THRESHOLD
    rows = [s[:512] + [b + round(0.08 * a) for a, b in zip(s[:512], s[512:])]
            for s in _gaussian_rows(10, 400)]
    res = _sampler_checks(_sampler_acc(rows), 400)
    assert not res["covariance"][0] and res["covariance"][1] > 2 * THRESHOLD, res["covariance"]
    assert res["centred"][0] and res["scale"][0] and res["symmetric"][0]
    assert res["shape"][0]          # s2 is still Gaussian, of a slightly larger variance


def test_sampler_shape_catches_a_signer_that_redraws_on_a_bound():
    """A signer that redraws whenever some |s2| exceeds 547 (3.3 sigma, where
    the format allows 2047): a third of its signatures are drawn again, and
    those it keeps lie inside the norm bound, centred, symmetric and
    spherical, with a variance 0.3% low -- within the scale test's noise
    at 400 signatures. The tail of |s2| is gone, and only the shape test
    sees it, pointing there."""
    import random
    from pq_verify.fndsa_stats import SIGMA, THRESHOLD
    rng = random.Random(11)
    sigma, rows = SIGMA[9], []
    while len(rows) < 400:
        s = [round(rng.gauss(0, sigma)) for _ in range(1024)]
        if max(abs(x) for x in s[512:]) <= 547:
            rows.append(s)
    res = _sampler_checks(_sampler_acc(rows), 400)
    assert not res["shape"][0] and res["shape"][1] > 1.5 * THRESHOLD, res["shape"]
    assert all(res[k][0] for k in ("valid", "centred", "scale", "symmetric", "covariance")), res
    import re
    m = re.search(r"furthest from it: \d+ <= \|s2\| < \d+ \(([\d.]+) to [\d.]+ sigma\), "
                  r"([\d,]+) where ([\d,.]+) were expected", res["shape"][2])
    assert m, res["shape"][2]           # a bin of |s2|, in the tail, short of its share
    assert float(m[1]) >= 3.0 and int(m[2].replace(",", "")) < float(m[3].replace(",", ""))


def test_sampler_shape_catches_a_distribution_of_the_wrong_shape():
    """Laplace coefficients of the right variance: centred, symmetric,
    spherical and of the right scale, so every other test passes; the shape
    test fails by more than a hundred standard deviations."""
    import random
    from pq_verify.fndsa_stats import SIGMA, THRESHOLD
    rng = random.Random(12)
    b = SIGMA[9] / 2 ** 0.5             # Var(b (E1 - E2)) = 2 b^2 = sigma^2
    rows = [[round(b * (rng.expovariate(1) - rng.expovariate(1))) for _ in range(1024)]
            for _ in range(400)]
    res = _sampler_checks(_sampler_acc(rows), 400)
    assert not res["shape"][0] and res["shape"][1] > 15 * THRESHOLD, res["shape"]
    assert all(res[k][0] for k in ("valid", "centred", "scale", "symmetric", "covariance")), res


def test_sampler_shape_bins_and_its_normal_score():
    """The bins: as many of equal probability as SHAPE_BINS, the top one
    halved while each half keeps SHAPE_TAIL expected draws (less part of one
    where an edge rounds to an integer), edges strictly
    increasing, probabilities summing to 1; a tiny sigma gets fewer bins,
    not an error. Wilson and Hilferty's score sits within 0.06 below the
    exact normal score at 6, on the safe side: at the chi-square's exact
    upper 9.87e-10 point (computed with mpmath) it gives 5.94 to 5.96."""
    import math
    from pq_verify.fndsa_stats import (SHAPE_BINS, SHAPE_TAIL, SIGMA, shape_bins,
                                       wilson_hilferty)
    for logn, total, halvings in ((9, 512_000, 9), (10, 1_024_000, 10), (9, 51_200, 6)):
        edges, probs = shape_bins(SIGMA[logn], total)
        assert len(probs) == SHAPE_BINS + halvings, (logn, total)
        assert all(a < b for a, b in zip(edges, edges[1:]))
        assert abs(math.fsum(probs) - 1) < 1e-12
        assert all(abs(p - 1 / SHAPE_BINS) < 0.006 for p in probs[:SHAPE_BINS - 1])
        assert SHAPE_TAIL - 1 < total * probs[-1] < 2 * SHAPE_TAIL     # integer edges
    edges, probs = shape_bins(0.6, 10_000)
    assert 2 <= len(probs) < SHAPE_BINS and abs(math.fsum(probs) - 1) < 1e-12
    for df, exact in ((40, 118.721767139), (48, 131.723796677), (50, 134.909994992),
                      (64, 156.641331877)):
        assert 5.93 < wilson_hilferty(exact, df) < 6.0, df
    assert abs(wilson_hilferty(48, 48) - (2 / (9 * 48)) ** 0.5) < 1e-12   # its mean: ~0


def test_fndsa_zmul_is_exact_on_both_paths():
    """_zmul packs 64-bit slots with struct while every coefficient of the
    product is below 2^62, and otherwise takes the general packing: both
    must equal the schoolbook product, at the boundary and past it."""
    import random
    from pq_verify.fndsa_audit import _zmul, _zmul_school, _zmul_wide
    rng = random.Random(2026)
    for trial in range(400):
        n = rng.choice([1, 2, 3, 8, 32, 64])
        kind = trial % 5
        if kind == 0:                       # a signature's s2 against h
            a = [rng.randint(-2047, 2047) for _ in range(n)]
            b = [rng.randrange(12289) for _ in range(n)]
        elif kind == 1:                     # at 2^62, the fast path's edge
            lim = int(((1 << 62) // n) ** 0.5) - 1
            a = [rng.choice([-lim, lim]) for _ in range(n)]
            b = [rng.choice([-lim, lim]) for _ in range(n)]
        elif kind == 2:                     # past it: the general packing
            a = [rng.randint(-(1 << 80), 1 << 80) for _ in range(n)]
            b = [rng.randint(-9, 9) for _ in range(n)]
        elif kind == 3:                     # a coefficient too wide for a slot
            a = [rng.randint(-3, 3) for _ in range(n)]
            a[0] = (1 << 63) + 5
            b = [0] * n
        else:
            a = [0] * n
            b = [rng.randint(-5, 5) for _ in range(n)]
        want = _zmul_school(a, b)
        assert _zmul(a, b) == want and _zmul_wide(a, b) == want, (n, kind)
    a = [rng.randint(-2047, 2047) for _ in range(512)]
    b = [rng.randrange(12289) for _ in range(512)]
    assert _zmul(a, b) == _zmul_wide(a, b)


def test_sampler_collect_recomputes_s1_and_refuses_what_does_not_verify(monkeypatch):
    """collect() on pinned FN-DSA-512 signatures: a signer that returns one
    valid signature over and over is valid and wildly off-centre (a
    deterministic sampler); one whose signatures do not belong to the
    message, raise, or carry the wrong header, is invalid."""
    from pq_verify import fndsa as F, fndsa_stats as St
    pk, msg, sig = next((pk, m, b) for _n, _l, kind, pk, m, b in F.load_vectors()
                        if kind == "sig" and pk[0] == 0x09)

    class Signer:
        def __init__(self, answer):
            self.answer, self.calls = answer, 0

        def sign(self, sk, m):
            self.calls += 1
            out = self.answer(self.calls)
            if isinstance(out, Exception):
                raise out
            return out

    monkeypatch.setattr(St, "_message", lambda i: msg)
    acc = St.collect(Signer(lambda i: sig), pk, b"", 120)
    res = _sampler_checks(acc, 120)
    assert res["valid"][0] and acc["count"] == 120 and acc["largest_norm"] > 0
    assert not res["centred"][0] and res["centred"][1] > 1000
    assert not res["covariance"][0] and "nothing varies" in res["covariance"][2]
    assert not res["shape"][0]          # one signature's histogram, 120 times over
    monkeypatch.setattr(St, "_message", lambda i: b"another message " + bytes([i % 256]))
    answers = {1: RuntimeError("signing returned an error"), 2: b"\x31" + sig[1:]}
    acc = St.collect(Signer(lambda i: answers.get(i, sig)), pk, b"", 5)
    res = _sampler_checks(acc, 5)
    assert acc["count"] == 0 and acc["invalid"] == 5
    assert not res["valid"][0] and "signing returned an error" in res["valid"][2]
    assert all(not res[k][0] and "too few" in res[k][2]
               for k in ("centred", "scale", "symmetric", "covariance", "shape"))


def test_fndsa_audit_sampler_stage_is_not_applicable_without_a_signer(tmp_path):
    so = _fndsa_shim(tmp_path)
    r = _fndsa_audit(so)
    assert "sampler" not in r["detail"]
    assert r["not_applicable"]["sampler"] == [8, "no keypair and signing entry points"]
    r = _fndsa_audit(so, signatures=0)
    assert r["not_applicable"]["sampler"] == [8, "not asked (--fndsa-signatures 0)"]
    assert r["sampler"]["signatures_asked"] == 0


def test_fndsa_cli_sampler_options(tmp_path):
    code, out = _cli("--fndsa-signatures", "1000", "--fndsa")
    assert code == 2 and "--audit-fndsa" in out
    so = _fndsa_shim(tmp_path)
    _IN_PROCESS_SHIMS.add(so)
    for bad in ("50", "-1", "100001"):
        code, out = _cli("--audit-fndsa", so, "FN-DSA-512", "--fndsa-signatures", bad)
        assert code == 2 and "between 100 and 100000" in out
    code, out = _cli("--audit-fndsa", so, "FN-DSA-512", "--fndsa-signatures", "0")
    assert code == 0 and "not asked (--fndsa-signatures 0)" in out
    code, out = _cli("--fndsa-alpha", "0.001", "--fndsa")
    assert code == 2 and "--audit-fndsa" in out
    for bad in ("0", "1", "-0.001", "1.5", "nan", "inf"):
        code, out = _cli("--audit-fndsa", so, "FN-DSA-512", "--fndsa-alpha", bad)
        assert code == 2 and "strictly between 0 and 1" in out, bad


def test_fndsa_cli_alpha_reaches_the_sampler_stage(tmp_path, monkeypatch):
    """--fndsa-alpha is handed to the sampler stage and named on its report
    line; without it the stage keeps its 6-standard-deviation limits. The
    shim cannot sign, so the stage is stood in for, as in the next test."""
    from pq_verify import fndsa_stats
    seen = []

    def stand_in(v, tally, signatures=fndsa_stats.SIGNATURES, alpha=None):
        seen.append(alpha)
        for name in fndsa_stats.CHECKS:
            tally.rec("sampler", True, f"{name}: stand-in", "")
        return {"signatures_asked": signatures, "signatures": signatures,
                "threshold": fndsa_stats.THRESHOLD, "alpha": alpha,
                "checks": {k: {"ok": True, "z": None if k == "valid" else 0.5, "detail": ""}
                           for k in fndsa_stats.CHECKS}}

    so = _fndsa_shim(tmp_path)
    _IN_PROCESS_SHIMS.add(so)
    monkeypatch.setattr(fndsa_stats, "run", stand_in)
    code, out = _cli("--audit-fndsa", so, "FN-DSA-512", "--fndsa-alpha", "0.001")
    assert code == 0 and seen == [0.001]
    assert "integer z = +0.50 (family-wise alpha 0.001)" in out
    code, out = _cli("--audit-fndsa", so, "FN-DSA-512")
    assert code == 0 and seen == [0.001, None]
    assert "integer z = +0.50 (limit 6)" in out


def test_fndsa_report_prints_the_sampler_z_scores(tmp_path, monkeypatch):
    # The shim cannot sign, so the stage's result is stood in for: this tests
    # the report line alone (the vendor-audits job runs the stage on PQClean).
    from pq_verify import fndsa_stats
    from pq_verify.fndsa_audit import pqverify_audit_fndsa

    def stand_in(v, tally, signatures=fndsa_stats.SIGNATURES, alpha=None):
        zs = {"valid": None, "centred": -0.09, "scale": 0.51, "symmetric": 1.96,
              "covariance": 0.77, "shape": -0.42, "logratio": 0.35, "integer": -1.20}
        for name in fndsa_stats.CHECKS:
            tally.rec("sampler", True, f"{name}: stand-in", "")
        return {"signatures_asked": signatures, "signatures": signatures,
                "threshold": fndsa_stats.THRESHOLD, "alpha": alpha,
                "checks": {k: {"ok": True, "z": z, "detail": ""} for k, z in zs.items()}}

    def report(so, **kw):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            r = pqverify_audit_fndsa(so, "FN-DSA-512", verbose=True, **kw)
        return r, buf.getvalue()

    so = _fndsa_shim(tmp_path)
    monkeypatch.setattr(fndsa_stats, "run", stand_in)
    r, out = report(so)
    assert r["detail"]["sampler"] == (8, 8)
    assert ("sampler: 1000 signatures under one key; centred z = -0.09, "
            "scale z = +0.51, symmetric z = +1.96, covariance z = +0.77, "
            "shape z = -0.42, logratio z = +0.35, integer z = -1.20 (limit 6)") in out
    r, out = report(so, sampler_alpha=1e-3)     # the family-wise limits reach the stage
    assert r["sampler"]["alpha"] == 1e-3
    assert "integer z = -1.20 (family-wise alpha 0.001)" in out
    monkeypatch.undo()
    r, out = report(so)                 # the stage did not run: no such line
    assert "sampler" not in r["detail"] and "under one key;" not in out


# ----------------------------------------------------------------------
# --audit-slhdsa: a third-party SLH-DSA library (FIPS 205). The shim in
# tests/data/slhdsa_shim.c has slhdsa-c's API and answers from NIST's own
# expected results, keyed by its inputs; each fault below plants one bug.
# The real slhdsa-c, with its mutants, is the vendor-audits CI job's.
# ----------------------------------------------------------------------

_SLHDSA_KEEP = []          # ctypes callbacks must outlive the library calls
_SLHDSA_128F = {"keyGen": (10, 10), "keyGenRBG": (10, 10), "sigGenInternal": (14, 14),
                "sigGenPure": (14, 14), "sigGenPreHash": (24, 24), "sigVerInternal": (14, 14),
                "sigVerPure": (14, 14), "sigVerPreHash": (14, 14), "preHashVerify": (12, 12),
                "contextLength": (7, 7), "unknownPreHash": (8, 8), "rbgFailure": (1, 1),
                "sizes": (3, 3)}


def _slhdsa_oracle(tmp_path, flags=(), accept_all=False, ignore_addrnd=False,
                   sign_long_ctx=False, verify_long_ctx=None, sign_unknown_ph=False,
                   verify_unknown_ph=None, ignore_rbg_failure=False, draws=(48,),
                   verify_hash_as=None, shim="slhdsa_shim.c"):
    """The shim, answering NIST's inputs with NIST's answers. Any other input
    gets a stand-in signature, a hash of the public key and of M' as FIPS 205
    builds it, so a signature the audit makes for its edge cases verifies
    where it belongs and nowhere else; and liboqs's keypair, given any other
    seeds, a key pair with a hash of them as its root. The keyword arguments
    plant faults:
    verify_long_ctx is how a verifier without the length check reads a
    256-byte context ("drop" ignores it, "truncate" writes 256 as the byte 0,
    "no-context" reads it as slhdsa-c's internal marker), verify_unknown_ph
    what it does with an unknown hash name ("SHA2-256" uses that instead,
    "no-hash" leaves out the OID and digest, "empty" leaves M' empty). shim
    picks the C side: slhdsa-c's API, or liboqs's (slhdsa_oqs_shim.c).
    verify_hash_as=(a, b) verifies hash a's signatures as hash b."""
    import ctypes as C, hashlib, shutil, subprocess
    from pq_verify.slhdsa_audit import load_cases, _interface
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    root = pathlib.Path(__file__).resolve().parent.parent
    so = tmp_path / f"libslhdsashim{len(list(tmp_path.glob('*.so')))}.so"
    subprocess.run(["gcc", "-O1", "-fPIC", "-shared", "-o", str(so), *flags,
                    str(root / "tests" / "data" / shim)],
                   check=True, capture_output=True)
    lib = C.CDLL(str(so))
    PS, N, SIG = "SLH-DSA-SHA2-128f", 16, 17088
    h, I = bytes.fromhex, {"Internal": 0, "Pure": 1, "PreHash": 2}
    # FIPS 205's twelve, in the order of their OIDs' last byte, 1 to 12
    approved = ("SHA2-256", "SHA2-384", "SHA2-512", "SHA2-224", "SHA2-512/224", "SHA2-512/256",
                "SHA3-224", "SHA3-256", "SHA3-384", "SHA3-512", "SHAKE-128", "SHAKE-256")
    keys = {(h(t["skSeed"]), h(t["skPrf"]), h(t["pkSeed"])): (h(r["sk"]), h(r["pk"]))
            for _g, t, r in load_cases("keyGen", PS)}
    sigs, verdicts = {}, {}
    for g, t, r in load_cases("sigGen", PS):
        i = I[_interface(g)]
        rnd = None if g.get("deterministic") else h(t["additionalRandomness"])
        sigs[(i, h(t["sk"]), h(t["message"]), h(t.get("context", "")),
              t.get("hashAlg") if i == 2 else None, rnd)] = h(r["signature"])
    for g, t, r in load_cases("sigVer", PS):
        i = I[_interface(g)]
        verdicts[(i, h(t["pk"]), h(t["message"]), h(t.get("context", "")),
                  t.get("hashAlg") if i == 2 else None, h(t["signature"]))] = r["testPassed"]
    U8, SZ = C.POINTER(C.c_uint8), C.c_size_t
    RBG = C.CFUNCTYPE(C.c_int, U8, SZ)
    at = lambda p, n: C.string_at(p, n) if n else b""  # noqa: E731

    def mprime(i, m, ctx, ph, verifying):
        """M' (FIPS 205 Algorithms 22-25), with the planted faults; None: refused."""
        if i == 0:
            return m
        if len(ctx) > 255:
            mode = verify_long_ctx if verifying else ("truncate" if sign_long_ctx else None)
            if mode is None or (mode == "no-context" and i == 2):
                return None
            if mode == "no-context":
                return m
            if mode == "drop":
                ctx = b""
        head = bytes([i - 1, len(ctx) & 0xFF]) + ctx
        if i == 1:
            return head + m
        if ph not in approved:
            mode = verify_unknown_ph if verifying else ("no-hash" if sign_unknown_ph else None)
            if mode is None:
                return None
            if mode == "empty":
                return b""
            if mode == "no-hash":
                return head
            ph = "SHA2-256"
        name = ph.replace("SHA2-", "sha").replace("-", "_").replace("/", "_").lower()
        digest = hashlib.new(name, m).digest(*{"SHAKE-128": (32,), "SHAKE-256": (64,)}.get(ph, ()))
        return head + h("06096086480165030402") + bytes([approved.index(ph) + 1]) + digest

    def stand_in(pk, mp):
        d = hashlib.sha256(b"pqvtest" + pk + mp).digest()
        return (d * (SIG // len(d) + 1))[:SIG]

    def give(sk, pk, key):
        C.memmove(sk, key[0], 4 * N)
        C.memmove(pk, key[1], 2 * N)
        return 0

    @C.CFUNCTYPE(C.c_int, U8, U8, U8, U8, U8)
    def kg(sk, pk, a, b, c):
        seeds = at(a, N), at(b, N), at(c, N)
        root = hashlib.sha256(b"".join(seeds)).digest()[:N]
        return give(sk, pk, keys.get(seeds) or (b"".join(seeds) + root, seeds[2] + root))

    @C.CFUNCTYPE(C.c_int, U8, U8, RBG)
    def kgr(sk, pk, rbg):
        seeds, off = (C.c_uint8 * max(48, sum(draws)))(), 0
        for n in draws:
            if rbg(C.cast(C.addressof(seeds) + off, U8), n) != 0 and not ignore_rbg_failure:
                return -1
            off += n
        key = keys.get((bytes(seeds[:N]), bytes(seeds[N:2 * N]), bytes(seeds[2 * N:3 * N])))
        return (0 if ignore_rbg_failure else -1) if key is None else give(sk, pk, key)

    @C.CFUNCTYPE(SZ, C.c_int, U8, U8, SZ, U8, SZ, C.c_char_p, U8, U8)
    def sign(i, sig, m, ml, ctx, cl, ph, sk, addrnd):
        ph = ph.decode() if ph else None
        msg, context, key = at(m, ml), at(ctx, cl), at(sk, 4 * N)
        rnd = None if (ignore_addrnd or not addrnd) else at(addrnd, N)
        if rnd == key[2 * N:3 * N]:
            rnd = None              # addrnd = PK.seed is FIPS 205's deterministic variant
        out = sigs.get((i, key, msg, context, ph, rnd))
        if out is None:
            mp = mprime(i, msg, context, ph, False)
            if mp is None:
                return 0
            out = stand_in(key[2 * N:], mp)       # sk ends with PK.seed || PK.root
        C.memmove(sig, out, SIG)
        return SIG

    @C.CFUNCTYPE(C.c_int, C.c_int, U8, SZ, U8, SZ, U8, SZ, C.c_char_p, U8)
    def ver(i, m, ml, sig, sl, ctx, cl, ph, pk):
        if accept_all:
            return 1
        if sl != SIG:
            return 0
        ph = ph.decode() if ph else None
        if verify_hash_as and ph == verify_hash_as[0]:
            ph = verify_hash_as[1]
        args = (i, at(pk, 2 * N), at(m, ml), at(ctx, cl), ph, at(sig, sl))
        if args in verdicts:
            return int(bool(verdicts[args]))
        mp = mprime(i, args[2], args[3], ph, True)
        return int(mp is not None and args[5] == stand_in(args[1], mp))
    lib.pqvtest_slhdsa_register(kg, kgr, sign, ver)
    _SLHDSA_KEEP.extend([lib, kg, kgr, sign, ver])
    return str(so)


def _slhdsa_audit(so, **kw):
    from pq_verify.slhdsa_audit import pqverify_audit_slhdsa
    with contextlib.redirect_stdout(io.StringIO()):
        return pqverify_audit_slhdsa(so, "SLH-DSA-SHA2-128f", verbose=False, **kw)


def test_an_slhdsa_library_that_writes_past_its_secret_key_is_not_verified(tmp_path):
    """NIST's answers throughout, and a byte written past the 64-byte secret
    key on seeded key generation. The audit used to leave 64 spare bytes after
    each buffer and never look at them; the guard bytes are looked at."""
    from pq_verify.report import to_json_slhdsa_audit
    r = _slhdsa_audit(_slhdsa_oracle(tmp_path, flags=("-DPQVTEST_OVERFLOW_SK",)))
    others = {k: v for k, v in r["detail"].items() if k != "bounds"}
    assert others == _SLHDSA_128F                 # every NIST answer still right
    assert r["detail"]["bounds"] == (0, 1) and r["verified"] is False
    o = r["bounds"]["outside"][0]
    assert (o["function"], o["argument"], o["bytes"], o["where"]) == \
        ("keypair_seed", 1, 64, "after the end")
    doc = to_json_slhdsa_audit(r, param_set="SLH-DSA-SHA2-128f")
    assert doc["status"] == "FINDINGS PRESENT"
    assert any("wrote outside a buffer" in f for f in doc["findings"])


def test_slhdsa_audit_a_library_giving_nists_answers_verifies(tmp_path):
    r = _slhdsa_audit(_slhdsa_oracle(tmp_path))
    assert r["verified"], r["failures"]
    assert r["detail"] == _SLHDSA_128F and r["not_applicable_total"] == 0
    assert (r["via"]["sigGenPure"], r["via"]["sigGenPreHash"]) == ("slh_sign", "hash_slh_sign")


@pytest.mark.parametrize("fault, stages, failed", [
    ({"accept_all": True},
     {"sigVerInternal", "sigVerPure", "sigVerPreHash", "contextLength", "unknownPreHash"}, None),
    ({"ignore_addrnd": True}, {"sigGenInternal", "sigGenPure", "sigGenPreHash"}, None),
    ({"sign_long_ctx": True}, {"contextLength"}, 2),        # pure and pre-hash signing
    # Each way a verifier can lose the length check is caught by the signature
    # made for it: the context ignored; 256 written as one byte; 256 read as
    # "no context", which only the internal signature shows.
    ({"verify_long_ctx": "drop"}, {"contextLength"}, 2),
    ({"verify_long_ctx": "truncate"}, {"contextLength"}, 2),
    ({"verify_long_ctx": "no-context"}, {"contextLength"}, 1),
    # And each thing a verifier can do with a hash name it does not know.
    ({"sign_unknown_ph": True}, {"unknownPreHash"}, 2),
    ({"verify_unknown_ph": "SHA2-256"}, {"unknownPreHash"}, 2),
    ({"verify_unknown_ph": "no-hash"}, {"unknownPreHash"}, 2),
    ({"verify_unknown_ph": "empty"}, {"unknownPreHash"}, 2),
    ({"ignore_rbg_failure": True}, {"rbgFailure"}, 1),
    ({"draws": (48, 16)}, {"keyGenRBG"}, 10),         # FIPS 205 draws 3n bytes
    ({"draws": (16, 16)}, {"keyGenRBG"}, 10),
    # NIST holds no valid SHA3-512 pre-hash signature for SLH-DSA-SHA2-128f to
    # verify: only the round trip sees a verifier hashing it as SHA3-384.
    ({"verify_hash_as": ("SHA3-512", "SHA3-384")}, {"preHashVerify"}, 1),
])
def test_slhdsa_audit_catches_each_planted_fault(tmp_path, fault, stages, failed):
    r = _slhdsa_audit(_slhdsa_oracle(tmp_path, **fault))
    assert {s for s, (p, t) in r["detail"].items() if p < t} == stages
    assert failed is None or sum(t - p for p, t in r["detail"].values()) == failed
    assert not r["verified"]


def test_slhdsa_audit_takes_the_seeds_however_the_draws_are_split(tmp_path):
    """FIPS 205 Algorithm 21 draws SK.seed, SK.prf and PK.seed as three values;
    slhdsa-c draws all 3n bytes at once. Either is the same stream."""
    for draws in ((16, 16, 16), (24, 24)):
        r = _slhdsa_audit(_slhdsa_oracle(tmp_path, draws=draws))
        assert r["verified"] and r["detail"]["keyGenRBG"] == (10, 10), draws


def test_slhdsa_audit_counts_a_missing_interface_as_not_applicable(tmp_path):
    from pq_verify.report import to_json_slhdsa_audit
    r = _slhdsa_audit(_slhdsa_oracle(tmp_path, flags=("-DPQVTEST_NO_PREHASH",)))
    assert "sigGenPreHash" not in r["detail"] and "sigVerPreHash" not in r["detail"]
    assert r["not_applicable"]["sigGenPreHash"][0] == 24
    assert r["not_applicable"]["sigVerPreHash"][0] == 14
    assert r["detail"]["contextLength"] == (4, 4) and "unknownPreHash" not in r["detail"]
    assert r["not_applicable"]["contextLength"][0] == 3       # pre-hash: sign, verify twice
    assert r["not_applicable"]["unknownPreHash"][0] == 8
    assert r["not_applicable"]["preHashVerify"][0] == 12 and "preHashVerify" not in r["detail"]
    doc = to_json_slhdsa_audit(r, param_set="SLH-DSA-SHA2-128f")
    assert doc["verified"] and not doc["scope"]["complete"]   # what ran passed; not all ran


_SLHDSA_OQS_128F = {"keyGenRBG": (22, 22), "sigGenInternal": (14, 14), "sigGenPure": (14, 14),
                    "sigGenPreHash": (24, 24), "sigVerInternal": (14, 14), "sigVerPure": (14, 14),
                    "sigVerPreHash": (14, 14), "preHashVerify": (12, 12),
                    "contextLength": (7, 7), "sizes": (39, 39)}


def test_slhdsa_audit_through_liboqs_public_api(tmp_path):
    """liboqs's API: every NIST case through its own algorithm's entry points,
    randomness through its RNG hook, sizes through OQS_SIG_new, and what the
    API cannot express counted, with the reason."""
    import ctypes
    so = _slhdsa_oracle(tmp_path, shim="slhdsa_oqs_shim.c")
    r = _slhdsa_audit(so)
    assert r["abi"] == "oqs" and r["verified"], r["failures"][:3]
    assert r["detail"] == _SLHDSA_OQS_128F
    assert {k: c for k, (c, _why) in r["not_applicable"].items()} == {
        "keyGen": 10, "unknownPreHash": 8, "rbgFailure": 1}
    assert "seeded" in r["not_applicable"]["keyGen"][1]
    assert r["via"]["sigGenPure"] == ("OQS_SIG_slh_dsa_pure_sha2_128f_sign / "
                                      "OQS_SIG_slh_dsa_pure_sha2_128f_sign_with_ctx_str")
    assert r["via"]["sigGenInternal"] == "slh_sign_internal"
    assert ctypes.CDLL(so).pqvtest_rng_is_custom() == 0      # liboqs's RNG handed back


@pytest.mark.parametrize("flag, stages, failed", [
    ("-DPQVTEST_DROP_CTX", {"sigGenPure", "contextLength"}, 13),
    # The plain entry point signs NIST's empty-context cases, and the
    # refusal tests' own signatures: both fail, and only those.
    ("-DPQVTEST_PLAIN_CTX", {"sigGenPure", "contextLength"}, 4),
    ("-DPQVTEST_SHORT_ADDRND", {"sigGenPure"}, 12),
    # Signing and verifying alike with the wrong hash: NIST's two SHA2-384
    # signing cases catch it, and so does its one valid SHA2-384 verification
    # case for this set (c719d09; the vectors pinned before held none).
    ("-DPQVTEST_WRONG_HASH", {"sigGenPreHash", "sigVerPreHash"}, 3),
    # Verifying alone with the wrong hash: the audit's own pre-hash round trip
    # catches it, and so does that valid verification case.
    ("-DPQVTEST_VERIFY_WRONG_HASH", {"preHashVerify", "sigVerPreHash"}, 2),
    ("-DPQVTEST_NO_KEYPAIR_RNG", {"keyGenRBG"}, 22),
    ("-DPQVTEST_BAD_SIGLEN", {"sizes"}, 1),
    ("-DPQVTEST_VERIFY_DROP_CTX", {"sigVerPure", "contextLength"}, None),
])
def test_slhdsa_audit_catches_each_liboqs_wrapper_fault(tmp_path, flag, stages, failed):
    r = _slhdsa_audit(_slhdsa_oracle(tmp_path, flags=(flag,), shim="slhdsa_oqs_shim.c"))
    assert r["abi"] == "oqs"
    assert {s for s, (p, t) in r["detail"].items() if p < t} == stages
    assert failed is None or sum(t - p for p, t in r["detail"].values()) == failed
    assert not r["verified"]


def test_slhdsa_audit_names_the_short_draw(tmp_path):
    r = _slhdsa_audit(_slhdsa_oracle(tmp_path, flags=("-DPQVTEST_SHORT_ADDRND",),
                                     shim="slhdsa_oqs_shim.c"))
    assert "drew 15 random bytes" in r["failures"][0]["detail"]


def test_slhdsa_audit_never_guesses_between_two_signers(tmp_path):
    so = _slhdsa_oracle(tmp_path, flags=("-DPQVTEST_TWO_SIGNERS",))
    assert _slhdsa_audit(so) is None
    r = _slhdsa_audit(so, symbols={"sign": "slh_sign"})
    assert r["verified"] and r["detail"] == _SLHDSA_128F


def test_slhdsa_audit_roles_and_parameter_objects():
    from pq_verify.slhdsa_audit import SETS, param_symbol, resolve_symbols
    found, ambiguous = resolve_symbols(["slh_sign", "hash_slh_sign", "slh_verify",
                                        "hash_slh_verify", "slh_sign_internal",
                                        "slh_keygen", "slh_keygen_internal"])
    assert (found["sign"], found["sign_prehash"]) == ("slh_sign", "hash_slh_sign")
    assert (found["verify"], found["verify_prehash"]) == ("slh_verify", "hash_slh_verify")
    assert (found["keypair"], found["keypair_seed"]) == ("slh_keygen", "slh_keygen_internal")
    assert not ambiguous
    assert param_symbol("SLH-DSA-SHAKE-256f") == "slh_dsa_shake_256f" and len(SETS) == 12


def test_slhdsa_audit_cli_inputs_and_report(tmp_path):
    from pq_verify.report import to_json_slhdsa_audit
    code, out = _cli("--slhdsa-symbol", "sign=x", "--fndsa")
    assert code == 2 and "--audit-slhdsa" in out
    so = tmp_path / "x.so"
    so.write_bytes(b"")
    code, out = _cli("--audit-slhdsa", str(so), "SLH-DSA-SHA2-129s")
    assert code == 2 and "unknown parameter set" in out
    code, out = _cli("--audit-slhdsa", str(so), "SLH-DSA-SHA2-128s", "--slhdsa-symbol", "teleport=x")
    assert code == 2 and "bad --slhdsa-symbol" in out
    doc = to_json_slhdsa_audit(None, param_set="SLH-DSA-SHA2-128s", reason="no entry point")
    assert doc["status"] == "CANNOT VERIFY" and doc["standard"] == "FIPS 205"
    assert doc["findings"] == ["cannot verify: no entry point"]


def test_slhdsa_vendor_rows_and_mutants_are_well_formed_and_published():
    import re
    from pq_verify.slhdsa_audit import SETS
    mod, root = _vendor_audit()
    rows = mod.load_slhdsa_table()
    assert {r["build"] for r in rows} == set(mod.SLHDSA_BUILDS)
    for row in rows:
        assert re.fullmatch(r"[0-9a-f]{40}", row["commit"]), row["library"]
        assert set(row["sets"]) <= set(SETS) and row["mutants"]
        for ps in row["sets"]:
            assert set(row["results"][ps]) <= set(mod.SLHDSA_STAGES), ps
        for m in row["mutants"]:
            assert m["set"] in row["sets"]
            assert m["fails"] and set(m["fails"]) <= set(row["results"][m["set"]]), m["name"]
    text = (root / "AUDITS.md").read_text()
    published = text.split(mod.SLHDSA_BEGIN, 1)[1].split(mod.SLHDSA_END, 1)[0].strip()
    assert published == mod.slhdsa_markdown(rows).strip(), (
        "AUDITS.md is out of date: paste the SLH-DSA table from "
        "`python3 tools/vendor_audit.py --markdown` between the vendor-audits-slhdsa markers")


# ----------------------------------------------------------------------
# --audit-harness: any implementation behind a Crucible-protocol harness
# (JSON lines over stdin/stdout). tests/data/crucible_ref_harness.py wraps
# kyber-py / dilithium-py and plants one fault per argument.
# ----------------------------------------------------------------------

def _ref_harness(fault=""):
    import sys
    root = pathlib.Path(__file__).resolve().parent.parent
    return [sys.executable, str(root / "tests" / "data" / "crucible_ref_harness.py")] + (
        [fault] if fault else [])


def _harness_audit(fault, ps, **kw):
    pytest.importorskip("kyber_py")
    pytest.importorskip("dilithium_py")
    from pq_verify.harness_audit import pqverify_audit_harness
    kw.setdefault("accumulated", 100)          # the 10 000-case run is CI's job
    with contextlib.redirect_stdout(io.StringIO()):
        return pqverify_audit_harness(_ref_harness(fault), ps, verbose=False, **kw)


def _failing(r):
    return {k for k, (p, t) in r["detail"].items() if p < t}


# ----------------------------------------------------------------------
# G8: an operating-system error in a harness audit's run, or in stopping
# the harness after it, is CANNOT VERIFY in a written report, exit 1 (the
# documented contract, and what a harness that dies already gives). It
# escaped as a traceback with no report, and in the cleanup it replaced the
# outcome. A stand-in harness and runner: no subprocess, no reference.
# ----------------------------------------------------------------------

class _StandInHarness:
    implementation = "stand-in"
    calls = 0
    close_raises = None

    def __init__(self, argv, timeout=None):
        pass

    def close(self):
        if _StandInHarness.close_raises:
            raise _StandInHarness.close_raises


def _harness_cli(tmp_path, monkeypatch, runner, close_raises=None):
    """--audit-harness through the CLI with the stand-ins: (exit, report, what
    it printed)."""
    import errno, json, sys
    from pq_verify import core, harness_audit
    # The summary lists all that this process skipped: other tests' checks too.
    monkeypatch.setitem(core.DEGRADED, "skipped_checks", [])
    monkeypatch.setattr(harness_audit, "Harness", _StandInHarness)
    monkeypatch.setattr(harness_audit, "run_kem", runner)
    monkeypatch.setattr(_StandInHarness, "close_raises", close_raises)
    out = tmp_path / "h.json"
    code, text = _cli("--audit-harness", sys.executable, "ML-KEM-512",
                      "--accumulated", "0", "--json", str(out))
    return code, json.loads(out.read_text()), text


def _passes(h, ps, load, **kw):
    return ({"keyGen": (2, 2), "encaps": (2, 2)}, {}, [], {},
            {"keyGen": "pass", "encaps": "pass"})


def _finds_a_fault(h, ps, load, **kw):
    return ({"keyGen": (2, 2), "encaps": (1, 2)}, {},
            [{"stage": "encaps", "case": "tcId 7", "detail": "wrong ciphertext"}], {},
            {"keyGen": "pass", "encaps": "fail"})


def _disk_full(h, ps, load, **kw):
    import errno
    raise OSError(errno.ENOSPC, "No space left on device")


def _harness_died(h, ps, load, **kw):
    from pq_verify.harness_audit import HarnessDied
    raise HarnessDied("the harness exited (status 3) during encaps")


_CANT_STOP = OSError(5, "Input/output error")


@pytest.mark.parametrize("runner, close_raises, status, why", [
    (_passes, _CANT_STOP, "CANNOT VERIFY",
     "cannot verify: the harness could not be stopped cleanly: [Errno 5] Input/output error"),
    (_disk_full, None, "CANNOT VERIFY",
     "cannot verify: the audit stopped on an operating-system error: "
     "[Errno 28] No space left on device"),
    (_harness_died, _CANT_STOP, "CANNOT VERIFY",
     "cannot verify: the harness exited (status 3) during encaps; the harness could not "
     "be stopped cleanly: [Errno 5] Input/output error"),
    (_finds_a_fault, _CANT_STOP, "FINDINGS PRESENT",
     "ML-KEM-512: stage encaps: 1/2; first: tcId 7: wrong ciphertext"),
], ids=["cleanup fails", "run fails", "died, then cleanup fails", "fault, then cleanup fails"])
def test_a_harness_audit_that_cannot_end_cleanly_still_reports(tmp_path, monkeypatch, runner,
                                                               close_raises, status, why):
    """CANNOT VERIFY, or the findings when there are any, in a written report,
    exit 1: what a harness that dies already gives. Each reason is kept, and
    the audit prints it, once."""
    code, doc, text = _harness_cli(tmp_path, monkeypatch, runner, close_raises)
    assert code == 1 and doc["status"] == status and doc["verified"] is False
    assert why in doc["findings"], doc["findings"]
    said = [ln for ln in text.splitlines() if "Errno" in ln]
    assert len(said) == 1 and said[0].startswith("  CANNOT VERIFY: "), text
    if close_raises:
        assert [n for n in doc["harness_notes"] if "could not be stopped cleanly" in n]


def test_a_harness_audit_s_cleanup_error_does_not_hide_a_pq_verify_defect(tmp_path,
                                                                          monkeypatch):
    """A defect in pq-verify (here a KeyError) still escapes, reported as
    one, never read as "not verified". The cleanup error raised in the
    finally block used to replace it."""
    def defect(h, ps, load, **kw):
        raise KeyError("a pq-verify defect")
    with pytest.raises(KeyError, match="a pq-verify defect"):
        _harness_cli(tmp_path, monkeypatch, defect, _CANT_STOP)
    with pytest.raises(KeyboardInterrupt):          # and an interrupt ends the run
        _harness_cli(tmp_path, monkeypatch, lambda *a, **k: (_ for _ in ()).throw(
            KeyboardInterrupt()), _CANT_STOP)


def test_a_harness_that_fails_to_start_and_to_stop_says_both():
    """The start's failure is the reason; an error stopping it is added, not
    put in its place."""
    import sys
    from pq_verify.harness_audit import Harness, HarnessDied

    class StartsBadly(Harness):
        def _before_handshake(self):
            raise HarnessDied("the worker did not reach its contained stage")

        def close(self):
            Harness.close(self)
            raise OSError(5, "Input/output error")
    with pytest.raises(HarnessDied) as exc:
        StartsBadly([sys.executable, "-c", "pass"], timeout=5)
    assert str(exc.value) == ("the worker did not reach its contained stage; and it could "
                              "not be stopped cleanly: [Errno 5] Input/output error")


def test_harness_audit_verifies_a_correct_kem():
    r = _harness_audit("", "ML-KEM-512")
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert {"keyGen", "encaps", "decaps", "ekCheck", "dkCheck", "edgeEk"} <= set(r["detail"])
    assert r["deterministic"] == {"keyGen": True, "encaps": True, "seed_form_dk": False}


def test_harness_audit_catches_a_missing_modulus_check():
    """FIPS 203 §7.2: the gap Crucible reported in PQClean and pq-crystals,
    and pq-verify's pinned audit records for PQClean."""
    r = _harness_audit("no-ek-check", "ML-KEM-512")
    assert r["status"] == "FINDINGS PRESENT"
    assert _failing(r) == {"ekCheck", "edgeEk"}


def test_seed_form_decapsulation_keys_are_checked_not_failed():
    """Go's crypto/mlkem keeps dk as d || z (FIPS 203 §7.1). keyGen checks ek
    byte-exact and dk == d || z; NIST's expanded-key decaps cases are not
    applicable rather than failed."""
    r = _harness_audit("seed-dk", "ML-KEM-768")
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["deterministic"]["seed_form_dk"] is True
    assert r["detail"]["keyGen"] == (25, 25)
    assert "decaps" not in r["detail"] and r["not_applicable"]["decaps"][0] == 10
    assert r["not_applicable"]["dkCheck"][0] == 10


def test_harness_that_ignores_the_seed_is_not_applicable_never_passed():
    r = _harness_audit("seedless", "ML-KEM-512")
    assert "keyGen" not in r["detail"]
    assert r["not_applicable"]["keyGen"][0] == 25 and "ignores" in r["not_applicable"]["keyGen"][1]
    assert r["not_applicable"]["edge"][0] > 0
    assert r["deterministic"]["keyGen"] is False


def test_harness_whose_sign_and_verify_disagree_cannot_verify():
    """Signing M (external) but verifying M' (internal): the harness rejects
    its own fresh signature, so none of its rejections can be scored."""
    r = _harness_audit("external-sign", "ML-DSA-44")
    assert r["status"] == "CANNOT VERIFY" and "own fresh signature" in r["reason"]


def test_harness_on_the_external_convention_is_detected_from_nist():
    """Crucible's CIRCL and liboqs harnesses sign M with an empty context,
    not the protocol's M'. pq-verify settles which against a NIST signature
    and routes only what that convention can carry."""
    from pq_verify import edge as EG
    r = _harness_audit("external", "ML-DSA-44")
    assert r["deterministic"]["message"] == "M, empty context"
    if ("dilithium-py", EG._reference_version("dilithium-py")) in EG.KNOWN_REFERENCE_DEFECTS:
        # the harness verifies with the installed dilithium-py: 1.4.0's hint defect
        assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"edge:sigVerify"}
    else:
        assert r["status"] == "VERIFIED", r["failures"][:3]
    assert "sigGenInternal" not in r["detail"] and r["not_applicable"]["sigGenInternal"][0] == 30
    assert r["detail"]["sigGenPure"][1] < 30             # empty-context cases only
    assert any("empty context" in n for n in r["harness_notes"])
    # no HashML-DSA message can be sent, so no pre-hash round trip either
    assert "preHashVerify" not in r["detail"]
    assert r["not_applicable"]["preHashVerify"][0] == 12
    assert "empty context" in r["not_applicable"]["preHashVerify"][1]


def test_harness_audit_catches_a_verifier_that_accepts_a_repeated_hint_index():
    """FIPS 204 Algorithm 21 requires each hint list to increase strictly;
    dilithium-py 1.4.0 took a repeated index, which makes a signature
    malleable. NIST's vectors never show it; Wycheproof's verify vectors do,
    through the harness as through a library."""
    r = _harness_audit("repeated-hint", "ML-DSA-44")
    assert r["status"] == "FINDINGS PRESENT"
    assert _failing(r) == {"edge:sigVerify"}
    p, t = r["detail"]["edge:sigVerify"]
    assert t - p == 1


def test_harness_audit_round_trips_every_pre_hash_function():
    """NIST's sigVer vectors hold a valid pre-hash signature for three of the
    twelve hash functions per set; through a harness, as through a library,
    each of the twelve is signed and must verify."""
    r = _harness_audit("", "ML-DSA-44", edge=False)
    assert r["status"] == "VERIFIED", r["failures"][:3]
    assert r["detail"]["preHashVerify"] == (12, 12)
    assert "preHashVerify" not in r["not_applicable"]


def test_harness_audit_catches_a_pre_hash_verifier_nists_vectors_pass():
    """Verification reads SHA3-512's OID as SHA2-512's; signing is right.
    NIST's ML-DSA-44 sigVer vectors hold no valid SHA3-512 signature, so
    they all pass; the SHA3-512 round trip does not."""
    r = _harness_audit("prehash-oid", "ML-DSA-44", edge=False)
    assert r["status"] == "FINDINGS PRESENT"
    assert _failing(r) == {"preHashVerify"}
    assert r["detail"]["preHashVerify"] == (11, 12)
    assert r["detail"]["sigVerPreHash"] == (15, 15)
    assert [f["case"] for f in r["failures"]] == ["pre-hash round trip with SHA3-512"]


def test_harness_that_reads_sigma_is_driven_correctly():
    """The README says "signature", the battery sends "sigma": both are sent."""
    r = _harness_audit("sigma-only", "ML-DSA-44", edge=False)
    assert r["status"] == "VERIFIED", r["failures"][:3]


@pytest.mark.parametrize("fault,why", [
    ("crash-after=30", "exited"),
    ("hang-after=30", "no answer"),
    ("lie-unsupported", "unsupported"),
])
def test_a_harness_that_dies_cannot_verify_and_never_scores_a_refusal(fault, why):
    r = _harness_audit(fault, "ML-KEM-512", timeout=3)
    assert r["status"] == "CANNOT VERIFY" and why in r["reason"]
    assert r["passed"] == r["total"] == 0


def test_harness_died_escapes_the_refusal_handlers():
    """edge.run_kem reads any Exception as the library refusing an input, so
    a dead harness must not be one."""
    from pq_verify.harness_audit import HarnessDied, Refused
    assert not issubclass(HarnessDied, Exception)
    assert issubclass(Refused, Exception)


def _corrupted_harness_audit(tmp_path, when, kind, ps="ML-KEM-512"):
    """An audit through tests/data/fuzz_harness.py: the reference harness with
    reply WHEN replaced as KIND says. Returns (result, the corruption made)."""
    import json, sys
    pytest.importorskip("kyber_py")
    pytest.importorskip("dilithium_py")
    from pq_verify.harness_audit import pqverify_audit_harness
    root = pathlib.Path(__file__).resolve().parent.parent
    log = tmp_path / f"{kind}.log"
    cmd = [sys.executable, str(root / "tests" / "data" / "fuzz_harness.py"),
           str(when), kind, "1", str(log)]
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_audit_harness(cmd, ps, verbose=False, accumulated=0, timeout=10)
    return r, (json.loads(log.read_text().splitlines()[0]) if log.exists() else None)


@pytest.mark.parametrize("kind", ["outputs-list", "outputs-string", "outputs-number",
                                  "deep-nesting"])
def test_a_malformed_reply_to_an_invalid_input_is_not_a_refusal(tmp_path, kind):
    """Found by tests/fuzz_readers.py. The edge cases read any ordinary
    exception from a backend as the library refusing the input, which for an
    invalid input is a pass. A reply whose outputs were not an object, or
    whose JSON was nested past the parser's depth, raised one (AttributeError,
    RecursionError) instead of ending the audit, so a harness answering an
    invalid encapsulation key that way audited VERIFIED 1488/1488. Any reply
    that breaks the protocol is CANNOT VERIFY."""
    r, hit = _corrupted_harness_audit(tmp_path, "bad-ek", kind)
    assert hit and hit["class"] == "protocol", hit
    assert r["status"] == "CANNOT VERIFY" and r["verified"] is False, r.get("reason")
    assert "ML_KEM_Encaps" in r["reason"]


@pytest.mark.parametrize("kind", ["garbage", "truncated", "not-object", "deep-nesting",
                                  "empty-line", "unsupported", "exit", "outputs-list",
                                  "outputs-string", "outputs-number", "value-type",
                                  "value-not-hex", "value-odd-length", "missing-output",
                                  "oversized"])
def test_every_reply_that_breaks_the_protocol_ends_the_audit(tmp_path, kind):
    """Four of these (outputs that are a list, a string or a number, and JSON
    nested too deep) escaped the audit as an AttributeError or a
    RecursionError, a traceback in place of a result. A reply over
    MAX_REPLY_BYTES is not buffered."""
    r, hit = _corrupted_harness_audit(tmp_path, 5, kind)
    assert hit and hit["reply"] == 5, hit
    assert r["status"] == "CANNOT VERIFY" and r["verified"] is False, r.get("reason")
    if kind == "oversized":
        assert "longer than" in r["reason"]


def test_a_handshake_whose_functions_are_not_a_list_is_refused(tmp_path):
    """Found by tests/fuzz_readers.py: 'functions': 5 raised TypeError out of
    the audit."""
    r, hit = _corrupted_harness_audit(tmp_path, 0, "functions-type")
    assert hit and hit["reply"] == 0
    assert r["status"] == "CANNOT VERIFY" and "handshake" in r["reason"]


def test_a_changed_answer_through_a_harness_is_a_finding_not_a_crash(tmp_path):
    """The other side of the protocol rule: a well-formed reply that accepts
    an invalid encapsulation key is the library's answer, scored as one."""
    r, hit = _corrupted_harness_audit(tmp_path, "bad-ek", "accept")
    assert hit and hit["class"] == "content"
    assert r["status"] == "FINDINGS PRESENT", r.get("reason")
    assert any("accepted" in f["detail"] for f in r["failures"]), r["failures"][:3]


def test_harness_audit_cli_gate_and_report(tmp_path):
    import json, shlex
    pytest.importorskip("kyber_py")
    cmd = shlex.join(_ref_harness("crash-after=5"))
    code, out = _cli("--audit-harness", cmd, "ML-KEM-512", "--json", str(tmp_path / "h.json"))
    assert code == 1, out
    doc = json.loads((tmp_path / "h.json").read_text())
    assert doc["schema"] == "pq-verify/harness-audit-result"
    assert doc["status"] == "CANNOT VERIFY" and doc["findings"][0].startswith("cannot verify")
    assert doc["artifact"]["harness_command"][-1] == "crash-after=5"
    assert doc["artifact"]["path"].endswith("crucible_ref_harness.py")
    code, out = _cli("--audit-harness", cmd, "ML-KEM-999")
    assert code == 2 and "unknown parameter set" in out


def test_harness_binding_skips_only_real_interpreters(tmp_path):
    from pq_verify.harness_audit import harness_executable
    for name in ("shim-harness", "javacrypto-harness", "envoy", "harness-go-stdlib"):
        f = tmp_path / name
        f.write_text("#!/bin/sh\n")
        assert harness_executable([str(f)]) == str(f), name
    script = tmp_path / "h.py"
    script.write_text("")
    import sys
    assert harness_executable([sys.executable, str(script)]) == str(script)


def _harness_tool():
    import importlib.util
    root = pathlib.Path(__file__).resolve().parent.parent
    spec = importlib.util.spec_from_file_location("harness_audit_tool",
                                                  root / "tools" / "harness_audit.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, root


def test_harness_rows_are_pinned_and_published():
    import re
    mod, root = _harness_tool()
    table = mod.load()
    assert re.fullmatch(r"[0-9a-f]{40}", table["crucible"]["commit"])
    for row in table["harnesses"]:
        assert mod.kind(row) in ("go", "java"), row["name"]
        assert row["results"], row["name"]
        for ps, r in row["results"].items():
            p = sum(v[0] for v in r["stages"].values())
            t = sum(v[1] for v in r["stages"].values())
            assert (r["status"] == "VERIFIED") == (p == t and t > 0), (row["name"], ps)
        if mod.kind(row) == "java":
            assert (root / row["harness"]).is_file(), row["harness"]
            for f in ("jar", "sources"):
                assert row[f]["url"].startswith("https://"), (row["name"], f)
                assert re.fullmatch(r"[0-9a-f]{64}", row[f]["sha256"]), (row["name"], f)
            assert re.fullmatch(r"[0-9A-F]{40}", row["signed_by"])
        for m in row.get("mutants", []):
            assert mod.kind(row) == "java", "mutants rebuild a class from a sources jar"
            assert m["find"] != m["replace"] and m["fails"], m["name"]
            # a mutant must fail stages the row records for its set
            assert set(m["fails"]) <= set(row["results"][m["set"]]["stages"]), m["name"]
    text = (root / "AUDITS.md").read_text()
    published = text.split(mod.BEGIN, 1)[1].split(mod.END, 1)[0].strip()
    assert published == mod.markdown(table).strip(), (
        "AUDITS.md is out of date: paste `python3 tools/harness_audit.py --markdown` "
        "between the harness-audits markers")


def test_harness_tool_checks_every_pinned_download(tmp_path):
    """A jar is used only if it has its pinned sha256, also when it was
    fetched by an earlier run."""
    import hashlib
    mod, _ = _harness_tool()
    src = tmp_path / "lib.jar"
    src.write_bytes(b"pinned bytes")
    spec = {"url": src.as_uri(), "sha256": hashlib.sha256(b"pinned bytes").hexdigest()}
    work = tmp_path / "work"
    got = mod.pinned(spec, work)
    assert got.read_bytes() == b"pinned bytes"
    got.write_bytes(b"tampered")                      # the cached copy changed
    with pytest.raises(RuntimeError, match="sha256"):
        mod.pinned(spec, work)
    with pytest.raises(RuntimeError, match="pinned"):
        mod.pinned(dict(spec, sha256="0" * 64), tmp_path / "other")


def test_harness_tool_rebuilds_a_signed_jar_without_its_signatures(tmp_path):
    """A signed jar refuses a class it did not sign, so a mutant jar drops the
    signature files and puts the rebuilt class in place of the original and
    of any versioned copy of it; every other entry is kept as it was."""
    import zipfile
    mod, _ = _harness_tool()
    jar = tmp_path / "lib.jar"
    with zipfile.ZipFile(jar, "w") as z:
        z.writestr("META-INF/MANIFEST.MF", "Manifest-Version: 1.0\nMulti-Release: true\n")
        z.writestr("META-INF/BCRSA.SF", "signature")
        z.writestr("META-INF/BCRSA.RSA", "block")
        z.writestr("org/x/A.class", "original A")
        z.writestr("META-INF/versions/9/org/x/A.class", "original A, Java 9")
        z.writestr("org/x/B.class", "original B")
    classes = tmp_path / "classes" / "org" / "x"
    classes.mkdir(parents=True)
    (classes / "A.class").write_bytes(b"rebuilt A")
    out = mod.mutant_jar(jar, tmp_path / "classes", tmp_path / "mutant.jar")
    with zipfile.ZipFile(out) as z:
        names = set(z.namelist())
        assert names == {"META-INF/MANIFEST.MF", "org/x/A.class", "org/x/B.class"}
        assert z.read("org/x/A.class") == b"rebuilt A"
        assert z.read("org/x/B.class") == b"original B"


# ----------------------------------------------------------------------
# Accumulated vectors (pq_verify/accumulated.py): seeded random cases hashed
# into one digest, pinned with its provenance.
# ----------------------------------------------------------------------

class _RefKEM:
    """kyber-py behind the accumulated backend contract, with one planted
    fault: `corrupt(i, ek, c, K) -> (ek, c, K)` on the i-th case."""

    def __init__(self, ps, corrupt=None):
        from kyber_py.ml_kem import ML_KEM_512, ML_KEM_768, ML_KEM_1024
        self.r = {"ML-KEM-512": ML_KEM_512, "ML-KEM-768": ML_KEM_768,
                  "ML-KEM-1024": ML_KEM_1024}[ps]
        self.corrupt, self.i = corrupt, -1

    def keygen(self, d, z):
        self.i += 1
        return self.r._keygen_internal(d, z)

    def encaps(self, ek, m):
        K, c = self.r._encaps_internal(ek, m)
        if self.corrupt:
            _, c, K = self.corrupt(self.i, ek, c, K)
        return c, K

    def decaps(self, dk, c):
        return self.r._decaps_internal(dk, c)


def test_accumulated_reproduces_every_pinned_100_case_digest():
    """pq-verify's references reproduce the pinned digests: Go's published
    ML-KEM-768 value, the cross-checked ML-KEM-512/1024 values, and CCTV's
    ML-DSA values."""
    pytest.importorskip("kyber_py")
    pytest.importorskip("dilithium_py")
    from dilithium_py.ml_dsa import ML_DSA_44, ML_DSA_65, ML_DSA_87
    from pq_verify import accumulated as A
    for ps in ("ML-KEM-512", "ML-KEM-768", "ML-KEM-1024"):
        ok, why = A.run_kem(_RefKEM(ps), ps, 100)
        assert ok, why

    class RefDSA:
        def __init__(self, r):
            self.r = r

        def keygen(self, seed):
            return self.r._keygen_internal(seed)

        def sign_pure(self, m, ctx, rnd, sk):
            return self.r._sign_internal(sk, bytes([0, len(ctx)]) + ctx + m, rnd)

        def verify_pure(self, m, ctx, sig, pk):
            return self.r._verify_internal(pk, bytes([0, len(ctx)]) + ctx + m, sig)
    for ps, r in (("ML-DSA-44", ML_DSA_44), ("ML-DSA-65", ML_DSA_65), ("ML-DSA-87", ML_DSA_87)):
        ok, why = A.run_dsa(RefDSA(r), ps, 100)
        assert ok, why


def test_accumulated_catches_one_wrong_case_in_a_hundred():
    pytest.importorskip("kyber_py")
    from pq_verify import accumulated as A
    # a ciphertext bit wrong in case 37 only: the digest moves
    flip_c = lambda i, ek, c, K: (ek, bytes([c[0] ^ 1]) + c[1:], K) if i == 37 else (ek, c, K)
    ok, why = A.run_kem(_RefKEM("ML-KEM-512", flip_c), "ML-KEM-512", 100)
    assert not ok
    # a shared key wrong in case 61 only: Decaps disagrees, named by case
    flip_k = lambda i, ek, c, K: (ek, c, bytes([K[0] ^ 1]) + K[1:]) if i == 61 else (ek, c, K)
    ok, why = A.run_kem(_RefKEM("ML-KEM-512", flip_k), "ML-KEM-512", 100)
    assert not ok and why.startswith("case 61:")


def test_cctv_mlkem_accumulated_digests_are_the_fips203_draft():
    """CCTV's README ML-KEM digests use the draft's K-PKE.KeyGen G(d), not
    final FIPS 203's G(d || k): with the draft derivation a reference
    reproduces CCTV's ML-KEM-512 value, so a final-FIPS-203 library can never
    match it. Checked on 100 cases against pq-verify's own draft run."""
    from pq_verify import accumulated as A
    src = pathlib.Path(A.__file__).read_text()
    assert "845913ea5a308b803c764a9ed8e9d814ca1fd9c82ba43c7b1e64b79c7a6ec8e4" not in src
    assert "f7db260e1137a742e05fe0db9525012812b004d29040a5b606aad3d134b548d3" not in src
    assert A.EXPECTED["ML-KEM-768"][10_000][0] == \
        "8a518cc63da366322a8e7a818c7a0d63483cb3528d34a4cf42f35d5ad73f22fc"   # Go's
    for ps in ("ML-KEM-512", "ML-KEM-1024"):
        assert "no final-FIPS-203 value is published" in A.EXPECTED[ps][10_000][1]


def test_accumulated_cli_validates_the_count():
    code, out = _cli("--audit-kem", "x.so", "ML-KEM-768", "--accumulated", "100")
    assert code != 2 or "publishes no" not in out       # 100 is published for 768
    code, out = _cli("--audit-kem", "x.so", "ML-KEM-768", "--accumulated", "123")
    assert code == 2 and "no 123-case digest" in out
    code, out = _cli("--accumulated", "100")
    assert code == 2 and "does nothing without" in out


def test_dsa_audit_runs_the_accumulated_cases_through_the_vendor(tmp_path):
    """The audit's own accumulated stage: CCTV's 100-case ML-DSA digest
    through the vendor's keypair/sign/verify, reported with its source."""
    pytest.importorskip("dilithium_py")
    from pq_verify.report import to_json_dsa
    path, keep = _dsa_shim(tmp_path)
    r = _audit_shim(path, edge=False, accumulated=100)
    assert r["detail"]["accumulated"] == (1, 1), r["accumulated"]
    assert "CCTV" in r["accumulated"]["source"]
    doc = to_json_dsa(r, param_set="ML-DSA-65")
    assert doc["accumulated"]["ok"] is True and doc["stages"]["accumulated"]["total"] == 1


# ----------------------------------------------------------------------
# --constant-time: Encaps/Decaps under Valgrind memcheck with the secret
# inputs marked. tests/data/ct_kem_shim.c is a fake KEM with planted leaks.
# ----------------------------------------------------------------------

def _ct_shim(tmp_path, define=None, *more):
    import shutil, subprocess
    from pq_verify.ct_audit import available
    why = available()
    if why:
        pytest.skip(why)
    root = pathlib.Path(__file__).resolve().parent.parent
    defines = [d for d in (define, *more) if d]
    so = tmp_path / f"ctshim_{'_'.join(defines) or 'clean'}.so"
    subprocess.run([shutil.which("cc") or "gcc", "-O1", "-fPIC", "-shared",
                    *(f"-D{d}" for d in defines), "-o", str(so),
                    str(root / "tests" / "data" / "ct_kem_shim.c")],
                   check=True, capture_output=True)
    return str(so)


def _ct_run(so):
    from pq_verify.ct_audit import run_kem
    return run_kem(so, "ML-KEM-512", "shim_kem_keypair_derand", "shim_kem_enc_derand",
                   "shim_kem_dec", iterations=2)


def test_constant_time_passes_a_clean_library(tmp_path):
    r = _ct_run(_ct_shim(tmp_path))
    assert r["stages"] == {"encaps": (1, 1), "decaps": (1, 1)}
    assert r["selftest"] and "keyGen" in r["not_applicable"]


def test_constant_time_catches_a_secret_branch_and_names_the_function(tmp_path):
    r = _ct_run(_ct_shim(tmp_path, "LEAK_BRANCH"))
    assert r["stages"]["encaps"] == (0, 1) and r["stages"]["decaps"] == (1, 1)
    assert [(l["kind"], l["function"]) for l in r["leaks"]["encaps"]] == [
        ("branch on a secret", "shim_kem_enc_derand")]


def test_constant_time_catches_a_secret_table_index(tmp_path):
    r = _ct_run(_ct_shim(tmp_path, "LEAK_INDEX"))
    assert r["stages"]["decaps"] == (0, 1) and r["stages"]["encaps"] == (1, 1)
    assert r["leaks"]["decaps"][0]["kind"] == "secret used as a memory address"
    assert r["leaks"]["decaps"][0]["function"] == "shim_kem_dec"


def test_constant_time_refuses_to_trust_a_blind_memcheck(tmp_path, monkeypatch):
    """If the self-test's deliberate secret branch is not reported, memcheck's
    silence means nothing: the check is unavailable, never a pass."""
    from pq_verify import ct_audit as C
    so = _ct_shim(tmp_path)
    monkeypatch.setattr(C, "DRIVER_C", C.DRIVER_C.replace("if (s[0] & 1) sink = 1;", "sink = 1;"))
    with pytest.raises(C.Unavailable, match="self-test"):
        _ct_run(so)


def test_constant_time_requested_but_unavailable_fails_the_audit(monkeypatch):
    from pq_verify import ct_audit as C
    from pq_verify.report import to_json_kem
    monkeypatch.setattr(C, "available", lambda: "valgrind is not installed")
    with pytest.raises(C.Unavailable):
        C.run_kem("x.so", "ML-KEM-512", "a", "b", "c")
    doc = to_json_kem(as_audited({"ct:unavailable": (0, 1)}, cannot={"ct:unavailable"},
                                 constant_time={"unavailable": "valgrind is not installed"}),
                      param_set="ML-KEM-512")
    assert any("could not run" in f for f in doc["findings"])
    assert "constant_time_checked" not in doc["side_channel"]


def test_constant_time_flag_needs_audit_kem():
    code, out = _cli("--constant-time", "--acvp")
    assert code == 2 and "--audit-kem" in out


# objdump -d --no-show-raw-insn, as GNU binutils prints each architecture
_DISASSEMBLY = {
    62: """
0000000000001139 <q>:
    1139:	mov    %edi,%eax
    113b:	cltd
    113c:	idiv   %esi
0000000000001140 <m>:
    1140:	divl   0x8(%rsp)
0000000000001150 <wide>:
    1150:	call   1030 <__udivti3@plt>
0000000000001160 <fp>:
    1160:	divsd  %xmm1,%xmm0
    1164:	ret
""",
    183: """
0000000000000700 <q>:
 700:	sdiv	w0, w0, w1
0000000000000708 <r>:
 708:	udiv	x2, x0, x1
 70c:	msub	x0, x2, x1, x0
0000000000000710 <sve>:
 710:	udiv	z0.s, p0/m, z0.s, z1.s
0000000000000718 <fp>:
 718:	fdiv	d0, d0, d1
""",
    40: """
000004b0 <q>:
 4b0:	push	{r4, lr}
 4b4:	bl	520 <__aeabi_idiv@plt>
000004bc <r>:
 4bc:	udiv	r3, r0, r1
000004c8 <s>:
 4c8:	sdivne	r0, r0, r1
000004cc <add>:
 4cc:	add	r0, r0, r1
00000600 <__aeabi_uidiv>:
 600:	subs	r2, r1, #1
""",
    243: """
0000000000000500 <q>:
 500:	divuw	a0,a0,a1
0000000000000508 <r>:
 508:	remu	a0,a0,a1
0000000000000510 <s>:
 510:	rem	a0,a0,a1
0000000000000518 <v>:
 518:	vdivu.vv	v1,v2,v3
0000000000000520 <fp>:
 520:	fdiv.d	fa0,fa0,fa1
 524:	addw	a0,a0,a1
""",
}


@pytest.mark.parametrize("machine,want", [
    (62, {"q", "m", "wide"}),
    (183, {"q", "r", "sve"}),
    (40, {"q", "r", "s", "__aeabi_uidiv"}),
    (243, {"q", "r", "s", "v"}),
])
def test_division_list_names_each_architectures_integer_divisions(machine, want):
    """KyberSlash's class: a division instruction, or a call to the compiler's
    division routine where the processor has none. Floating-point division is
    not integer division and is not listed."""
    from pq_verify.ct_audit import divisions_in
    assert set(divisions_in(_DISASSEMBLY[machine], machine)) == want


def _elf_head(machine, big=False):
    e = "big" if big else "little"
    return (b"\x7fELF" + bytes([2, 2 if big else 1, 1]) + bytes(9)
            + (3).to_bytes(2, e) + machine.to_bytes(2, e))


def test_division_list_says_why_it_was_not_made(tmp_path, monkeypatch):
    """An absent list is never left to read as an empty one."""
    from pq_verify import ct_audit as C
    text = tmp_path / "lib.txt"
    text.write_text("not a library")
    assert C.division_listing(str(text)) == (None, "not an ELF file")
    ppc = tmp_path / "ppc.so"
    ppc.write_bytes(_elf_head(21, big=True))           # PowerPC 64
    assert C.elf_machine(str(ppc)) == 21
    divs, why = C.division_listing(str(ppc))
    assert divs is None and "ELF machine 21" in why
    head_only = tmp_path / "x86.so"
    head_only.write_bytes(_elf_head(62))                # a header and no code
    divs, why = C.division_listing(str(head_only))
    assert divs is None and why.startswith("objdump")
    monkeypatch.setattr(C.shutil, "which", lambda name: None)
    assert C.division_listing(str(head_only)) == (None, "objdump not found")
    assert C.division_note({"divisions": None, "divisions_not_listed": "objdump not found"}) == (
        "integer divisions: not listed (objdump not found)")
    assert C.division_note({"divisions": {}}) == "integer divisions: none in the library's code"
    assert C.division_note({"divisions": {"r": 1, "q": 2}}) == (
        "integer divisions (not checked for timing): q, r")


def test_division_list_of_a_compiled_library(tmp_path):
    import shutil, subprocess
    from pq_verify import ct_audit as C
    cc = shutil.which("cc") or shutil.which("gcc")
    if not (cc and shutil.which("objdump")):
        pytest.skip("needs a C compiler and objdump")
    src = tmp_path / "d.c"
    src.write_text("int q(int a, int b) { return a / b; }\n"
                   "unsigned r(unsigned a, unsigned b) { return a % b; }\n"
                   "int add(int a, int b) { return a + b; }\n")
    so = tmp_path / "libd.so"
    subprocess.run([cc, "-O1", "-fPIC", "-shared", "-o", str(so), str(src)],
                   check=True, capture_output=True)
    if C.elf_machine(str(so)) not in C.DIVISION_INSNS:
        pytest.skip("not an ELF library of an architecture with a known division")
    divs, why = C.division_listing(str(so))
    assert why is None and {"q", "r"} <= set(divs) and "add" not in divs


# objdump -d of a tiny KEM: decaps reaches a division (poly_compress), key
# generation reaches another (rej_sample), and encaps reaches neither but makes
# an indirect call. A GOT jump carries an unrelated <symbol> in its comment.
_REACH_X86 = (
    "0000000000001100 <decaps>:\n"
    "    1108:\tcall   1130 <indcpa_dec>\n"
    "    110d:\tret\n"
    "0000000000001130 <indcpa_dec>:\n"
    "    1138:\tcall   1160 <poly_compress>\n"
    "    113d:\tjmp    1180 <poly_tomsg>\n"          # tail-call edge
    "0000000000001160 <poly_compress>:\n"
    "    1162:\tidiv   %esi\n"                        # a division, on the decaps path
    "    1166:\tret\n"
    "0000000000001180 <poly_tomsg>:\n"
    "    1188:\tcall   1050 <memcpy@plt>\n"           # @plt, external leaf
    "    118d:\tret\n"
    "00000000000011a0 <keygen>:\n"
    "    11a8:\tcall   11c0 <rej_sample>\n"
    "00000000000011c0 <rej_sample>:\n"
    "    11c2:\tdivl   0x4(%rsp)\n"                   # a division, only under keygen
    "    11c6:\tret\n"
    "00000000000011e0 <encaps>:\n"
    "    11e8:\tcall   *%rax\n"                       # indirect call on the encaps path
    "    11ed:\tjmp    1200 <enc_inner+0x4>\n"        # +offset normalizes to enc_inner
    "0000000000001200 <enc_inner>:\n"
    "    1208:\tmov    %eax,%eax\n"
    "    120c:\tjmp    *0x2e3d(%rip)        # 4050 <_GLOBAL_OFFSET_TABLE_+0x18>\n"
    "    1212:\tret\n"
)

# AArch64: bl is a resolved edge, blr an unresolved indirect call.
_REACH_ARM64 = (
    "0000000000000700 <sign>:\n"
    " 704:\tbl\t720 <inner>\n"
    " 708:\tret\n"
    "0000000000000720 <inner>:\n"
    " 724:\tudiv\tx0, x0, x1\n"                       # a division, on the sign path
    " 728:\tblr\tx3\n"                                # indirect call
    " 72c:\tret\n"
    "0000000000000740 <orphan>:\n"
    " 744:\tsdiv\tx0, x0, x1\n"                       # a division, reached by nothing
)


def test_reach_call_graph_reads_edges_and_indirect_calls():
    from pq_verify import reach
    edges, indirect = reach.call_graph(_REACH_X86, 62)
    assert edges["decaps"] == {"indcpa_dec"}
    assert edges["indcpa_dec"] == {"poly_compress", "poly_tomsg"}   # call and tail jmp
    assert edges["poly_tomsg"] == {"memcpy"}                        # @plt stripped
    assert edges["encaps"] == {"enc_inner"}                         # +0x4 offset stripped
    assert edges["enc_inner"] == set()                              # GOT comment is not an edge
    # call *%rax; and the jmp *(%rip) through a GOT slot, a tail call through a
    # pointer -- unresolved as much as the call is
    assert indirect == {"encaps": 1, "enc_inner": 1}


def test_reach_classifies_divisions_by_the_secret_path():
    from pq_verify import ct_audit, reach
    divs = ct_audit.divisions_in(_REACH_X86, 62)
    assert set(divs) == {"poly_compress", "rej_sample"}
    r = reach.classify(_REACH_X86, 62, ["decaps", "encaps"], divs)
    # the decaps-path division is flagged; the keygen-only one is not
    assert set(r["reachable_divisions"]) == {"poly_compress"}
    assert r["entries"] == ["decaps", "encaps"] and r["entries_missing"] == []
    # an unresolved call or jump on a reachable path makes "not reached" a lower
    # bound: encaps' call *%rax, and enc_inner's tail jump through the GOT
    assert r["indirect_calls"] == 2 and r["complete"] is False


def test_reach_is_sound_for_aarch64_bl_and_blr():
    from pq_verify import ct_audit, reach
    divs = ct_audit.divisions_in(_REACH_ARM64, 183)
    assert set(divs) == {"inner", "orphan"}
    r = reach.classify(_REACH_ARM64, 183, ["sign"], divs)
    assert set(r["reachable_divisions"]) == {"inner"}   # orphan is unreachable
    assert r["indirect_calls"] == 1 and r["complete"] is False   # blr


def test_reach_reports_a_missing_entry_point():
    from pq_verify import ct_audit, reach
    divs = ct_audit.divisions_in(_REACH_X86, 62)
    r = reach.classify(_REACH_X86, 62, ["decaps", "no_such_symbol"], divs)
    assert r["entries"] == ["decaps"] and r["entries_missing"] == ["no_such_symbol"]
    assert r["complete"] is False                       # an entry we could not resolve
    assert set(r["reachable_divisions"]) == {"poly_compress"}


def test_reach_is_complete_when_no_indirect_call_and_all_entries_found():
    from pq_verify import ct_audit, reach
    divs = ct_audit.divisions_in(_REACH_X86, 62)
    r = reach.classify(_REACH_X86, 62, ["decaps"], divs)   # decaps path has no indirect call
    assert r["complete"] is True and r["indirect_calls"] == 0
    assert set(r["reachable_divisions"]) == {"poly_compress"}


def test_reach_classify_returns_none_when_it_cannot_run():
    from pq_verify import reach
    assert reach.classify(_REACH_X86, 62, ["decaps"], None) is None     # no division list
    assert reach.classify(_REACH_X86, 62, [], {"poly_compress": 1}) is None   # no entries
    assert reach.classify("", 21, ["decaps"], {"q": 1}) is None          # unknown architecture


def test_division_fields_reachability_is_opt_in(tmp_path):
    import shutil, subprocess
    from pq_verify import ct_audit as C
    cc = shutil.which("cc") or shutil.which("gcc")
    if not (cc and shutil.which("objdump")):
        pytest.skip("needs a C compiler and objdump")
    src = tmp_path / "k.c"
    src.write_text(
        "__attribute__((noinline)) static int dv(int x,int d){return x/d;}\n"
        "__attribute__((noinline)) static int deep(int x,int d){return dv(x,d);}\n"
        "int decaps(int*o,const int*c){*o=deep(c[0],c[1]);return 0;}\n"
        "int encaps(int*o,int*s,const int*p){*o=p[0];(void)s;return 0;}\n"
        "int keypair(int*p,const int*s){*p=s[0];return 0;}\n"
        "int dead(int x,int d){return x/d;}\n")
    so = tmp_path / "libk.so"
    subprocess.run([cc, "-O1", "-g", "-fPIC", "-shared", "-o", str(so), str(src)],
                   check=True, capture_output=True)
    if C.elf_machine(str(so)) not in C.DIVISION_INSNS:
        pytest.skip("not an architecture with a known division")
    # without entries: the listing only, no reachability (backward compatible)
    assert "division_reachability" not in C.division_fields(str(so))
    # with the secret-path entries: dv is reachable from decaps, dead is not
    f = C.division_fields(str(so), entries=["decaps", "encaps"])
    r = f["division_reachability"]
    assert "dv" in r["reachable_divisions"] and "dead" not in r["reachable_divisions"]
    assert "dead" in f["divisions"]                     # still in the full listing


def test_reachability_note_and_pqv012_are_review_pointers_not_findings():
    from pq_verify import ct_audit as C, report
    # a complete result: no caveat tail
    ct = {"divisions": {"poly_compress": 1, "rej_sample": 1},
          "division_reachability": {"reachable_divisions": {"poly_compress": 1},
                                    "entries": ["decaps"], "entries_missing": [],
                                    "reached_functions": 4, "indirect_calls": 0,
                                    "complete": True}}
    note = C.reachability_note(ct)
    assert "poly_compress" in note and "1 more present but not reached" in note
    assert "lower bound" not in note
    # a lower-bound result: the caveat is spelled out
    ct["division_reachability"]["complete"] = False
    assert "lower bound" in C.reachability_note(ct)
    # no reachability at all -> no note
    assert C.reachability_note({"divisions": {"q": 1}}) is None
    # the SARIF side is a note, never a finding, and PQV012 is a note rule
    assert report.RULES["PQV012"]["level"] == "note"
    notes = report.sarif_notes_for_ct(ct)
    assert len(notes) == 1 and notes[0]["rule"] == "PQV012" and notes[0]["fn"] == "poly_compress"
    assert report.sarif_notes_for_ct({"divisions": {"q": 1}}) == []   # nothing reachable -> nothing
    doc = report.to_sarif([{"name": "lib.so:ML-KEM-512", "passed": 1, "total": 1,
                            "findings": ["ML-DSA: forged"],
                            "finding_rules": ["PQV008"], "finding_keys": ["stage:sigVer"],
                            "notes_sarif": notes}],
                          tool_version="t")
    res = doc["runs"][0]["results"]
    levels = {r["ruleId"]: r["level"] for r in res}
    assert levels["PQV012"] == "note" and levels["PQV008"] == "error"   # both ride, at their own level


def test_ct_vendor_rows_and_mutants_are_well_formed():
    mod, _ = _vendor_audit()
    for row in mod.load_table():
        assert set(row["ct"]) == set(row["sets"])
        for m in row.get("ct_mutants", []):
            assert m["set"] in row["sets"]
            if "reach_adds" in m:
                # a division mutant: it names the functions it makes reachable
                # and the stages its secret operand fails (PQV013)
                assert m["reach_adds"]
                assert set(m["fails"]) == {"ct:encaps", "ct:decaps"}, m["name"]
            else:
                assert set(m["fails"]) <= {"ct:encaps", "ct:decaps"}


def test_ct_division_rows_are_well_formed():
    """Each secret-division row names its compiler and level, and records for
    every set both stages, and the functions with a secret division operand
    for exactly the stages it records as failing."""
    mod, _ = _vendor_audit()
    rows = mod.load_ct_division_table()
    assert rows, "the pre-fix and fixed pq-crystals Kyber rows"
    for row in rows:
        assert row["cc"] and row["opt"].startswith("-O"), row["library"]
        assert set(row["ct"]) == set(row["sets"]) == set(row["secret_divisions"])
        for ps in row["sets"]:
            assert set(row["ct"][ps]) == {"ct:encaps", "ct:decaps"}
            failing = {k for k, v in row["ct"][ps].items() if v == [0, 1]}
            assert all(v in ([0, 1], [1, 1]) for v in row["ct"][ps].values())
            assert set(row["secret_divisions"][ps]) == failing, (row["library"], ps)
            assert all(row["secret_divisions"][ps].values())
    # the pair: the same build before and after the fix, one failing, one not
    pre, fixed = rows
    assert (pre["build"], pre["cc"], pre["opt"], pre["sets"]) == (
        fixed["build"], fixed["cc"], fixed["opt"], fixed["sets"])
    assert all(pre["ct"][ps] == {"ct:encaps": [0, 1], "ct:decaps": [0, 1]} for ps in pre["sets"])
    assert all(fixed["ct"][ps] == {"ct:encaps": [1, 1], "ct:decaps": [1, 1]}
               for ps in fixed["sets"])


_DIV_ROW = {
    "library": "L", "build": "pqcrystals-kyber", "url": "u", "commit": "0" * 40,
    "cc": "gcc", "opt": "-Os", "sets": ["ML-KEM-768"], "memcheck_silent": True,
    "ct": {"ML-KEM-768": {"ct:encaps": [1, 1], "ct:decaps": [0, 1]}},
    "secret_divisions": {"ML-KEM-768": {"ct:decaps": ["f_tomsg", "f_compress"]}}}
_DIVK = "secret operand of an integer division"
_DIV_OPS = {"encaps": {"executed": ["f_compress+0x4"], "secret": []},
            "decaps": {"executed": ["f_compress+0x4", "f_tomsg+0x8"],
                       "secret": ["f_compress+0x4", "f_tomsg+0x8"]}}


def _div_result(stages=None, leaks=None, dc=None):
    return ({"ct:encaps": [1, 1], "ct:decaps": [0, 1]} if stages is None else stages,
            {"encaps": [], "decaps": [f"{_DIVK} in f_compress", f"{_DIVK} in f_tomsg"]}
            if leaks is None else leaks, {},
            {"checked": True, "sites": 3, "ops": _DIV_OPS} if dc is None else dc)


@pytest.mark.parametrize("result,code", [
    (_div_result(), 0),
    # one recorded function no longer has a secret operand
    (_div_result(leaks={"encaps": [], "decaps": [f"{_DIVK} in f_tomsg"]}), 1),
    # a secret operand somewhere not recorded
    (_div_result(leaks={"encaps": [f"{_DIVK} in f_compress"],
                        "decaps": [f"{_DIVK} in f_compress", f"{_DIVK} in f_tomsg"]},
                 stages={"ct:encaps": [0, 1], "ct:decaps": [0, 1]}), 1),
    # the check did not run: never a match, whatever the stages say
    (_div_result(dc={"checked": False, "why": "gdb is not installed"}), 1),
    (_div_result(dc={"checked": True, "sites": 3,
                     "ops": {"encaps": dict(_DIV_OPS["encaps"], not_verified="self-test"),
                             "decaps": _DIV_OPS["decaps"]}}), 1),
    (_div_result(dc={"checked": True, "sites": 3, "ops": {"decaps": _DIV_OPS["decaps"]}}), 1),
    # memcheck itself reported something on a row recorded as silent
    (_div_result(leaks={"encaps": [], "decaps": [f"{_DIVK} in f_compress",
                                                  f"{_DIVK} in f_tomsg",
                                                  "branch on a secret in f_cmp"]}), 1),
    (_div_result(stages={"ct:encaps": [1, 1], "ct:decaps": [1, 1]}), 1),
])
def test_ct_division_rows_are_judged_exactly(monkeypatch, tmp_path, result, code, capsys):
    mod, _ = _vendor_audit()
    from pq_verify import ct_audit, ct_div
    monkeypatch.setattr(ct_audit, "available", lambda: None)
    monkeypatch.setattr(ct_div, "available", lambda: None)
    monkeypatch.setattr(mod, "fetch", lambda *a: None)
    monkeypatch.setattr(mod, "build", lambda *a, **k: str(tmp_path / "x.so"))
    monkeypatch.setattr(mod, "audit_ct", lambda *a: result)
    assert mod.check_ct_divisions([_DIV_ROW], str(tmp_path)) == code
    out = capsys.readouterr().out
    assert ("  ok     " in out) == (code == 0) and ("  DIFF   " in out) == (code == 1)


def test_ct_division_rows_cannot_run_without_gdb(monkeypatch, tmp_path, capsys):
    mod, _ = _vendor_audit()
    from pq_verify import ct_audit, ct_div
    monkeypatch.setattr(ct_audit, "available", lambda: None)
    monkeypatch.setattr(ct_div, "available", lambda: "gdb is not installed")
    assert mod.check_ct_divisions([_DIV_ROW], str(tmp_path)) == 2
    assert "gdb is not installed" in capsys.readouterr().out


def test_constant_time_catches_a_discarded_secret_table_read(tmp_path):
    """A secret-indexed load whose register is overwritten at once: Valgrind's
    default translation deletes it before memcheck sees it, though the
    processor performs it. Every constant-time run commits each instruction's
    result (ct_audit.MEMCHECK), which keeps it."""
    import platform
    if platform.machine() not in ("x86_64", "aarch64"):
        pytest.skip("the planted read is written in x86-64 and AArch64 assembly")
    r = _ct_run(_ct_shim(tmp_path, "LEAK_DISCARDED"))
    assert r["stages"] == {"encaps": (1, 1), "decaps": (0, 1)}
    assert [(x["kind"], x["function"]) for x in r["leaks"]["decaps"]] == [
        ("secret used as a memory address", "shim_kem_dec")]


def test_constant_time_refuses_memcheck_that_deletes_discarded_loads(tmp_path, monkeypatch):
    """Without allregs-at-each-insn the self-test's discarded read goes
    unreported, and the run is refused rather than trusted."""
    from pq_verify import ct_audit as C
    so = _ct_shim(tmp_path)
    for weaker in ((), ("--vex-iropt-register-updates=allregs-at-mem-access",)):
        monkeypatch.setattr(C, "MEMCHECK", C.MEMCHECK[:-1] + weaker)
        with pytest.raises(C.Unavailable, match="secret-indexed read"):
            _ct_run(so)


# ----------------------------------------------------------------------
# --audit-dsa --constant-time: pq_verify/ct_dsa.py, specified by
# CONSTANT-TIME.md. The policy is tested here on synthetic shim logs; the
# pinned mldsa-native builds and the section 4 controls run in the vendor
# audits (tools/vendor_audit.py, check_ct_dsa).
# ----------------------------------------------------------------------

_SIGN_FN = "mld_attempt_signature_generation"


def _dsa_ev(site, data, where="sign.c:1"):
    return ("D", site, len(data), data, where)


def _dsa_flag(v):
    return _dsa_ev(("mld_compute_pack_z" if v[0] == "z" else _SIGN_FN,
                    {"z": "&z_invalid", "w0": "&w0_invalid", "h": "&h_invalid"}[v[0]]),
                   v[1].to_bytes(4, "little"))


def _dsa_call(plan, param_set="ML-DSA-44"):
    """A signing call's declassifications as mldsa-native at 159509d makes
    them, for attempts that are rejected at the first z check ('z'), rejected
    by the hint weight after every check passed ('hint'), or accepted ('ok').
    -> (events, signature, sk, message, P)."""
    import hashlib
    from pq_verify import ct_dsa as C
    P = C.SETS[param_set]
    k, ell, ct_n = P["k"], P["l"], P["ctilde"]
    sk = hashlib.shake_256(b"sk").digest(P["sk"])
    message = b"pq-verify"
    mu = hashlib.shake_256(sk[64:128] + C.PRE + message).digest(64)
    ev, sig = [_dsa_ev(("signature_internal", "rho"), sk[:32])], None
    for n, how in enumerate(plan):
        w1 = hashlib.shake_256(b"w1 %d" % n).digest(k * P["w1"])
        ctilde = hashlib.shake_256(mu + w1).digest(ct_n)
        ev.append(_dsa_ev((_SIGN_FN, "challenge_bytes"), ctilde))
        if how == "z":
            ev.append(_dsa_flag(("z", 0xFFFFFFFF)))
            continue
        ev += [_dsa_flag(("z", 0)) for _ in range(ell)]
        for _ in range(k):
            ev += [_dsa_flag(("w0", 0)), _dsa_flag(("h", 0))]
        ev += [_dsa_ev((_SIGN_FN, "w0"), bytes(k * 1024)), _dsa_ev((_SIGN_FN, "w1_packed"), w1)]
        if how == "ok":
            sig = ctilde + hashlib.shake_256(b"rest").digest(P["sig"] - ct_n)
            ev.append(_dsa_ev((_SIGN_FN, "sig"), sig))
    return ev, sig, sk, message, P


def _dsa_at(ev, expr, nth=0):
    """Index of the nth declassification of `expr`."""
    return [i for i, e in enumerate(ev) if e[1][1] == expr][nth]


def test_ct_dsa_policy_accepts_mldsa_natives_attempt_structure():
    from pq_verify.ct_dsa import check_sign, label
    ev, sig, sk, m, P = _dsa_call(["z", "hint", "ok"])
    findings, stats = check_sign(ev, sig, sk, m, P)
    assert findings == [] and stats == {"attempts": 3, "hint_rejections": 1}
    assert label(stats) == "3 attempts, with a hint-weight rejection"
    ev, sig, sk, m, P = _dsa_call(["ok"])
    findings, stats = check_sign(ev, sig, sk, m, P)
    assert findings == [] and label(stats) == "accepted at its first attempt"


def _swap(ev, i, j):
    ev[i], ev[j] = ev[j], ev[i]


@pytest.mark.parametrize("change, finding", [
    # an undocumented site: memcheck is blind after it, only the log sees it
    (lambda ev, sig: ev.insert(2, _dsa_ev(("mld_compute_pack_z", "z"), bytes(1024))),
     "undocumented site: mld_compute_pack_z (z) at sign.c:1"),
    # value: the right site at the right place, the wrong bytes
    (lambda ev, sig: ev.__setitem__(-1, _dsa_ev((_SIGN_FN, "sig"), bytes(len(sig)))),
     "the signature declassified is not the one returned"),
    # position: the signature published by an attempt that was rejected
    (lambda ev, sig: ev.insert(_dsa_at(ev, "w1_packed", 0) + 1, _dsa_ev((_SIGN_FN, "sig"), sig)),
     "the signature declassified in an attempt that was rejected"),
    (lambda ev, sig: ev.__setitem__(_dsa_at(ev, "&z_invalid", 3), _dsa_flag(("z", 5))),
     "is not 0 or 0xFFFFFFFF"),
    (lambda ev, sig: ev.insert(_dsa_at(ev, "&z_invalid") + 1, _dsa_flag(("w0", 0))),
     "declassified after a check rejected its attempt"),
    (lambda ev, sig: ev.__setitem__(_dsa_at(ev, "w1_packed", 1),
                                    _dsa_ev((_SIGN_FN, "w1_packed"), bytes(4 * 192))),
     "w1_packed declassified does not hash to its attempt's challenge"),
    (lambda ev, sig: ev.insert(_dsa_at(ev, "challenge_bytes", 2) + 1,
                               ev.pop(_dsa_at(ev, "w0", 1))),
     "declassified before every check of its attempt passed"),
    (lambda ev, sig: _swap(ev, _dsa_at(ev, "&w0_invalid", 4), _dsa_at(ev, "&h_invalid", 4)),
     "the w0 and h checks out of turn"),
    (lambda ev, sig: ev.insert(0, ev[0]), "rho declassified 2 times, expected once"),
    (lambda ev, sig: ev.__setitem__(_dsa_at(ev, "challenge_bytes", 1),
                                    _dsa_ev((_SIGN_FN, "challenge_bytes"), bytes(16))),
     "a challenge of 16 bytes, expected 32"),
    (lambda ev, sig: ev.pop(_dsa_at(ev, "&z_invalid", 0)),
     "an attempt ended with no declassified reason"),
])
def test_ct_dsa_policy_finds_each_kind_of_wrong_declassification(change, finding):
    from pq_verify.ct_dsa import check_sign
    ev, sig, sk, m, P = _dsa_call(["z", "hint", "ok"])
    change(ev, sig)
    findings, _ = check_sign(ev, sig, sk, m, P)
    assert any(finding in f for f in findings), findings


def test_ct_dsa_policy_checks_key_generation():
    import hashlib
    from pq_verify.ct_dsa import SETS, check_keygen
    P = SETS["ML-DSA-65"]
    pk = hashlib.shake_256(b"pk").digest(P["pk"])
    one, zero = (1).to_bytes(4, "little"), (0).to_bytes(4, "little")

    def run(accepted=256 * 11, value=one, last=None):
        ev = [_dsa_ev(("keypair_internal", "rho"), pk[:32])]
        ev += [_dsa_ev(("mld_rej_eta_c", "&t_valid"), value) for _ in range(accepted)]
        ev += [_dsa_ev(("mld_rej_eta_c", "&t_valid"), zero) for _ in range(50)]
        ev.append(_dsa_ev(("keypair_internal", "pk"), last or pk))
        return check_keygen(ev, pk, P)
    assert run() == []
    # the four-way sampler draws a twelfth polynomial for ML-DSA-65 and discards it
    assert run(accepted=12 * 256 + 5) == []
    assert any("accepted sampling outcomes" in f for f in run(accepted=256 * 11 - 1))
    assert any("accepted sampling outcomes" in f for f in run(accepted=12 * 257 + 1))
    assert any("not 0 or 1" in f for f in run(value=(2).to_bytes(4, "little")))
    assert any("not the one returned" in f for f in run(last=bytes(P["pk"])))


def test_ct_dsa_w0_is_the_public_value_dilithium_py_verifies_with():
    """On the accepting attempt the policy recomputes w0 from the public key
    and the signature: w0 + 2*gamma2*w1 = Az - c*t1*2^d (mod q), the value
    FIPS 204's verifier computes."""
    dpy = pytest.importorskip("dilithium_py.ml_dsa")
    from pq_verify import ct_dsa as C
    for name in ("ML-DSA-44", "ML-DSA-65", "ML-DSA-87"):
        O, P = getattr(dpy, name.replace("-", "_")), C.SETS[name]
        pk, sk = O._keygen_internal(bytes(range(32)))
        sig = O._sign_internal(sk, C.PRE + b"pq-verify", bytes(32))
        rho, t1 = O._unpack_pk(pk)
        c_tilde, z, h = O._unpack_sig(sig)
        ch = O.R.sample_in_ball(c_tilde, O.tau)
        assert [x % C.Q for x in ch.coeffs] == [x % C.Q for x in C._sample_in_ball(c_tilde, P["tau"])]
        w = ((O._expand_matrix_from_seed(rho) @ z.to_ntt())
             - t1.scale(1 << O.d).to_ntt().scale(ch.to_ntt())).from_ntt()
        w1 = h.use_hint(w, 2 * O.gamma_2)
        flat = lambda mod: [list(p.coeffs) for row in mod._data for p in row]
        got = C.w0_public(pk, sig, w1.bit_pack_w(O.gamma_2), P)
        assert all((g + 2 * P["g2"] * a - b) % C.Q == 0
                   for gr, ar, br in zip(got, flat(w1), flat(w))
                   for g, a, b in zip(gr, ar, br)), name


def test_ct_dsa_shim_logs_each_site_and_its_bytes(tmp_path):
    """The shim header in front of <valgrind/memcheck.h> records each secret
    mark and declassification with its site; outside Valgrind the requests
    are no-ops and the log is still written."""
    import os, shutil, subprocess
    from pq_verify import ct_dsa as C
    from pq_verify.ct_audit import available
    why = available()
    if why:
        pytest.skip(why)
    src = tmp_path / "use.c"
    src.write_text(
        "#include <valgrind/memcheck.h>\n#include <stdint.h>\n"
        "int touch(void) {\n"
        "  uint8_t secret[4] = {1, 2, 3, 4};\n  uint32_t flag = 0xFFFFFFFFu;\n"
        "  VALGRIND_MAKE_MEM_UNDEFINED(secret, sizeof secret);\n"
        "  VALGRIND_MAKE_MEM_DEFINED(&flag, sizeof flag);\n"
        "  return (int)(flag & 1);\n}\n"
        "int main(void) { return touch() != 1; }\n")
    exe = tmp_path / "use"
    subprocess.run([shutil.which("cc") or "gcc", "-O1", "-I", C.shim_include(), "-o", str(exe),
                    str(src), C.shim_source()], check=True, capture_output=True)
    log = tmp_path / "ct.log"
    subprocess.run([str(exe)], check=True, env=dict(os.environ, PQV_CT_LOG=str(log)))
    assert C.parse_log(str(log)) == [
        ("S", ("touch", "secret"), 4, b"", "use.c:6"),
        ("D", ("touch", "&flag"), 4, b"\xff\xff\xff\xff", "use.c:7")]
    subprocess.run([str(exe)], check=True, env={k: v for k, v in os.environ.items()
                                                if k != "PQV_CT_LOG"})


def _ct_dsa_fake(tmp_path, hooked):
    import shutil, subprocess
    from pq_verify import ct_dsa as C
    if not (shutil.which("cc") or shutil.which("gcc")):
        pytest.skip("no C compiler")
    root = pathlib.Path(__file__).resolve().parent.parent
    so = tmp_path / f"ct_dsa_fake_{'hooked' if hooked else 'plain'}.so"
    subprocess.run([shutil.which("cc") or "gcc", "-O1", "-fPIC", "-shared", "-o", str(so),
                    str(root / "tests" / "data" / "ct_dsa_fake.c"),
                    *([C.shim_source()] if hooked else [])], check=True, capture_output=True)
    return str(so)


def _ct_dsa_run(so):
    from pq_verify.ct_dsa import run_dsa
    return run_dsa(so, "ML-DSA-44", "PQCP_MLDSA_NATIVE_MLDSA44_keypair_internal",
                   "PQCP_MLDSA_NATIVE_MLDSA44_signature_internal")


def test_ct_dsa_unhooked_library_cannot_be_verified(tmp_path):
    from pq_verify.ct_dsa import NotHooked
    with pytest.raises(NotHooked, match="shim"):
        _ct_dsa_run(_ct_dsa_fake(tmp_path, hooked=False))


def test_ct_dsa_hooked_library_that_declares_nothing_cannot_be_verified(tmp_path):
    from pq_verify.ct_audit import available
    from pq_verify.ct_dsa import NotHooked
    if available():
        pytest.skip(available())
    with pytest.raises(NotHooked, match="declared nothing public"):
        _ct_dsa_run(_ct_dsa_fake(tmp_path, hooked=True))


def test_ct_dsa_refuses_memcheck_that_deletes_discarded_loads(tmp_path, monkeypatch):
    from pq_verify import ct_audit, ct_dsa
    if ct_audit.available():
        pytest.skip(ct_audit.available())
    so = _ct_dsa_fake(tmp_path, hooked=True)
    monkeypatch.setattr(ct_dsa, "MEMCHECK", ct_audit.MEMCHECK[:-1])
    with pytest.raises(ct_audit.Unavailable, match="self-test"):
        _ct_dsa_run(so)


def test_dsa_audit_constant_time_on_an_unhooked_library_is_cannot_verify(tmp_path):
    """Every functional stage passes; constant time cannot be judged. The
    result is CANNOT VERIFY, not VERIFIED and not FINDINGS PRESENT."""
    from pq_verify.report import to_json_dsa
    path, keep = _dsa_shim(tmp_path)
    r = _audit_shim(path, edge=False, constant_time=True)
    assert r["detail"]["ct:cannot-verify"] == (0, 1)
    assert not r["verified"] and r["status"] == "CANNOT VERIFY"
    assert "shim" in r["constant_time"]["cannot_verify"]
    doc = to_json_dsa(r, param_set="ML-DSA-65")
    assert doc["status"] == "CANNOT VERIFY" and doc["verified"] is False
    assert any("constant time: cannot verify" in f for f in doc["findings"])
    assert "constant_time_checked" not in doc["side_channel"]


def test_dsa_report_states_the_constant_time_scope_when_it_ran():
    from pq_verify.report import to_json_dsa
    ct = {"stages": {"keyGen": (1, 1), "sign": (0, 1)},
          "leaks": {"keyGen": [], "sign": [{"kind": "branch on a secret",
                                            "function": "mld_poly_chknorm_c", "count": 3}]},
          "findings": {"keyGen": [], "sign": ["message 1 (accepted at its first attempt): x"]},
          "policy": "mldsa-native @ 159509d", "tool": "valgrind-3.22.0"}
    doc = to_json_dsa(as_audited({"ct:keyGen": (1, 1), "ct:sign": (0, 1)}, constant_time=ct),
                      param_set="ML-DSA-65")
    seen = doc["side_channel"]["constant_time_checked"]
    assert seen["leak_free"] is False and seen["policy"] == "mldsa-native @ 159509d"
    assert doc["findings"] == [
        "ML-DSA: stage ct:sign: memcheck: branch on a secret in mld_poly_chknorm_c; "
        "declassification policy: message 1 (accepted at its first attempt): x"]


def test_ct_dsa_vendor_rows_and_controls_are_well_formed():
    """Hooked rows record both stages per set; every other ML-DSA row records
    CANNOT VERIFY, never a pass. The controls are CONSTANT-TIME.md's."""
    mod, root = _vendor_audit()
    for row in mod.load_dsa_table():
        assert set(row["ct"]) == set(row["sets"]), row["library"]
        want = ({"ct:keyGen": [1, 1], "ct:sign": [1, 1]} if row.get("ct_build") == "hooked"
                else {"ct:cannot-verify": [0, 1]})
        assert all(row["ct"][ps] == want for ps in row["sets"]), row["library"]
        for m in row.get("ct_mutants", []):
            assert row.get("ct_build") == "hooked" and m["set"] in row["sets"]
            assert set(m["fails"]) <= {"ct:keyGen", "ct:sign"}
            assert m.get("expect") or m.get("divisions"), m["name"]
            for e in m.get("edits") or [m]:
                assert e["find"] != e["replace"] and e["file"].startswith("mldsa/")
    controls = [m for r in mod.load_dsa_table() for m in r.get("ct_mutants", [])]
    assert len(controls) == 6 and sum(not m["fails"] for m in controls) == 1
    assert "Proof of concept" in (root / "CONSTANT-TIME.md").read_text()


# ----------------------------------------------------------------------
# liboqs: its public ML-DSA API, its RNG hook, and choosing an implementation
# ----------------------------------------------------------------------

_OQS_KEEP = []


def _oqs_shim(tmp_path, *flags):
    """tests/data/oqs_mldsa_shim.c: liboqs's OQS_SIG_ml_dsa_44_* API and RNG
    hook over dilithium-py. A callback that raises would return 0 (success)
    through ctypes, so every one catches and refuses."""
    import ctypes as C, shutil, subprocess
    D = pytest.importorskip("dilithium_py.ml_dsa").ML_DSA_44
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    root = pathlib.Path(__file__).resolve().parent.parent
    so = tmp_path / f"liboqsshim{len(list(tmp_path.glob('*.so')))}.so"
    subprocess.run(["gcc", "-O1", "-fPIC", "-shared", "-o", str(so),
                    *(f"-D{f}" for f in flags),
                    str(root / "tests" / "data" / "oqs_mldsa_shim.c")],
                   check=True, capture_output=True)
    lib = C.CDLL(str(so))
    U8, SZ, PSZ = C.POINTER(C.c_uint8), C.c_size_t, C.POINTER(C.c_size_t)

    @C.CFUNCTYPE(C.c_int, U8, U8, U8)
    def kp(pk, sk, seed):
        try:
            p, s = D._keygen_internal(C.string_at(seed, 32))
            C.memmove(pk, p, len(p))
            C.memmove(sk, s, len(s))
            return 0
        except Exception:
            return -1

    @C.CFUNCTYPE(C.c_int, U8, PSZ, U8, SZ, U8, SZ, U8, U8)
    def sg(sig, siglen, m, ml, ctx, cl, rnd, sk):
        try:
            pre = bytes([0, cl]) + C.string_at(ctx, cl)
            s = D._sign_internal(C.string_at(sk, 2560), pre + C.string_at(m, ml),
                                 C.string_at(rnd, 32))
            C.memmove(sig, s, len(s))
            siglen[0] = len(s)
            return 0
        except Exception:
            return -1

    @C.CFUNCTYPE(C.c_int, U8, SZ, U8, SZ, U8, SZ, U8)
    def vf(m, ml, sig, sl, ctx, cl, pk):
        try:
            pre = bytes([0, cl]) + C.string_at(ctx, cl)
            ok = D._verify_internal(C.string_at(pk, 1312), pre + C.string_at(m, ml),
                                    C.string_at(sig, sl))
            return 0 if ok else -1
        except Exception:
            return -1
    lib.pqvtest_oqs_register(kp, sg, vf)
    _OQS_KEEP.extend([lib, kp, sg, vf])
    return str(so)


def _oqs_audit(so, **kw):
    from pq_verify.dsa_audit import pqverify_audit_dsa
    out = io.StringIO()
    with _isolated_degraded(), contextlib.redirect_stdout(out):
        r = pqverify_audit_dsa(so, "ML-DSA-44", verbose=True, edge=False, **kw)
    return r, out.getvalue()


def test_oqs_public_mldsa_api_is_audited_byte_exactly_through_its_rng_hook(tmp_path):
    """liboqs's message-first verify, its *_with_ctx_str variants, and its
    own RNG hook supplying NIST's seeds: keyGen and pure sigGen byte-exact,
    and the 100 accumulated cases reproduce CCTV's digest."""
    import ctypes as C
    so = _oqs_shim(tmp_path)
    r, out = _oqs_audit(so, accumulated=100)
    assert r["verified"], r["failures"]
    # the deterministic hook is handed back: liboqs used afterwards in the
    # same process must not draw from an empty queue (zeros)
    assert C.CDLL(so).pqvtest_rng_is_custom() == 0
    assert "calling convention: oqs" in out and "OQS_randombytes_custom_algorithm" in out
    d = r["detail"]
    assert d["keyGen"] == (25, 25) and d["accumulated"] == (1, 1)
    assert d["sigGenPure"][1] > 0 and d["sigGenPure"][0] == d["sigGenPure"][1]
    assert d["sigVerPure"][1] > 0 and d["sigVerPure"][0] == d["sigVerPure"][1]
    for stage in ("sigGenInternal", "sigGenPreHash", "sigGenMu", "sigVerInternal",
                  "sigVerPreHash", "sigVerMu"):
        assert stage in r["not_applicable"], stage      # never passed
    assert r["via"]["sigVerPure"] == "OQS_SIG_ml_dsa_44_verify_with_ctx_str"
    assert not r["rng"]


def test_oqs_wrapper_that_drops_the_context_is_caught(tmp_path):
    r, _ = _oqs_audit(_oqs_shim(tmp_path, "PQVTEST_DROP_CTX"), accumulated=0)
    p, t = r["detail"]["sigGenPure"]
    assert not r["verified"] and t and p < t


def test_oqs_keypair_drawing_the_wrong_amount_of_randomness_is_caught(tmp_path):
    r, _ = _oqs_audit(_oqs_shim(tmp_path, "PQVTEST_OVERDRAW"), accumulated=0)
    assert not r["verified"]
    assert r["detail"]["keyGen"][0] == 0
    assert any("drew 48 random byte(s), FIPS 204 calls for 32" in x for x in r["rng"])


def test_two_implementations_are_refused_until_one_is_named(tmp_path):
    """liboqs exports its OQS_* API and the backends behind it. pq-verify
    lists the implementations -- also when auto-detection alone would have
    mixed them (a backend's keypair_internal is unique) -- --symbol-prefix
    picks one, and a binding the caller names across both is refused."""
    from pq_verify.dsa_audit import VendorDSA
    so = _oqs_shim(tmp_path, "PQVTEST_SECOND_IMPL")
    r, out = _oqs_audit(so, accumulated=0)
    assert r is None
    assert "--symbol-prefix OQS_SIG_ml_dsa_44_" in out
    assert "--symbol-prefix PQCP_MLDSA_NATIVE_MLDSA44_C_" in out
    r, _ = _oqs_audit(so, accumulated=0, prefix="OQS_SIG_ml_dsa_44_")
    assert r["verified"], r["failures"]
    with pytest.raises(ValueError, match="mixes liboqs's public API"):
        VendorDSA(so, "ML-DSA-44", symbols={"keypair": "OQS_SIG_ml_dsa_44_keypair",
                                            "verify": "PQCP_MLDSA_NATIVE_MLDSA44_C_verify"})


def test_mldsa_native_v1_is_told_from_v2_by_its_signed_message_api():
    """mldsa-native before 2.0.0 (as liboqs 0.16 vendors it) passes signature
    lengths; 2.0.0 made them fixed-size and dropped _sign/_open. Binding one
    with the other's argument order crashes or tests nothing."""
    from pq_verify.dsa_audit import bound_abi
    ns = "PQCP_MLDSA_NATIVE_MLDSA65_C_"
    v2 = [ns + s for s in ("keypair_internal", "signature_internal", "verify_internal",
                           "signature_extmu", "verify_extmu")]
    sym = {"keypair_seed": ns + "keypair_internal", "sign_internal": ns + "signature_internal",
           "verify_internal": ns + "verify_internal", "rng": None}
    assert bound_abi(sym, v2) == "mldsa-native"
    assert bound_abi(sym, v2 + [ns + "sign", ns + "open"]) == "mldsa-native-v1"
    # another namespace's _open says nothing about this one
    assert bound_abi(sym, v2 + ["OTHER_open"]) == "mldsa-native"


def test_kem_symbol_prefix_picks_one_implementation():
    from pq_verify.core import _resolve_kem_symbols, _KEM_SYMBOL_PATTERNS
    from pq_verify.symbols import implementation_prefixes
    exported = [f"{p}{s}" for p in ("OQS_KEM_ml_kem_768_",) for s in
                ("keypair_derand", "encaps_derand", "decaps")]
    exported += [f"PQCP_MLKEM_NATIVE_MLKEM768_{b}_{s}" for b in ("C", "X86_64")
                 for s in ("keypair_derand", "enc_derand", "dec")]
    found, amb = _resolve_kem_symbols(exported, "ML-KEM-768")
    assert set(amb) == {"keypair", "encaps", "decaps"} and not any(found.values())
    assert implementation_prefixes(amb, _KEM_SYMBOL_PATTERNS) == [
        "OQS_KEM_ml_kem_768_", "PQCP_MLKEM_NATIVE_MLKEM768_C_",
        "PQCP_MLKEM_NATIVE_MLKEM768_X86_64_"]
    found, amb = _resolve_kem_symbols(exported, "ML-KEM-768",
                                      prefix="PQCP_MLKEM_NATIVE_MLKEM768_C_")
    assert not amb and found == {"keypair": "PQCP_MLKEM_NATIVE_MLKEM768_C_keypair_derand",
                                 "encaps": "PQCP_MLKEM_NATIVE_MLKEM768_C_enc_derand",
                                 "decaps": "PQCP_MLKEM_NATIVE_MLKEM768_C_dec"}


def test_symbol_prefix_needs_an_audit():
    from pq_verify.cli import main
    with contextlib.redirect_stdout(io.StringIO()) as out:
        assert main(["--acvp", "--symbol-prefix", "OQS_"]) == 2
    assert "--symbol-prefix does nothing without" in out.getvalue()


# ----------------------------------------------------------------------
# Classic McEliece (round 4; not a FIPS standard): the reference against the
# pinned KATs, and --audit-mceliece through a shim whose entry points call
# back into Python, with faults planted
# ----------------------------------------------------------------------

def test_mceliece_reference_regenerates_the_kat_public_keys():
    """The KATs' public keys are not pinned: pq-verify regenerates each from
    the private key's seed, and the rebuilt KAT must hash to the value PQClean
    publishes. Then the key fields, the control bits and decapsulation."""
    from pq_verify.mceliece import pqverify_mceliece
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_mceliece(sets=("mceliece348864", "mceliece348864f", "mceliece6960119"))
    assert r["verified"], r["failures"]
    assert r["detail"]["mceliece348864"] == (9, 9)
    assert r["track"] == "classic-mceliece" and "not a FIPS" in r["standard"]


def test_mceliece_decoder_takes_weight_t_and_nothing_else():
    """weight t decodes; t-1 is decodable algebraically and must still be
    rejected; t+1, 0 and noise are rejected."""
    import random
    from pq_verify import mceliece as M
    b, _ = M.load_vectors()
    P = M.Params("mceliece348864")
    sk = bytes.fromhex(b["mceliece348864"]["sk"])
    pk = M.keygen(P, sk[:32]).pk
    rng = random.Random(3)
    for w, ok in ((P.t, True), (P.t - 1, False), (P.t + 1, False), (1, False)):
        pos = rng.sample(range(P.n), w)
        C = M.encode(P, pk, M.e_bytes(P, pos))
        e = M.decode(P, sk, C)
        assert (e == M.e_bytes(P, pos)) if ok else e is None, w
        if w == P.t - 1:
            err, _ = M.locate(P, sk, C)
            assert sorted(err) == sorted(pos)         # the algebra finds them...
    assert M.decode(P, sk, bytes(P.ct_bytes)) is None  # ...and C = 0 is weight 0
    status, K, how = M.decap(P, sk, bytes(P.ct_bytes))
    assert how == "rejected" and K == M.shared_key(0, M.split_sk(P, sk)["s"], bytes(P.ct_bytes))


def test_mceliece_check_key_names_what_is_wrong():
    from pq_verify import mceliece as M
    b, _ = M.load_vectors()
    P = M.Params("mceliece348864")
    sk = bytes.fromhex(b["mceliece348864"]["sk"])
    kp = M.keygen(P, sk[:32])
    assert all(ok for _, ok, _ in M.check_key(P, kp.pk, sk, kp))
    pk2 = bytearray(kp.pk); pk2[1000] ^= 1
    assert [n for n, ok, _ in M.check_key(P, bytes(pk2), sk, kp) if not ok] == [
        "public key = regenerated public key"]
    o = 40 + 2 * P.t
    sk2 = bytearray(sk); sk2[o] ^= 1                     # one control bit
    assert [n for n, ok, _ in M.check_key(P, kp.pk, bytes(sk2), kp) if not ok] == [
        "control bits encode the regenerated permutation"]
    sk3 = bytearray(sk); sk3[-1] ^= 1                    # the rejection string s
    assert [n for n, ok, _ in M.check_key(P, kp.pk, bytes(sk3), kp) if not ok] == [
        "private key s = regenerated"]


_MCE_KEEP = []


def _mce_control_bits(P, pi):
    """Benes control bits in permutation_from_control_bits' layout whose
    network, applied to the identity, gives pi (the looping algorithm)."""
    w, q = P.m, P.q
    bits = [0] * ((2 * w - 1) * (q // 2))

    def route(d, base, vin, vout):
        # Depth d: local position l is global position base + l * 2^d.
        half, first, last = len(vin) // 2, d * (q // 2), (2 * w - 2 - d) * (q // 2)
        if half == 1:
            bits[first + base] = int(vin[0] != vout[0])
            return
        pin = {x: vin[i ^ 1] for i, x in enumerate(vin)}
        pout = {x: vout[i ^ 1] for i, x in enumerate(vout)}
        odd = {}
        for x in vin:                 # each cycle alternates subnetworks
            while x not in odd:
                odd[x], odd[pout[x]] = False, True
                x = pin[pout[x]]
        halves = ([], [], [], [])     # even in, odd in, even out, odd out
        for k in range(half):
            for v, layer, ev, od in ((vin, first, 0, 1), (vout, last, 2, 3)):
                a, b = v[2 * k], v[2 * k + 1]
                bits[layer + k * (1 << d) + base] = int(odd[a])
                halves[ev].append(b if odd[a] else a)
                halves[od].append(a if odd[a] else b)
        route(d + 1, base, halves[0], halves[2])
        route(d + 1, base + (1 << d), halves[1], halves[3])

    route(0, 0, list(range(q)), list(pi))
    out = bytearray(len(bits) // 8)
    for i, bit in enumerate(bits):
        out[i >> 3] |= bit << (i & 7)
    return bytes(out)


def _mce_key(P, delta):
    """(pk, sk) SeededKeyGen gives for delta, with its control bits."""
    from pq_verify import mceliece as M
    kp = M.keygen(P, delta)
    f = kp.sk_fields()
    sk = f["delta"] + f["c"] + f["g"] + _mce_control_bits(P, kp.pi) + f["s"]
    assert all(ok for _, ok, _ in M.check_key(P, kp.pk, sk, kp))
    return kp.pk, sk


def _mce_whole_field_any_weight(P, sk, C):
    """The AVX2 decoders' algebra without their weight check: the locator
    x^t sigma(1/x) has its roots taken on the whole field, so 0 is one
    whenever sigma's degree is below t, and C is accepted, at any weight,
    when those roots' syndrome is C's. A root outside the support changes
    that syndrome."""
    from pq_verify import mceliece as M
    g, support, _ = M.support_from_sk(P, sk)
    cv = int.from_bytes(C, "little") & ((1 << P.mt) - 1)
    S = M._syndromes(P, [i for i in range(P.mt) if (cv >> i) & 1], g, support)
    sigma, L = M._berlekamp_massey(P, S)
    if L > P.t:
        return None
    sigma = (sigma + [0] * (P.t + 1))[:P.t + 1]

    def root(a):                      # x^t sigma(1/x) at a
        r = 0
        for c in sigma:
            r = P.mul(r, a) ^ c
        return r == 0
    where = {a: i for i, a in enumerate(support)}
    roots = [a for a in range(P.q) if root(a)]
    if any(a not in where for a in roots):
        return None
    pos = [where[a] for a in roots]
    return M.e_bytes(P, pos) if M._syndromes(P, pos, g, support) == S else None


def _mceliece_shim(tmp_path, ps, fault="", keys=None):
    """A NIST-API Classic McEliece library over pq-verify's reference serving
    the pinned KAT key, or keys, [(pk, sk)] in turn (the last one repeated).
    Faults: accept-any-weight, avx2-any-weight, reject-prefix-1, repeat-e,
    enc-prefix-0, bad-s, no-pivots, ignore-c-padding, ignore-pk-padding."""
    import ctypes as C, random, shutil, subprocess
    from pq_verify import mceliece as M
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    root = pathlib.Path(__file__).resolve().parent.parent
    so = tmp_path / f"libmce{len(list(tmp_path.glob('*.so')))}.so"
    subprocess.run(["gcc", "-O1", "-fPIC", "-shared", f"-DPQV_NS=PQCLEAN_{ps.upper()}_CLEAN",
                    "-o", str(so), str(root / "tests" / "data" / "mceliece_shim.c")],
                   check=True, capture_output=True)
    lib = C.CDLL(str(so))
    P = M.Params(ps)
    if keys is None:
        b, _ = M.load_vectors()
        sk = bytes.fromhex(b[ps]["sk"])
        if fault == "bad-s":
            sk = sk[:-P.n // 8] + bytes(P.n // 8)
        keys = [(M.keygen(P, sk[:32]).pk, sk)]
    served = list(keys)
    rng, last = random.Random(7), []
    U8 = C.POINTER(C.c_uint8)

    @C.CFUNCTYPE(C.c_int, U8, U8)
    def kp(pkp, skp):
        pk, sk = served.pop(0) if len(served) > 1 else served[0]
        if fault == "no-pivots":              # c as if no pivot column moved
            sk = sk[:32] + (0xFFFFFFFF).to_bytes(8, "little") + sk[40:]
        C.memmove(pkp, pk, len(pk))
        C.memmove(skp, sk, len(sk))
        return 0

    @C.CFUNCTYPE(C.c_int, U8, U8, U8)
    def enc(ctp, ssp, pkp):
        try:
            pkb = C.string_at(pkp, P.pk_bytes)
            if P.padded and fault != "ignore-pk-padding" and any(
                    pkb[i * P.row_bytes + P.row_bytes - 1] >> (P.k % 8) for i in range(P.mt)):
                return -1
            pos = last[0] if (fault == "repeat-e" and last) else rng.sample(range(P.n), P.t)
            last[:] = [pos]
            e = M.e_bytes(P, pos)
            ct = M.encode(P, pkb, e)
            C.memmove(ctp, ct, len(ct))
            C.memmove(ssp, M.shared_key(0 if fault == "enc-prefix-0" else 1, e, ct), 32)
            return 0
        except Exception:
            return -1

    @C.CFUNCTYPE(C.c_int, U8, U8, U8)
    def dec(ssp, ctp, skp):
        try:
            ct, skb = C.string_at(ctp, P.ct_bytes), C.string_at(skp, P.sk_bytes)
            if not M.padding_zero(P, ct) and fault != "ignore-c-padding":
                return -1
            e = M.decode(P, skb, ct)
            if fault == "avx2-any-weight":
                e = _mce_whole_field_any_weight(P, skb, ct)
            if e is None and fault == "accept-any-weight":
                err, S = M.locate(P, skb, ct)
                g, support, _ = M.support_from_sk(P, skb)
                if err is not None and M._syndromes(P, err, g, support) == S:
                    e = M.e_bytes(P, err)
            if e is not None:
                K = M.shared_key(1, e, ct)
            else:
                K = M.shared_key(1 if fault == "reject-prefix-1" else 0,
                                 M.split_sk(P, skb)["s"], ct)
            C.memmove(ssp, K, 32)
            return 0
        except Exception:
            return -1
    lib.pqvtest_mceliece_register(kp, enc, dec)
    _MCE_KEEP.extend([lib, kp, enc, dec])
    return str(so)


def _mce_audit(so, ps):
    from pq_verify.mceliece_audit import pqverify_audit_mceliece
    with _isolated_degraded(), contextlib.redirect_stdout(io.StringIO()):
        return pqverify_audit_mceliece(so, ps, verbose=True)


def test_mceliece_audit_verifies_a_correct_library(tmp_path):
    r = _mce_audit(_mceliece_shim(tmp_path, "mceliece348864"), "mceliece348864")
    assert r["verified"], r["failures"]
    assert r["detail"]["keyGen"] == (10, 10) and r["detail"]["encaps"] == (6, 6)
    assert r["detail"]["decaps"] == (24, 24)
    assert "padding" not in r["detail"] and not r["not_applicable"]   # no padding bits
    assert r["track"] == "classic-mceliece"


@pytest.mark.parametrize("fault,stage", [
    ("accept-any-weight", "decaps"),     # weight t-1 (and C = 0) decoded, not rejected
    ("reject-prefix-1", "decaps"),       # implicit rejection hashed as success
    ("repeat-e", "encaps"),
    ("enc-prefix-0", "encaps"),
    ("bad-s", "keyGen")])
def test_mceliece_audit_catches_each_planted_fault(tmp_path, fault, stage):
    r = _mce_audit(_mceliece_shim(tmp_path, "mceliece348864", fault), "mceliece348864")
    p, t = r["detail"][stage]
    assert not r["verified"] and p < t, (fault, r["detail"])


@pytest.mark.parametrize("fault", ["", "ignore-c-padding", "ignore-pk-padding"])
def test_mceliece_audit_padding_6960119(tmp_path, fault):
    """mt = 1547 and k = 5413 end mid-byte: a padding bit set must be refused,
    as the submitters' reference does."""
    r = _mce_audit(_mceliece_shim(tmp_path, "mceliece6960119", fault), "mceliece6960119")
    p, t = r["detail"]["padding"]
    assert t == 2 and (p == 2 if not fault else p == 1), (fault, r["detail"])


# A mceliece348864 seed whose key's support lacks the zero element (the
# pinned KAT key's support has it).
_MCE_LACKS_ZERO = "9b8a9f34136967cf3e26d72e6dc85acc814dc01b20b5a7237ab99220e53a810e"


def _mce_keys(served):
    """'A': a key whose support lacks 0; 'K': the KAT key, whose support has
    it; 'B': the KAT key with s zeroed, which keyGen's checks refuse."""
    from pq_verify import mceliece as M
    from pq_verify.mceliece_audit import zero_position
    P = M.Params("mceliece348864")
    b, _ = M.load_vectors()
    kat = bytes.fromhex(b[P.name]["sk"])
    kat_pk = M.keygen(P, kat[:32]).pk
    lacks = _mce_key(P, bytes.fromhex(_MCE_LACKS_ZERO))
    assert zero_position(P, lacks[1]) is None and zero_position(P, kat) is not None
    by = {"A": lacks, "K": (kat_pk, kat), "B": (kat_pk, kat[:-P.n // 8] + bytes(P.n // 8))}
    return [by[c] for c in served]


@pytest.mark.parametrize("served,fault,decaps,on", [
    ("AAK", "", (24, 24), [2, 2]),                 # both lack 0: a third key has it
    ("AAK", "avx2-any-weight", (22, 24), [2, 2]),
    ("AK", "avx2-any-weight", (22, 24), [1, None]),  # the other audit key has it
    ("A", "avx2-any-weight", (20, 20), [])])        # none has it: not applicable
def test_mceliece_audit_zero_element_cases_go_through_zero(tmp_path, served, fault, decaps, on):
    """A decoder that evaluates the locator on the whole field (the AVX2 ones)
    without its weight check is seen only through the support's zero element:
    any other weight t-1 error gets a spurious root at 0, and is rejected
    anyway. A key whose support lacks 0 (15% of mceliece348864 keys) has
    those cases built on a key that has it, never on another element."""
    from pq_verify.mceliece_audit import ZERO_CASES
    r = _mce_audit(_mceliece_shim(tmp_path, "mceliece348864", fault, _mce_keys(served)),
                   "mceliece348864")
    assert r["detail"]["keyGen"] == (10, 10) and r["detail"]["decaps"] == decaps
    if fault:
        assert [f["case"] for f in r["failures"]] == [
            f"key {k}: {ZERO_CASES[1]}"
            + (f", built on key {j} (key {k}'s support lacks 0)" if j else "")
            + " (expected: rejected)" for k, j in enumerate(on)]
    if on:
        assert not r["not_applicable"]
    else:                                    # the audit says so, and passes nothing in their place
        assert r["not_applicable"]["decaps"][0] == 4 and r["verified"]
        assert "no key had the zero element in its support" in r["not_applicable"]["decaps"][1]


def test_mceliece_audit_checks_a_drawn_key_before_using_it(tmp_path):
    """The key drawn for the zero element is regenerated from its seed first:
    one keyGen's checks refuse fails those cases, and says why."""
    from pq_verify.mceliece_audit import ZERO_CASES
    r = _mce_audit(_mceliece_shim(tmp_path, "mceliece348864", keys=_mce_keys("AAB")),
                   "mceliece348864")
    assert r["detail"]["keyGen"] == (10, 10) and r["detail"]["decaps"] == (20, 24)
    assert [f["case"] for f in r["failures"]] == [f"key {k}: {c}" for k in (0, 1)
                                                  for c in ZERO_CASES]
    assert all("key 2, drawn for its zero element, fails keyGen's checks: private key s"
               in f["detail"] for f in r["failures"])


# A mceliece348864f seed whose key's pivots are trivial (the pinned KAT
# key's are not).
_MCE_TRIVIAL_PIVOTS = "bacc698ff142021a9cd027519d0dc6947c09d9d6b9c1fd5b7ed636a1966f55c1"


def _mce_f_keys(served):
    """mceliece348864f. 'T': a key whose pivots are trivial; 'N': the KAT key,
    whose pivots are not; 'S': T with s zeroed, which keyGen's checks refuse."""
    from pq_verify import mceliece as M
    P = M.Params("mceliece348864f")
    b, _ = M.load_vectors()
    kat = bytes.fromhex(b[P.name]["sk"])
    t = _mce_key(P, bytes.fromhex(_MCE_TRIVIAL_PIVOTS))
    c = [int.from_bytes(sk[32:40], "little") for sk in (t[1], kat)]
    assert c[0] == 0xFFFFFFFF != c[1]
    by = {"T": t, "N": (M.keygen(P, kat[:32]).pk, kat),
          "S": (t[0], t[1][:-P.n // 8] + bytes(P.n // 8))}
    return [by[ch] for ch in served]


@pytest.mark.parametrize("served,fault,keygen,na", [
    ("TTN", "no-pivots", (9, 10), 0),   # key 0's pivots trivial: key 1 redrawn past T
    ("TTN", "", (10, 10), 0),
    ("TSN", "", (9, 10), 0),            # a key passed over is checked, and kept failing
    ("T", "no-pivots", (10, 10), 1)])   # the library repeats a trivial key
def test_mceliece_audit_f_variant_keys_show_their_pivots(tmp_path, served, fault, keygen, na):
    """An f-variant key whose pivots are trivial (about 29% of keys) stores
    the c a library that never records pivots stores too. With key 0's
    trivial, key 1 is redrawn until its are not, so that bug is seen."""
    r = _mce_audit(_mceliece_shim(tmp_path, "mceliece348864f", fault, _mce_f_keys(served)),
                   "mceliece348864f")
    assert r["detail"]["keyGen"] == keygen, r["failures"]
    assert r["detail"]["decaps"] == (24, 24) and r["detail"]["encaps"] == (6, 6)
    if fault:
        assert [f["case"] for f in r["failures"]] == (
            ["key 1: private key c = regenerated"] if keygen[0] < keygen[1] else [])
    if served == "TSN":
        assert [f["case"] for f in r["failures"]] == ["key 1: private key s = regenerated"]
    assert (r["not_applicable"].get("keyGen") or [0])[0] == na
    if na:
        assert "the library returned the same key again" in r["not_applicable"]["keyGen"][1]


def test_mceliece_symbols_tell_f_variants_apart():
    from pq_verify.mceliece_audit import resolve_symbols
    exported = [f"PQCLEAN_MCELIECE{s}_CLEAN_crypto_kem_{r}" for s in ("348864", "348864F")
                for r in ("keypair", "enc", "dec")]
    exported += [f"OQS_KEM_classic_mceliece_{s}_{r}" for s in ("348864", "348864f")
                 for r in ("keypair", "encaps", "decaps")]
    f, amb = resolve_symbols(exported, "mceliece348864", prefix="PQCLEAN_")
    assert not amb and f["dec"] == "PQCLEAN_MCELIECE348864_CLEAN_crypto_kem_dec"
    f, amb = resolve_symbols(exported, "mceliece348864f", prefix="OQS_")
    assert not amb and f["enc"] == "OQS_KEM_classic_mceliece_348864f_encaps"
    f, amb = resolve_symbols(exported, "mceliece348864f")
    assert set(amb) == {"keypair", "enc", "dec"}          # PQClean and liboqs: refused


def test_mceliece_cli_gates_its_inputs(tmp_path):
    from pq_verify.cli import main
    with contextlib.redirect_stdout(io.StringIO()) as out:
        assert main(["--audit-mceliece", "x.so", "mceliece1"]) == 2
        assert main(["--mceliece-symbol", "keypair=x"]) == 2
    assert "unknown parameter set" in out.getvalue()
    assert "--mceliece-symbol does nothing without --audit-mceliece" in out.getvalue()


def test_mceliece_vendor_rows_and_mutants_are_well_formed_and_published():
    import re
    from pq_verify.mceliece import SETS
    mod, root = _vendor_audit()
    rows = mod.load_mceliece_table()
    assert {r["build"] for r in rows} == set(mod.MCE_BUILDS)
    for row in rows:
        assert re.fullmatch(r"[0-9a-f]{40}", row["commit"]), row["library"]
        assert set(row["results"]) == set(row["sets"]) and set(row["sets"]) <= set(SETS)
        for ps in row["sets"]:
            assert set(row["results"][ps]) <= set(mod.MCE_STAGES), ps
        assert row["mutants"]
        for m in row["mutants"]:
            assert m["set"] in row["sets"], m["name"]
            assert m["fails"] and set(m["fails"]) <= set(row["results"][m["set"]]), m["name"]
    text = (root / "AUDITS.md").read_text()
    published = text.split(mod.MCE_BEGIN, 1)[1].split(mod.MCE_END, 1)[0].strip()
    assert published == mod.mceliece_markdown(rows).strip(), (
        "AUDITS.md is out of date: paste the Classic McEliece table from "
        "`python3 tools/vendor_audit.py --markdown` between the vendor-audits-mceliece markers")


# ─────────────────────────── HQC (the code layer) ───────────────────────────
# HQC's standard is not final: its own track. --hqc holds pq-verify's reference
# to the submitters' generator polynomials and their decoders' answers;
# --audit-hqc is exercised through a shim whose six entry points call back
# into the reference, with faults planted in the callbacks.

def test_hqc_reference_reproduces_the_submitters_decoders():
    from pq_verify.hqc import pqverify_hqc
    with _isolated_degraded(), contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_hqc()
    assert r["verified"] and r["total"] == 61, r["failures"]
    assert r["detail"]["HQC-1 (v5)"] == (10, 10) and r["detail"]["HQC-5 (next)"] == (10, 10)
    assert r["track"] == "hqc" and "not final" in r["standard"]


def test_hqc_field_refuses_a_generator_of_the_wrong_order():
    """x has order 51 modulo the next profile's x^8+x^4+x^3+x+1: exp/log tables
    built on it would be silently wrong."""
    from pq_verify.hqc import Field
    with pytest.raises(ValueError, match="order 51"):
        Field(0x11B, 0x02)
    assert Field(0x11B, 0x03).exp[255] == 1 and Field(0x11D, 0x02).exp[255] == 1


def test_hqc_built_vectors_are_what_they_claim():
    from pq_verify import hqc as H
    C, s = H.Code("HQC-1"), H.Stream("test")
    for m in (1, 7, 14):
        e = H.defective_errors(C, s, C.delta, m)
        assert len(e) == C.delta and all(e.values())
        assert H.hankel_minor(C, e, m) == 0
        msg = s.bytes(C.k)
        assert C.rs_decode(H.apply_errors(C.rs_encode(msg), e)) == msg
    assert C.rs_decode(H.apply_errors(C.rs_encode(bytes(C.k)),
                                      H.random_errors(C, s, C.delta + 1))) != bytes(C.k)
    # between two codewords: distance k to the first, 192 - k to the second
    blk = H.between(C, 0x93, 0x05, 95, s)
    Y = C.correlations(blk)
    assert -Y[0x13] == 384 - 2 * 95 and Y[0x05] == 384 - 2 * (192 - 95)
    assert C.rm_decode_block(blk) == 0x93
    # equidistant: the lower index wins, as the submitters' code decides
    assert C.rm_decode_block(H.between(C, 0x40, 0x21, 96, s)) == 0x21
    Y = C.correlations([H.inversion_word()])
    best = max(abs(v) for v in Y)
    assert (128 - best) // 2 == 54 and sum(abs(v) == best for v in Y) == 14


_HQC_KEEP = []
_HQC_NS = {"HQC-1": "PQCLEAN_HQC128_CLEAN", "HQC-3": "PQCLEAN_HQC192_CLEAN",
           "HQC-5": "PQCLEAN_HQC256_CLEAN"}


def _hqc_shim(tmp_path, name="HQC-1", fault=""):
    """An HQC code layer over pq-verify's reference. Faults: tie-high (ties to
    the highest index), drop-copy (one copy not summed), cap (the submitters'
    AVX2 search width, 1 << (5 + copies / 2)), sign-flip (every answer the
    complementary codeword), defective-chain (wrong whenever a leading Hankel
    minor of the errors vanishes), overflow (one byte past the output),
    next-profile (encodes the other code)."""
    import ctypes as C, shutil, subprocess
    from pq_verify import hqc as H
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    root = pathlib.Path(__file__).resolve().parent.parent
    so = tmp_path / f"libhqc{len(list(tmp_path.glob('*.so')))}.so"
    subprocess.run(["gcc", "-O1", "-fPIC", "-shared", f"-DPQV_NS={_HQC_NS[name]}",
                    "-o", str(so), str(root / "tests" / "data" / "hqc_shim.c")],
                   check=True, capture_output=True)
    lib = C.CDLL(str(so))
    R = H.Code(name)
    E = H.Code(name, "next") if fault == "next-profile" else R

    def rm_block(copies):
        if fault == "sign-flip":
            return R.rm_decode_block(copies) ^ 0x80
        if fault not in ("tie-high", "drop-copy", "cap"):
            return R.rm_decode_block(copies)
        Y = R.correlations(copies[:-1] if fault == "drop-copy" else copies)
        best = max(abs(v) for v in Y)
        tied = [i for i, v in enumerate(Y) if abs(v) == best]
        u = tied[-1] if fault == "tie-high" else tied[0]
        cap = 1 << (5 + R.copies // 2)
        if fault == "cap" and best // 2 > cap:
            u = next(i for i, v in enumerate(Y) if abs(v) // 2 > cap)
        return u | (0x80 if Y[u] < 0 else 0)

    def rs_decode(word):
        m = R.rs_decode(word)
        if m is not None and fault == "defective-chain":
            e = {p: a ^ b for p, (a, b) in enumerate(zip(word, R.rs_encode(m))) if a != b}
            if any(H.hankel_minor(R, e, j) == 0 for j in range(1, len(e))):
                return bytes(R.k)
        return m if m is not None else bytes(R.k)

    @C.CFUNCTYPE(None, C.c_int, C.c_void_p, C.c_void_p)
    def cb(role, out, inp):
        if role == 0:
            res = E.rs_encode(C.string_at(inp, R.k))
        elif role == 1:
            res = rs_decode(C.string_at(inp, R.n1)) + (b"\x00" if fault == "overflow" else b"")
        elif role == 2:
            res = E.rm_encode(C.string_at(inp, R.n1))
        elif role == 3:
            res = bytes(rm_block(b) for b in R.blocks(C.string_at(inp, R.word_bytes)))
        elif role == 4:
            res = E.code_encode(C.string_at(inp, R.k))
        else:
            sym = bytes(rm_block(b) for b in R.blocks(C.string_at(inp, R.word_bytes)))
            res = rs_decode(sym)
        C.memmove(out, res, len(res))
    lib.pqvtest_hqc_register(cb)
    _HQC_KEEP.extend([lib, cb])
    return str(so)


def _hqc_audit(so, name="HQC-1", **kw):
    from pq_verify.hqc_audit import pqverify_audit_hqc
    with _isolated_degraded(), contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_audit_hqc(so, name, verbose=True, seed="test", **kw)
    return r, out.getvalue()


def test_hqc_audit_verifies_a_correct_decoder(tmp_path):
    r, _ = _hqc_audit(_hqc_shim(tmp_path))
    assert r["verified"], r["failures"]
    assert r["detail"] == {"encode": (18, 18), "rm-decode": (414, 414),
                           "rm-symmetry": (391, 391), "rs-decode": (28, 28),
                           "code-decode": (9, 9), "bounds": (138, 138)}
    assert r["rm_symmetry"] == {"rounds": 8, "ties_skipped": 23}
    assert r["symbols"]["rm_decode"] == "PQCLEAN_HQC128_CLEAN_reed_muller_decode"
    assert r["track"] == "hqc" and r["seed"] == "test" and not r["not_exported"]


@pytest.mark.parametrize("fault,stage,says", [
    ("tie-high", "rm-decode", "tie broken differently"),
    ("drop-copy", "rm-decode", "not maximum likelihood"),
    ("defective-chain", "rs-decode", "Hankel minor"),
    ("overflow", "bounds", "outside its 16-byte output"),
    ("next-profile", "encode", "--hqc-profile next")])
def test_hqc_audit_catches_each_planted_fault(tmp_path, fault, stage, says):
    r, _ = _hqc_audit(_hqc_shim(tmp_path, fault=fault))
    p, t = r["detail"][stage]
    assert not r["verified"] and p < t, (fault, r["detail"])
    said = [f["case"] + ": " + f["detail"] for f in r["failures"] if f["stage"] == stage]
    assert any(says in x for x in said), said[:5]


@pytest.mark.parametrize("name,rm,code", [("HQC-1", (408, 414), (7, 9)),
                                          ("HQC-5", (536, 540), (7, 9))])
def test_hqc_audit_sees_the_avx2_search_width(tmp_path, name, rm, code):
    """The AVX2 decoder's peak search stops at 1 << (5 + copies / 2): 64 for
    three copies, 128 for five, below the 96 / 160 a second peak can reach.
    Blocks inside the radius whose wrong peak clears it and has the lower
    index come back wrong; random noise essentially never makes one."""
    r, _ = _hqc_audit(_hqc_shim(tmp_path, name, fault="cap"), name)
    assert r["detail"]["rm-decode"] == rm and r["detail"]["code-decode"] == code
    assert r["detail"]["rs-decode"][0] == r["detail"]["rs-decode"][1]
    assert all("flips from" in f["case"] or f["stage"] == "code-decode"
               for f in r["failures"])


def test_hqc_symmetries_are_symmetries_of_the_code():
    """Each drawn symmetry (an affine map of the position bits, a codeword
    added, the copies permuted) maps every codeword onto the codeword of the
    symbol it claims, for three copies and for five."""
    from pq_verify import hqc as H
    s = H.Stream("symmetry test")
    for name in ("HQC-1", "HQC-5"):
        C = H.Code(name)
        for _ in range(12):
            g = H.Symmetry(C, s)
            assert sorted(g.to) == list(range(128))        # a permutation of positions
            images = {g.symbol(b) for b in range(256)}
            assert len(images) == 256                       # and of symbols
            for b in range(256):
                assert g.block([C.codeword(b)] * C.copies) == [C.codeword(g.symbol(b))] * C.copies


def test_hqc_reference_decoder_commutes_with_the_symmetries():
    from pq_verify import hqc as H
    C = H.Code("HQC-3")
    s = H.Stream("symmetry test")
    words = H.suite(C, H.Stream("symmetry test vectors"))["rm_decode"]
    blocks = [b for w, _, _ in words for b in C.blocks(w)]
    live = [b for b in blocks if not H.tied(C, b)]
    assert 0 < len(live) < len(blocks)                       # the suite has ties too
    for b in live[::4]:
        g = H.Symmetry(C, s)
        assert C.rm_decode_block(g.block(b)) == g.symbol(C.rm_decode_block(b))


@pytest.mark.parametrize("fault,symmetric,rm_ok", [
    ("cap", False, False),        # the AVX2 search width: the answer follows the numbering
    ("drop-copy", False, False),  # one copy not summed: the copies' order matters
    ("tie-high", True, False),    # ties are skipped by design: rm-decode catches it
    ("sign-flip", True, False)])  # a symmetric defect commutes: rm-decode catches it
def test_hqc_rm_symmetry_needs_no_reference_and_has_known_blind_spots(tmp_path, fault,
                                                                      symmetric, rm_ok):
    """rm-symmetry judges the decoder against itself under symmetries of the
    code (Lemma 5 of the cultivation paper, for hard decisions). It certifies
    that the decoder is symmetric, not that it is right."""
    r, out = _hqc_audit(_hqc_shim(tmp_path, fault=fault))
    p, t = r["detail"]["rm-symmetry"]
    assert (p == t) is symmetric, (fault, r["detail"])
    p, t = r["detail"]["rm-decode"]
    assert (p == t) is rm_ok
    if not symmetric:
        said = [f["detail"] for f in r["failures"] if f["stage"] == "rm-symmetry"]
        assert said and all("depends on how the code's positions or codewords are numbered" in x
                            for x in said)
    assert "rm-symmetry: 8 symmetries per block, no reference decoder" in out


def test_hqc_symbols_resolve_across_namings():
    from pq_verify.hqc_audit import resolve_symbols
    roles = ("reed_solomon_encode", "reed_solomon_decode", "reed_muller_encode",
             "reed_muller_decode", "code_encode", "code_decode")
    pqclean = [f"PQCLEAN_HQC{s}_CLEAN_{r}" for s in ("128", "192", "256") for r in roles]
    f, amb = resolve_symbols(pqclean, "HQC-3")
    assert not amb and f["code_decode"] == "PQCLEAN_HQC192_CLEAN_code_decode"
    oqs = [f"PQCHQC_HQC{s}_C_{r}" for s in ("1", "3", "5") for r in roles]
    f, amb = resolve_symbols(oqs, "HQC-5")
    assert not amb and f["rm_decode"] == "PQCHQC_HQC5_C_reed_muller_decode"
    f, amb = resolve_symbols(list(roles), "HQC-1")            # the submitters' own build
    assert not amb and f["rs_decode"] == "reed_solomon_decode"
    f, amb = resolve_symbols(list(roles) + pqclean, "HQC-1")  # two implementations: refused
    assert set(amb) == {"rs_encode", "rs_decode", "rm_encode", "rm_decode",
                        "code_encode", "code_decode"}
    f, amb = resolve_symbols(list(roles) + pqclean, "HQC-1", prefix="PQCLEAN_")
    assert not amb and f["code_encode"] == "PQCLEAN_HQC128_CLEAN_code_encode"


def test_hqc_cli_gates_its_inputs():
    from pq_verify.cli import main
    with contextlib.redirect_stdout(io.StringIO()) as out:
        assert main(["--audit-hqc", "x.so", "HQC-2"]) == 2
        assert main(["--hqc-symbol", "rm_decode=x"]) == 2
        assert main(["--hqc-profile", "next"]) == 2
        assert main(["--audit-hqc", "x.so", "hqc-128", "--hqc-symbol", "bogus=x"]) == 2
    text = out.getvalue()
    assert "unknown HQC parameter set" in text
    assert "--hqc-symbol does nothing without --audit-hqc" in text
    assert "--hqc-profile does nothing without --audit-hqc" in text
    assert "bad --hqc-symbol" in text


def test_hqc_vendor_rows_and_mutants_are_well_formed_and_published():
    import re
    from pq_verify.hqc import SETS, PROFILES
    mod, root = _vendor_audit()
    rows = mod.load_hqc_table()
    assert {r["build"] for r in rows} <= set(mod.HQC_BUILDS)
    for row in rows:
        assert re.fullmatch(r"[0-9a-f]{40}", row["commit"]), row["library"]
        assert row["profile"] in PROFILES and row["seed"]
        assert set(row["results"]) == set(row["sets"]) and set(row["sets"]) <= set(SETS)
        for ps in row["sets"]:
            assert set(row["results"][ps]) <= set(mod.HQC_STAGES), ps
        for m in row.get("mutants", []):
            assert m["set"] in row["sets"], m["name"]
            assert m["fails"] and set(m["fails"]) <= set(row["results"][m["set"]]), m["name"]
            # a recorded blind spot: a stage that must still pass the mutant
            assert set(m.get("passes", [])) <= set(row["results"][m["set"]]) - set(m["fails"])
    assert any(r.get("mutants") for r in rows)
    blind = {m["name"] for r in rows for m in r.get("mutants", []) if "rm-symmetry" in m.get("passes", [])}
    assert len(blind) == 2, blind      # the tie rule, and a symmetric defect
    text = (root / "AUDITS.md").read_text()
    published = text.split(mod.HQC_BEGIN, 1)[1].split(mod.HQC_END, 1)[0].strip()
    assert published == mod.hqc_markdown(rows).strip(), (
        "AUDITS.md is out of date: paste the HQC table from "
        "`python3 tools/vendor_audit.py --markdown` between the vendor-audits-hqc markers")


# ----------------------------------------------------------------------
# --audit-mceliece --constant-time: Encaps and Decaps under memcheck.
# tests/data/ct_mceliece_shim.c is a fake KEM with mceliece348864's sizes,
# a sampler that rejection-samples its own randomness, and planted leaks.
# ----------------------------------------------------------------------

def _ct_mce(tmp_path, define=None):
    import shutil, subprocess
    from pq_verify.ct_audit import available
    from pq_verify.mceliece_audit import VendorMcEliece, constant_time
    why = available()
    if why:
        pytest.skip(why)
    root = pathlib.Path(__file__).resolve().parent.parent
    so = tmp_path / f"ctmce_{define or 'clean'}.so"
    subprocess.run([shutil.which("cc") or "gcc", "-O1", "-fPIC", "-shared",
                    *([f"-D{define}"] if define else []), "-o", str(so),
                    str(root / "tests" / "data" / "ct_mceliece_shim.c")],
                   check=True, capture_output=True)
    v = VendorMcEliece(str(so), "mceliece348864", symbols={
        "keypair": "shim_mce_keypair", "enc": "shim_mce_enc", "dec": "shim_mce_dec"})
    return constant_time(v)


def test_mceliece_constant_time_lists_the_sampler_and_passes_a_clean_library(tmp_path):
    """The sampler's branch on its own fresh randomness is listed, not
    judged: rejection sampling, which the submitters declassify."""
    r = _ct_mce(tmp_path)
    assert r["stages"] == {"encaps": (1, 1), "decaps": (1, 1)}, r["leaks"]
    assert [(s["kind"], s["function"]) for s in r["sampling"]["encaps"]] == [
        ("branch on a secret", "sample")]
    assert not r["sampling"]["decaps"] and "keyGen" in r["not_applicable"]


@pytest.mark.parametrize("define,op,kind,fn", [
    ("LEAK_ENC_BRANCH", "encaps", "branch on a secret", "shim_mce_enc"),
    ("LEAK_DEC_BRANCH", "decaps", "branch on a secret", "shim_mce_dec"),
    ("LEAK_DEC_INDEX", "decaps", "secret used as a memory address", "shim_mce_dec")])
def test_mceliece_constant_time_catches_leaks_outside_the_sampler(tmp_path, define, op,
                                                                  kind, fn):
    r = _ct_mce(tmp_path, define)
    assert r["stages"][op] == (0, 1)
    assert (kind, fn) in [(l["kind"], l["function"]) for l in r["leaks"][op]]


def test_mceliece_constant_time_refuses_randomness_it_does_not_control(tmp_path):
    """Encapsulation that draws nothing through the driver's randombytes()
    was not checked with its randomness secret: unavailable, never a pass."""
    from pq_verify.ct_audit import Unavailable
    with pytest.raises(Unavailable, match="no randomness through the driver"):
        _ct_mce(tmp_path, "NO_RNG")


def test_mceliece_constant_time_classifies_only_with_symbols():
    """A report counts as the sampler's only when it sits in the library
    function that drew the randomness; without symbols nothing is excused."""
    from pq_verify.ct_audit import _classify
    lib = "/lib/x.so"
    drew = [("randombytes", "/drv"), ("gen_e", lib), ("enc", lib)]
    errs = [("UninitCondition", [("gen_e", lib), ("enc", lib)], drew),
            ("UninitValue", [("syndrome", lib), ("enc", lib)], drew),
            ("UninitCondition", [("??", lib)], [("randombytes", "/drv"), ("??", lib)]),
            ("UninitCondition", [("dec", lib)], [("main", "/drv")])]
    leaks, sampling = _classify(errs, lib)
    assert sampling == {("UninitCondition", "gen_e"): 1}
    assert set(leaks) == {("UninitValue", "syndrome"), ("UninitCondition", "??"),
                          ("UninitCondition", "dec")}


def test_mceliece_constant_time_unavailable_is_a_finding():
    """Asked for and not run is listed, and is not a pass. Nor is it a fault
    found: everything else passing, the audit could not verify. It read
    FINDINGS PRESENT."""
    from pq_verify.report import to_json_mceliece_audit
    doc = to_json_mceliece_audit({"verified": False, "passed": 40, "total": 41,
                                  "detail": {"keyGen": (10, 10), "encaps": (6, 6),
                                             "decaps": (24, 24), "ct:unavailable": (0, 1)},
                                  "outcomes": {"keyGen": "pass", "encaps": "pass",
                                               "decaps": "pass",
                                               "ct:unavailable": "cannot_check"},
                                  "constant_time": {"unavailable": "valgrind is not installed"}},
                                 param_set="mceliece348864")
    assert doc["findings"] == ["constant time: requested but could not run "
                               "(valgrind is not installed)"]
    assert (doc["status"], doc["verified"]) == ("CANNOT VERIFY", False)
    assert doc["outcomes"]["ct:unavailable"] == "cannot_check"
    assert "constant_time_checked" not in doc.get("side_channel", {})


# ----------------------------------------------------------------------
# --audit-mceliece through pq_verify.verdict: each fault injected into the
# route, and the status and exit code it must give. The documented contract
# (README, "Exit status"): 0 verified, 1 a task found problems or could not
# verify, 2 bad input.
# ----------------------------------------------------------------------

def _mce_cli(tmp_path, so, *more):
    """--audit-mceliece on the shim through the CLI, in this process (its
    entry points are Python callbacks): (exit code, output, JSON report)."""
    import json
    out = tmp_path / "mce.json"
    _IN_PROCESS_SHIMS.add(so)
    with _isolated_degraded():
        code, text = _cli("--audit-mceliece", so, "mceliece348864", "--json", str(out), *more)
    return code, text, json.loads(out.read_text())


def _no_valgrind(v):
    from pq_verify import ct_audit
    raise ct_audit.Unavailable("valgrind is not installed")


def test_mceliece_audit_that_could_not_check_constant_time_cannot_verify(tmp_path, monkeypatch):
    """Everything else passing, and constant time asked for and not run: it
    read FINDINGS PRESENT, though nothing was found. CANNOT VERIFY, exit 1,
    the reason kept. Its scope said that every case had run."""
    from pq_verify import mceliece_audit
    monkeypatch.setattr(mceliece_audit, "constant_time", _no_valgrind)
    code, text, doc = _mce_cli(tmp_path, _mceliece_shim(tmp_path, "mceliece348864"),
                               "--constant-time")
    assert code == 1, text
    assert (doc["status"], doc["verified"]) == ("CANNOT VERIFY", False)
    assert doc["findings"] == ["constant time: requested but could not run "
                               "(valgrind is not installed)"]
    assert doc["outcomes"] == {"ct:unavailable": "cannot_check", "decaps": "pass",
                               "encaps": "pass", "keyGen": "pass"}
    assert "RESULT: 40/41 — CANNOT VERIFY" in text
    assert "SCOPE: partial: 41 checked; 1 not run (check(s) that could not be made)" in text


def test_mceliece_audit_with_a_required_stage_that_never_ran_is_not_verified(tmp_path,
                                                                              monkeypatch):
    """No path in the audit drops a stage today; this injects one. Counted on
    what ran, the audit verified without Encaps. It names the stages it
    requires, so one that never ran is not run: CANNOT VERIFY, exit 1."""
    from pq_verify import mceliece_audit
    real = mceliece_audit.run

    def without_encaps(v):
        T = real(v)
        T.detail.pop("encaps")
        return T
    monkeypatch.setattr(mceliece_audit, "run", without_encaps)
    so = _mceliece_shim(tmp_path, "mceliece348864")
    r = _mce_audit(so, "mceliece348864")
    assert r["verified"] is False and r["status"] == "CANNOT VERIFY", r["detail"]
    code, text, doc = _mce_cli(tmp_path, so)
    assert code == 1 and doc["status"] == "CANNOT VERIFY", text
    assert doc["outcomes"]["encaps"] == "not_run"
    assert (doc["scope"]["complete"], doc["scope"]["not_run"]) == (False, 1)
    assert doc["findings"] == ["cannot verify: Classic McEliece: stage encaps was not "
                               "run, so it was not checked"]
    assert "FAIL  encaps   not run" in text


@pytest.mark.parametrize("ps, keys, stage, why", [
    ("mceliece348864f", lambda: _mce_f_keys("T"), "keyGen", "the pivots record"),
    ("mceliece348864", lambda: _mce_keys("A"), "decaps", "no key had the zero element"),
], ids=["keyGen", "decaps"])
def test_mceliece_cases_that_do_not_apply_do_not_hide_a_stage_that_never_ran(
        tmp_path, monkeypatch, ps, keys, stage, why):
    """Some of the stage's cases do not apply to these keys. Without the
    others the audit was VERIFIED, the stage not applicable: its other
    checks had not run."""
    from pq_verify import mceliece_audit
    so = _mceliece_shim(tmp_path, ps, keys=keys())
    r = _mce_audit(so, ps)
    assert (r["status"], r["outcomes"][stage]) == ("VERIFIED", "pass"), r["failures"]
    assert why in r["not_applicable"][stage][1]
    real = mceliece_audit.run

    def without_it(v):
        T = real(v)
        T.detail.pop(stage)
        return T
    monkeypatch.setattr(mceliece_audit, "run", without_it)
    r = _mce_audit(so, ps)
    assert (r["status"], r["verified"]) == ("CANNOT VERIFY", False)
    assert r["outcomes"][stage] == "not_run" and why in r["not_applicable"][stage][1]


def test_mceliece_audit_keeps_a_finding_beside_a_check_it_could_not_make(tmp_path,
                                                                         monkeypatch):
    """A fault found stands when a check beside it could not run: FINDINGS
    PRESENT, both listed."""
    from pq_verify import mceliece_audit
    monkeypatch.setattr(mceliece_audit, "constant_time", _no_valgrind)
    code, text, doc = _mce_cli(tmp_path, _mceliece_shim(tmp_path, "mceliece348864",
                                                        "repeat-e"), "--constant-time")
    assert code == 1 and doc["status"] == "FINDINGS PRESENT", text
    assert doc["outcomes"]["encaps"] == "fail"
    assert doc["outcomes"]["ct:unavailable"] == "cannot_check"
    assert [f for f in doc["findings"] if f.startswith("Classic McEliece: stage encaps:")]
    assert [f for f in doc["findings"] if "requested but could not run" in f]


def test_mceliece_audit_that_stopped_cannot_verify(tmp_path, monkeypatch):
    """An audit that raised, crashed or timed out in its child counts nothing
    it did not finish: CANNOT VERIFY, exit 1, the reason kept."""
    from pq_verify import cli
    monkeypatch.setattr(cli, "_isolated", lambda *a, **k: (
        None, None, "the audit raised ValueError: injected"))
    code, text, doc = _mce_cli(tmp_path, _mceliece_shim(tmp_path, "mceliece348864"))
    assert code == 1 and (doc["status"], doc["verified"]) == ("CANNOT VERIFY", False), text
    assert doc["findings"] == ["cannot verify: the audit raised ValueError: injected"]
    assert doc["outcomes"] == {} and doc["stages"] == {}


@pytest.mark.parametrize("break_it, why", [
    (lambda r: r.pop("outcomes"), "the audit's result carries no stage outcomes"),
    (lambda r: r["outcomes"].update(encaps="passed"), "not an outcome, for stage(s) encaps"),
    (lambda r: r["detail"].update(decaps=(23, 24)), "stage decaps is a pass at 23/24"),
    (lambda r: r["outcomes"].pop("keyGen"), "stage keyGen has no outcome"),
], ids=["no outcomes", "not an outcome", "counts disagree", "stage without outcome"])
def test_a_mceliece_report_that_disagrees_with_its_checks_cannot_verify(break_it, why):
    """A result without its outcomes, or one whose outcomes and counts
    disagree, is a pq-verify defect: never VERIFIED, and the report says
    why. The report trusted the result's own `verified`."""
    import copy
    from pq_verify.report import to_json_mceliece_audit
    r = {"verified": True, "passed": 40, "total": 40,
         "detail": {"keyGen": (10, 10), "encaps": (6, 6), "decaps": (24, 24)},
         "outcomes": {"keyGen": "pass", "encaps": "pass", "decaps": "pass"}}
    control = to_json_mceliece_audit(copy.deepcopy(r), param_set="mceliece348864")
    assert (control["status"], control["findings"]) == ("VERIFIED", [])
    break_it(r)
    doc = to_json_mceliece_audit(r, param_set="mceliece348864")
    assert (doc["status"], doc["verified"]) == ("CANNOT VERIFY", False)
    assert [f for f in doc["findings"] if why in f], doc["findings"]
    assert doc["summary"]["findings"] == len(doc["findings"])


def test_constant_time_flag_names_every_audit_it_runs_with():
    code, out = _cli("--constant-time", "--acvp")
    assert code == 2 and "--audit-kem, --audit-dsa, --audit-fndsa or --audit-mceliece" in out


def test_mceliece_ct_vendor_rows_and_mutants_are_well_formed():
    mod, _ = _vendor_audit()
    for row in mod.load_mceliece_table():
        assert set(row["ct"]) == set(row["sets"]), row["library"]
        for ps in row["sets"]:
            assert set(row["ct"][ps]) == {"ct:encaps", "ct:decaps"}
        for m in row.get("ct_mutants", []):
            assert m["set"] in row["sets"] and m["fails"]
            assert set(m["fails"]) <= {"ct:encaps", "ct:decaps"}, m["name"]


# ----------------------------------------------------------------------
# DQBF (docs/DQBF.md). Through 2.13.0 the pipeline turned clauses into XOR
# equations with unconstrained fresh variables and solved for one
# assignment of every variable, universals included: it decided neither
# the clauses nor the quantifiers. pq_verify/dqbf.py decides a DQBF
# exactly, and every answer carries a certificate that a checker separate
# from the solver verifies.
# ----------------------------------------------------------------------

import itertools as _it
import random as _random


def _dqbf():
    from pq_verify import dqbf
    return dqbf


def _skolem_brute(f):
    """True iff some choice of Skolem functions (truth tables over each
    existential's dependencies) satisfies every constraint on every
    assignment of the universals. Written apart from pq_verify.dqbf."""
    deps = {x: [u for u in f.universals if u in f.existentials[x]] for x in f.order}
    slots = [(x, t) for x in f.order for t in _it.product((0, 1), repeat=len(deps[x]))]
    for bits in _it.product((0, 1), repeat=len(slots)):
        table = dict(zip(slots, bits))
        ok = True
        for sig in _it.product((0, 1), repeat=len(f.universals)):
            val = dict(zip(f.universals, sig))
            for x in f.order:
                val[x] = table[(x, tuple(val[u] for u in deps[x]))]
            if (any(sum(val[v] for v in n) % 2 != p for n, p in f.xors)
                    or any(not any(val[v] == pos for v, pos in c) for c in f.clauses)):
                ok = False
                break
        if ok:
            return True
    return False


def _random_dqbf(rng, n, m, nx, nc, kmax=4, pdep=0.5):
    D = _dqbf()
    f = D.DQBF()
    us = [f"u{i}" for i in range(n)]
    f.forall(*us)
    xs = [f"x{i}" for i in range(m)]
    for x in xs:
        f.exists(x, [u for u in us if rng.random() < pdep])
    allv = us + xs
    for _ in range(nx):
        f.xor(rng.sample(allv, min(rng.randint(1, kmax), len(allv))), rng.randint(0, 1))
    for _ in range(nc):
        f.clause([(v, rng.random() < 0.5)
                  for v in rng.sample(allv, min(rng.randint(1, kmax), len(allv)))])
    return f


def _recheck(f, d):
    """d's certificate, checked again from the formula."""
    D = _dqbf()
    if d.truth is None:
        return True
    if d.method == "affine-skolem":
        return (D.check_affine(f, d.certificate) if d.truth
                else D.check_refutation(f, d.certificate))
    return (D.check_tables(f, d.certificate) if d.truth
            else D.check_expansion_refutation(f, d.certificate))


def test_dqbf_decisions_agree_with_every_choice_of_skolem_functions():
    D = _dqbf()
    rng = _random.Random(20261022)
    seen = set()
    for _ in range(700):
        f = _random_dqbf(rng, rng.randint(0, 3), rng.randint(1, 3), rng.randint(0, 4),
                         0 if rng.random() < 0.35 else rng.randint(1, 5))
        if sum(1 << len(f.existentials[x]) for x in f.order) > 12:
            continue
        d = D.decide(f)
        want = _skolem_brute(f)
        assert d.truth is want, (f.universals, f.existentials, f.xors, f.clauses, d)
        assert D.brute_force(f) is want
        assert _recheck(f, d)
        seen.add((d.method, d.truth))
    assert seen == {("affine-skolem", True), ("affine-skolem", False),
                    ("expansion", True), ("expansion", False)}


def test_dqbf_the_formulas_the_old_pipeline_called_satisfiable_are_false():
    D = _dqbf()
    from pq_verify.core import _PHASE4B_MODULE
    a = D.DQBF().forall("u").exists("x", []).xor(["x", "u"], 0)
    b = D.DQBF().exists("x1").exists("x2")
    for s1, s2 in _it.product((True, False), repeat=2):
        b.clause([("x1", s1), ("x2", s2)])
    _, m = D.parse_module(_PHASE4B_MODULE)
    for f in (a, b, m):
        d = D.decide(f)
        assert d.truth is False and _recheck(f, d) and _skolem_brute(f) is False


def test_dqbf_affine_skolem_and_expansion_agree_beyond_enumeration():
    D = _dqbf()
    rng = _random.Random(7)
    truths = set()
    for _ in range(150):
        n, m = rng.randint(2, 7), rng.randint(3, 10)
        f = D.DQBF()
        us = [f"u{i}" for i in range(n)]
        f.forall(*us)
        xs = [f"x{i}" for i in range(m)]
        for x in xs:
            f.exists(x, [u for u in us if rng.random() < 0.4])
        sol = {x: (rng.randint(0, 1), {u for u in f.existentials[x] if rng.random() < 0.5})
               for x in xs}
        for _ in range(rng.randint(2, 12)):
            E = rng.sample(xs, rng.randint(1, min(5, m)))
            if rng.random() < 0.7:           # planted: holds under sol
                W = set()
                for x in E:
                    W ^= sol[x][1]
                f.xor(E + sorted(W), sum(sol[x][0] for x in E) % 2)
            else:
                f.xor(E + rng.sample(us, rng.randint(0, 2)), rng.randint(0, 1))
        a = D.decide(f)
        e = D._decide_expansion(f, D.MAX_CONFLICTS)
        assert a.method == "affine-skolem" and e.method == "expansion"
        assert a.truth is e.truth and _recheck(f, a)
        truths.add(a.truth)
    assert truths == {True, False}


def test_dqbf_skolem_system_on_the_engine_agrees_with_elimination():
    D = _dqbf()
    core, eng = _all_engines()
    rng = _random.Random(5)
    engines = set()
    for trial in range(120):
        f = _random_dqbf(rng, rng.randint(1, 10), rng.randint(2, 30), rng.randint(1, 40), 0,
                         kmax=5, pdep=0.3)
        a, b = D.decide(f, eng["gf2"]), D.decide(f)
        assert a.truth is b.truth and _recheck(f, a)
        engines.add((a.truth, a.engine))
    f = core._dqbf_planted(seed=3, nu=50, nx=300, ncons=500)
    d = D.decide(f, eng["gf2"])
    assert d.truth is True and d.engine == "libpqv_gf2" and _recheck(f, d)
    engines.add((d.truth, d.engine))
    assert {(True, "libpqv_gf2"), (False, "libpqv_gf2 and elimination")} <= engines


def test_dqbf_an_engine_answer_that_fails_its_check_is_a_defect(monkeypatch):
    D = _dqbf()
    f = D.DQBF().forall("u1", "u2").exists("x", ["u1"]).exists("y", ["u1", "u2"])
    f.xor(["x", "u1"], 1).xor(["x", "y", "u2"], 0)
    real = D._engine_solve
    monkeypatch.setattr(D, "_engine_solve",
                        lambda g, n, eqs: ("sat", [b ^ (i == 0) for i, b in
                                                   enumerate(D._eliminate(n, eqs)[1])]))
    with pytest.raises(D.CertificateError):
        D.decide(f, object())
    monkeypatch.setattr(D, "_engine_solve", lambda g, n, eqs: ("unsat", None))
    with pytest.raises(D.CertificateError):
        D.decide(f, object())
    monkeypatch.setattr(D, "_engine_solve", real)


def test_dqbf_xor_constraints_alone_refute_a_formula_with_clauses():
    D = _dqbf()
    f = D.DQBF().forall(*[f"u{i}" for i in range(25)])
    for i in range(25):
        f.exists(f"x{i}", [f"u{i}"])
    f.xor(["x0", "x1", "u2"], 0)                 # x0+x1 cannot equal u2
    f.clause([(f"x{i}", True) for i in range(25)])
    assert D.route(f) == "cannot-verify"
    d = D.decide(f)
    assert d.truth is False and d.method == "affine-skolem"
    assert D.check_refutation(f, d.certificate)


def test_dqbf_local_expansion_is_the_full_expansion():
    D = _dqbf()
    rng = _random.Random(11)
    for _ in range(200):
        f = _random_dqbf(rng, rng.randint(0, 4), rng.randint(1, 4), rng.randint(0, 3),
                         rng.randint(0, 4), kmax=3)
        if any(sum(1 for v in n if v in f.existentials) > 3 for n, _ in f.xors):
            continue                             # no Tseitin variables to rename
        nv, cnf, copies = D.expand(f)
        full = set()
        for sig in _it.product((0, 1), repeat=len(f.universals)):
            s = dict(zip(f.universals, sig))
            var = lambda x: copies[(x, tuple(s[u] for u in f.deps(x)))]
            for names, p in f.xors:
                vs = [var(x) for x in f.order if x in names]
                par = p ^ (sum(s[u] for u in names & f.uset) % 2)
                for bits in _it.product((0, 1), repeat=len(vs)):
                    if sum(bits) % 2 != par:
                        full.add(frozenset(-v if b else v for v, b in zip(vs, bits)))
            for lits in f.clauses:
                if any(v in f.uset and s[v] == pos for v, pos in lits):
                    continue
                c = frozenset(var(v) if pos else -var(v) for v, pos in lits if v not in f.uset)
                if not any(-l in c for l in c):
                    full.add(c)
        assert {frozenset(c) for c in cnf} == full
        vbound, cbound = D.expansion_size(f)
        assert nv == vbound and len(cnf) <= cbound


def test_cdcl_answers_match_brute_force_and_carry_checked_certificates():
    D = _dqbf()
    rng = _random.Random(3)
    got = set()
    for _ in range(400):
        nv = rng.randint(1, 12)
        cnf = [[v * rng.choice((1, -1)) for v in rng.sample(range(1, nv + 1), min(nv, rng.randint(1, 3)))]
               for _ in range(int(nv * rng.uniform(1.5, 6)))]
        sat, out = D._CDCL(nv, cnf).solve()
        brute = any(all(any(bits[abs(l) - 1] == (l > 0) for l in c) for c in cnf)
                    for bits in _it.product((False, True), repeat=nv))
        assert sat is brute
        if sat:
            assert all(any(out[abs(l)] == (l > 0) for l in c) for c in cnf)
        else:
            assert D.check_rup(nv, cnf, out)
        got.add(sat)
    for nv in (60, 90):                          # beyond brute force: certificates only
        for _ in range(4):
            cnf = [[v * rng.choice((1, -1)) for v in rng.sample(range(1, nv + 1), 3)]
                   for _ in range(int(4.26 * nv))]
            sat, out = D._CDCL(nv, cnf).solve()
            assert (all(any(out[abs(l)] == (l > 0) for l in c) for c in cnf) if sat
                    else D.check_rup(nv, cnf, out))
    assert got == {True, False}


def _naive_rup_check(nv, clauses, proof):
    if not proof or list(proof[-1]):
        return False
    db = [list(c) for c in clauses]
    for lemma in proof:
        if any(type(l) is not int or l == 0 or abs(l) > nv for l in lemma):
            return False
        val, conflict = {}, False
        for l in lemma:
            if val.get(abs(l), l < 0) != (l < 0):
                conflict = True
            val[abs(l)] = l < 0
        changed = not conflict
        while changed and not conflict:
            changed = False
            for c in db:
                if any(abs(x) in val and val[abs(x)] == (x > 0) for x in c):
                    continue
                free = [x for x in c if abs(x) not in val]
                if not free:
                    conflict = True
                    break
                if len(free) == 1:
                    val[abs(free[0])] = free[0] > 0
                    changed = True
        if not conflict:
            return False
        db.append(list(lemma))
    return True


def test_rup_checker_agrees_with_a_naive_checker_on_real_and_tampered_proofs():
    D = _dqbf()
    rng = _random.Random(9)
    outcomes = set()
    for _ in range(600):
        nv = rng.randint(2, 10)
        cnf = [[v * rng.choice((1, -1)) for v in rng.sample(range(1, nv + 1), rng.randint(1, min(3, nv)))]
               for _ in range(int(nv * rng.uniform(2, 7)))]
        sat, out = D._CDCL(nv, cnf).solve()
        if sat:
            proof = [[rng.choice((1, -1)) * rng.randint(1, nv) for _ in range(rng.randint(0, 3))]
                     for _ in range(rng.randint(0, 5))] + [[]]
        else:
            proof = [list(c) for c in out]
            r = rng.random()
            if r < 0.25 and len(proof) > 1:
                del proof[rng.randrange(len(proof) - 1)]
            elif r < 0.5 and len(proof) > 1:
                proof[rng.randrange(len(proof) - 1)] = [rng.choice((1, -1)) * rng.randint(1, nv)
                                                        for _ in range(rng.randint(1, 3))]
            elif r < 0.75:
                cnf = cnf[:rng.randrange(len(cnf))]
        ok = D.check_rup(nv, cnf, proof)
        assert ok is _naive_rup_check(nv, cnf, proof)
        if sat:
            assert not ok, "a refutation of a satisfiable formula was accepted"
        outcomes.add(ok)
    assert outcomes == {True, False}


def test_rup_checker_rejects_malformed_proofs():
    D = _dqbf()
    cnf = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
    sat, proof = D._CDCL(2, cnf).solve()
    assert sat is False and D.check_rup(2, cnf, proof)
    for bad in ([], [[2]], proof[:-1], [[3]] + proof, [[0]] + proof, [[1.0]] + proof,
                [[True]] + proof, (tuple(proof))):
        assert not D.check_rup(2, cnf, bad), bad
    assert not D.check_rup(2, cnf + [[5]], proof)
    for bad in ([[1], 3, []], [[1], None], [[1], "x"], [{1: 2}, []]):
        assert not D.check_rup(2, cnf, bad), bad


def test_dqbf_checkers_reject_malformed_certificates_without_raising():
    D = _dqbf()
    f = D.DQBF().forall("u").exists("x", ["u"]).xor(["x", "u"], 0)
    good = {"x": (0, frozenset({"u"}))}
    assert D.check_affine(f, good)
    for bad in (None, [], {}, {"x": (0,)}, {"x": [0, {"u"}]}, {"x": (2, set())},
                {"x": (True, {"u"})}, {"x": (0, ["u"])}, {"x": (0, {"w"})},
                {"x": (0, {"u"}), "y": (0, set())}):
        assert not D.check_affine(f, bad), bad
    g = D.DQBF().forall("u").exists("x", []).xor(["x", "u"], 0)
    assert D.check_refutation(g, [1])
    for bad in (None, [], [1, 1], [[1]], [1.0], [True], [7], [-1], (1,), [{}]):
        assert not D.check_refutation(g, bad), bad
    h = D.DQBF().forall("u").exists("x", ["u"]).clause([("x", True), ("u", True)])
    assert D.check_tables(h, {"x": {(0,): 1, (1,): 0}})
    for bad in (None, {}, {"x": None}, {"x": {(0,): 1}}, {"x": {(0,): 1, (1,): 2}},
                {"x": {(0,): True, (1,): 0}}, {"x": {(0,): 1, (1,): 0, (2,): 0}},
                {"x": {0: 1, 1: 0}}):
        assert not D.check_tables(h, bad), bad


def test_cdcl_conflict_budget_is_cannot_verify_not_an_answer():
    D = _dqbf()
    f = D.DQBF()                                 # 6 pigeons, 5 holes: false
    p = {(i, j): f"p{i}_{j}" for i in range(6) for j in range(5)}
    for v in p.values():
        f.exists(v)
    for i in range(6):
        f.clause([(p[(i, j)], True) for j in range(5)])
    for j in range(5):
        for a, b in _it.combinations(range(6), 2):
            f.clause([(p[(a, j)], False), (p[(b, j)], False)])
    d = D.decide(f, max_conflicts=3)
    assert d.truth is None and "CANNOT VERIFY" in d.detail
    d = D.decide(f)
    assert d.truth is False and _recheck(f, d)


def test_dqbf_formulas_are_validated():
    D = _dqbf()
    f = D.DQBF().forall("u").exists("x", ["u"])
    for bad in (lambda: f.exists("y", ["x"]), lambda: f.exists("y", ["w"]),
                lambda: f.forall("x"), lambda: f.exists("u"), lambda: f.xor(["x", "z"], 1),
                lambda: f.xor(["x"], 2), lambda: f.xor(["x"], True),
                lambda: f.clause([("z", True)]), lambda: f.forall("")):
        with pytest.raises(D.DQBFError):
            bad()


def test_dqbf_module_parser_is_strict():
    D = _dqbf()
    from pq_verify.core import _PHASE4B_MODULE as M
    name, f = D.parse_module(M)
    assert name == "ntt_verify" and f.universals == ["u1", "u2"]
    bad = [
        M.replace('deps="u1" />', 'dep="u1" />', 1),          # misspelled attribute
        M.replace(' deps="u2"', ''),                           # no deps
        M.replace('deps="u2"', 'deps="x1"'),                   # depends on an existential
        M.replace('parity="1"', 'parity="2"'),
        M.replace('parity="1"', ''),
        M.replace("x1 x3</or>", "x1 x9</or>"),                 # undeclared
        M.replace("x1 x3</or>", "x1 !!x3</or>"),
        M.replace("x1 x3</or>", "</or>"),                      # empty clause
        M.replace("</constraints>", "<and>x1 x2</and></constraints>"),
        M.replace("<vars>", "<vars>stray text"),
        M.replace('<forall vars="u1 u2" />', '<forall vars="u1 u2">u3</forall>'),
        M.replace('id="c4"', 'id="c3"'),                       # duplicate id
        M.replace('<module name="ntt_verify">', '<module>'),
        M.replace("module", "modul"),
        '<!DOCTYPE m [<!ENTITY e "x1">]>' + M.strip(),
        M.replace("</module>", ""),                            # not well-formed
        "<module name='m'><constraints><xor parity='0'>a</xor></constraints><vars/></module>",
        "<module name='m'><vars><forall vars='u'/></vars><vars/></module>",
    ]
    for text in bad:
        assert text.strip() != M.strip()
        with pytest.raises(D.DQBFError):
            D.parse_module(text)


def _dqbf_rows(engines):
    import pq_verify.core as core
    r = core.audit_dqbf_pipeline(engines)
    return r, {t["name"]: t for t in r.tests}


def test_dqbf_self_suite_rows_pass_and_each_can_fail(monkeypatch):
    D = _dqbf()
    core, eng = _all_engines()
    r, rows = _dqbf_rows(eng)
    assert len(rows) == 7 and all(t["passed"] for t in rows.values()), \
        [(n, t["detail"]) for n, t in rows.items() if not t["passed"]]
    assert not r.findings

    def failing(**patches):
        with monkeypatch.context() as m:
            for name, value in patches.items():
                m.setattr(D, name, value)
            r, rows = _dqbf_rows(eng)
        return r, {n for n, t in rows.items() if not t["passed"]}

    real_parse = D.parse_module

    def lenient(text):                          # accepts every variant as the module
        return real_parse(core._PHASE4B_MODULE)
    assert "CFL XML parser" in failing(parse_module=lenient)[1]

    def dropped_dependency(text):
        name, f = real_parse(text)
        f.existentials["x2"] = frozenset({"u1"})
        return name, f
    assert "DQBF conversion" in failing(parse_module=dropped_dependency)[1]

    r, bad = failing(route=lambda f: "affine-skolem")
    assert "Structural routing" in bad and any(x["severity"] == "CRITICAL" for x in r.findings)

    forged = lambda f, mc: D.Decision(False, "expansion", [[]], "forged", "cdcl")
    r, bad = failing(_decide_expansion=forged)
    assert {"Phase 4b module decided", "False formulas refuted"} <= bad

    assert "Tampered certificates rejected" in failing(check_tables=lambda f, t: True)[1]
    assert "Tampered certificates rejected" in failing(check_rup=lambda nv, c, p: True)[1]

    real_engine = D._engine_solve

    def corrupt(gf2, n, eqs):
        out = real_engine(gf2, n, eqs)
        if out and out[0] == "sat" and n > 100:
            out = ("sat", [b ^ (i == 7) for i, b in enumerate(out[1])])
        return out
    r, bad = failing(_engine_solve=corrupt)
    assert bad == {"1000-var DQBF stress"}
    assert any(x["severity"] == "CRITICAL" for x in r.findings)


def test_dqbf_self_suite_without_the_engine_skips_only_the_engine_row():
    r, rows = _dqbf_rows({})
    assert [n for n, t in rows.items() if t.get("skipped")] == ["1000-var DQBF stress"]
    assert all(t["passed"] for n, t in rows.items() if not t.get("skipped"))


# ----------------------------------------------------------------------
# CFL front end (docs/CFL.md). Through 2.13.0 its lexer dropped characters it
# did not know, its parser ended a CONTEXT at REQUIRE's closing brace, its
# "prenex" step stopped at the first nested quantifier, its router searched
# the whole FOL string for a field's name, and its dispatch solved fixed
# systems whatever the specification said.
# ----------------------------------------------------------------------

def _cfl():
    from pq_verify import cfl
    return cfl


def _random_closed_formula(rng, depth=4):
    C = _cfl()
    arity = {"P": 1, "Q": 2, "R": 2}

    def go(d, scope):
        if d == 0 or rng.random() < 0.25:
            name = rng.choice("PQR")
            args = [C.var(rng.choice(scope)) if scope and rng.random() < 0.85
                    else C.const(rng.choice("ab")) for _ in range(arity[name])]
            return C.pred(name, *args)
        op = rng.choice(["not", "and", "or", "implies", "forall", "exists", "forall", "exists"])
        if op in ("forall", "exists"):
            v = rng.choice("xyz")                # names reused: shadowing
            return (op, v, go(d - 1, scope + [v]))
        if op == "not":
            return ("not", go(d - 1, scope))
        return (op, go(d - 1, scope), go(d - 1, scope))

    f = go(depth, [])
    for v in sorted(C.free_vars(f)):
        f = (rng.choice(["forall", "exists"]), v, f)
    return f


def _random_model(rng, f):
    dom = list(range(rng.randint(1, 3)))
    arity = {"P": 1, "Q": 2, "R": 2}
    rels = {}
    for name, k in arity.items():
        pool = list(_it.product(dom + ["a", "b"], repeat=k))
        rels[name] = {t for t in pool if rng.random() < 0.5}
    return dom, rels


def test_cfl_prenex_form_is_equivalent_and_prenex():
    C = _cfl()
    rng = _random.Random(31)
    for _ in range(400):
        f = _random_closed_formula(rng)
        prefix, matrix = C.prenex(f)
        g = C.from_prenex(prefix, matrix)
        assert len({v for _, v in prefix}) == len(prefix), "bound names not apart"
        assert not C.free_vars(g)
        stack = [matrix]
        while stack:
            h = stack.pop()
            assert h[0] not in ("forall", "exists", "implies"), C.show(matrix)
            if h[0] == "not":
                assert h[1][0] == "pred", "negation not on a predicate"
            elif h[0] in ("and", "or"):
                stack.extend(h[1:])
        for _ in range(8):
            dom, rels = _random_model(rng, f)
            assert C.evaluate(f, dom, rels) == C.evaluate(g, dom, rels), (C.show(f), C.show(g))


def test_cfl_qbf_encoding_decided_by_the_dqbf_stage_equals_model_checking():
    C = _cfl()
    D = _dqbf()
    rng = _random.Random(32)
    seen = set()
    for _ in range(120):
        f = _random_closed_formula(rng, depth=3)
        if len(C.prenex(f)[0]) > 3:
            continue
        dom, rels = _random_model(rng, f)
        truth, d = C.decide(f, dom, rels)
        assert d.truth is truth and truth == C.evaluate(f, dom, rels)
        assert _recheck(C.to_qbf(f, dom, rels)[0], d)
        seen.add(truth)
    assert seen == {True, False}


def test_cfl_lexer_reports_positions_and_refuses_what_it_does_not_define():
    C = _cfl()
    toks = C.lex('CONTEXT ( K ) {\n  // a comment\n  DEFINE property <N> { type: "linear"; }\n}')
    assert [t.kind for t in toks][:5] == ["KEYWORD", "(", "IDENT", ")", "{"]
    d = next(t for t in toks if t.value == "DEFINE")
    assert (d.line, d.col) == (3, 3)
    assert toks[-1].kind == "EOF"
    for text, where in (('CONTEXT ( K ) { @ }', "line 1, column 17"),
                        ('CONTEXT ( K ) {\n "open', "line 2, column 2"),
                        ('"a\\b"', "line 1, column 1"),
                        ('CONTEXT ( Kéy )', "line 1, column 12")):
        with pytest.raises(C.CFLError) as e:
            C.lex(text)
        assert e.value.messages[0].startswith(where), e.value.messages


def test_cfl_parser_keeps_what_follows_require_and_reports_positions():
    C = _cfl()
    s = C.parse('CONTEXT ( K ) { REQUIRE Full { N } DEFINE property <N> '
                '{ type: "linear"; field: "GF2"; } }\nCONTEXT ( L ) { }')
    assert [c.name for c in s.contexts] == ["K", "L"]
    assert [d.name for d in s.contexts[0].defines] == ["N"]
    assert s.contexts[0].requires[0].shape() == ("REQUIRE", "Full", ("N",))
    for text, where in (('CONTEXT ( K ) { DEFINE property <N> { type: "x" } }', "line 1, column 49"),
                        ('CONTEXT ( K', "line 1, column 12"),
                        ('CONTEXT ( K ) { REQUIRE Full { A B } }', "line 1, column 34"),
                        ('DEFINE', "line 1, column 1")):
        with pytest.raises(C.CFLError) as e:
            C.parse(text)
        assert e.value.messages[0].startswith(where), e.value.messages


def test_cfl_checker_lists_every_problem():
    C = _cfl()
    text = ('CONTEXT ( K ) {\n'
            '  DEFINE property <N> { type: "cubic"; field: "GF2"; }\n'
            '  DEFINE property <N> { type: "linear"; field: "Z_7"; colour: "red"; }\n'
            '  REQUIRE Partial { M }\n'
            '}\nCONTEXT ( K ) { }')
    with pytest.raises(C.CFLError) as e:
        C.check(C.parse(text))
    msgs = e.value.messages
    for words in ("decides linear constraints, not \"cubic\"", "K.N is defined again",
                  "unknown field \"Z_7\"", "unknown attribute colour", "the only level is Full",
                  "REQUIRE names M", "context K is defined again"):
        assert any(words in m for m in msgs), (words, msgs)
    assert all(m.startswith("line ") for m in msgs)


def test_cfl_required_properties_follow_require():
    C = _cfl()
    props = C.check(C.parse(
        'CONTEXT ( A ) { DEFINE property <X> { type: "linear"; field: "GF2"; } '
        'DEFINE property <Y> { type: "linear"; field: "GF2"; } REQUIRE Full { Y } }'
        'CONTEXT ( B ) { DEFINE property <Z> { type: "cubic"; field: "cubic"; } }'
        'CONTEXT ( E ) { DEFINE property <W> { type: "linear"; field: "Z_3329"; } REQUIRE Full { } }'))
    assert {p.key: p.required for p in props} == {"A.X": False, "A.Y": True, "B.Z": True, "E.W": True}


def test_cfl_round_trip_on_random_specifications():
    C = _cfl()
    rng = _random.Random(33)
    fields = list(C.FIELDS)
    for _ in range(200):
        parts = []
        for c in range(rng.randint(0, 3)):
            items = []
            names = [f"P{i}" for i in range(rng.randint(0, 3))]
            for n in names:
                fld = rng.choice(fields)
                typ = rng.choice(C.TYPES[C.FIELDS[fld]])
                items.append(f'DEFINE property <{n}> {{ type: "{typ}"; field: "{fld}"; }}')
            if names and rng.random() < 0.5:
                items.insert(rng.randrange(len(items) + 1),
                             f'REQUIRE Full {{ {", ".join(rng.sample(names, rng.randint(0, len(names))))} }}')
            parts.append(f"CONTEXT ( C{c} ) {{ {' '.join(items)} }}")
        text = "\n".join(parts)
        ast = C.parse(text)
        assert C.parse(C.to_text(ast)).shape() == ast.shape()
        C.check(ast)


def test_cfl_router_reads_the_parsed_field():
    C = _cfl()
    props = C.check(C.parse(
        'CONTEXT ( GF2_cubic ) { DEFINE property <period_Z_3329> { type: "linear"; field: "Z_8380417"; } }'))
    assert C.route(props[0]) == "Zq32"


def test_cfl_obligations_pass_and_reject_their_corruption():
    core, eng = _all_engines()
    for (ctx, name), (field, check) in core.CFL_OBLIGATIONS.items():
        ok, detail = check(eng)
        assert ok, (ctx, name, detail)
        bad = check(eng, corrupt=True)
        assert bad is not None and not bad[0], (ctx, name, "passed when corrupted")


def test_cfl_dispatch_reports_what_it_cannot_run_or_find():
    import pq_verify.core as core
    C = _cfl()
    props = C.check(C.parse('CONTEXT ( Kyber ) { DEFINE property <NTTCorrect> '
                            '{ type: "linear"; field: "Z_3329"; } }'
                            'CONTEXT ( X ) { DEFINE property <Y> { type: "linear"; field: "GF2"; } }'))
    out = core.cfl_dispatch(props, {}, core.CFL_OBLIGATIONS)
    assert out["Kyber.NTTCorrect"][0] is None and "not built" in out["Kyber.NTTCorrect"][1]
    assert out["X.Y"] == (None, "no obligation is registered for it")
    wrong = C.check(C.parse('CONTEXT ( Kyber ) { DEFINE property <NTTCorrect> '
                            '{ type: "linear"; field: "GF2"; } }'))
    got = core.cfl_dispatch(wrong, {}, core.CFL_OBLIGATIONS)["Kyber.NTTCorrect"]
    assert got[0] is False and "runs in Z_3329" in got[1]


def test_cfl_self_suite_rows_pass_and_each_can_fail(monkeypatch):
    import pq_verify.core as core
    C = _cfl()
    _, eng = _all_engines()

    def rows(*patches):
        with monkeypatch.context() as m:
            for mod, name, value in patches:
                m.setattr(mod, name, value)
            r = core.audit_cfl_frontend(eng)
        return r, {t["name"]: t for t in r.tests}

    r, good = rows()
    assert len(good) == 6 and all(t["passed"] for t in good.values()), \
        [(n, t["detail"]) for n, t in good.items() if not t["passed"]]

    def failing(*patches):
        return {n for n, t in rows(*patches)[1].items() if not t["passed"]}

    real_lex = C.lex
    assert "CFL lexer" in failing((C, "lex", lambda t: real_lex(t.replace("@", ""))))
    real_parse = C.parse
    lenient = lambda t: real_parse(t) if "property" in t else C.Spec([])
    assert "CFL parser" in failing((C, "parse", lenient))
    shallow = lambda f: ([("forall", "c")], f[2])    # the old string stripper's answer
    assert "FOL generation" in failing((C, "prenex", shallow))
    real_to_qbf = C.to_qbf

    def inverted(f, dom, rels):
        q, bits = real_to_qbf(f, dom, rels)
        q.clauses[-1] = tuple((n, not pos) for n, pos in q.clauses[-1])
        return q, bits
    r, bad = rows((C, "to_qbf", inverted))
    assert "QBF encoder" in {n for n, t in bad.items() if not t["passed"]}
    assert any(x["severity"] == "CRITICAL" for x in r.findings)
    assert "Field router" in failing((C, "route", lambda p: "GF2"))
    always = dict(core.CFL_OBLIGATIONS)
    always[("AES", "SboxAffine")] = ("GF2", lambda engines, corrupt=False: (True, "always"))
    assert "Engine dispatch (6 obligations)" in failing((core, "CFL_OBLIGATIONS", always))


def test_engine6_cfl_rows_pass_and_dispatch_can_fail(monkeypatch):
    import pq_verify.core as core
    with contextlib.redirect_stdout(io.StringIO()):
        e6 = core.compile_engine6()
        core.bind_engine6(e6)
    if not all(e6.get(k) for k in ("rank2", "genus2", "quintic", "genus4")):
        pytest.skip("an Engine 6 library did not build")
    pytest.importorskip("sympy")
    r = core.audit_engine6_cfl(e6)
    assert [t["passed"] for t in r.tests] == [True] * 6, [(t["name"], t["detail"]) for t in r.tests]
    always = dict(core.PAPER7_OBLIGATIONS)
    always[("Paper7", "Conjecture6")] = ("period", lambda engines, corrupt=False: (True, "always"))
    monkeypatch.setattr(core, "PAPER7_OBLIGATIONS", always)
    r = core.audit_engine6_cfl(e6)
    assert [t["name"] for t in r.tests if not t["passed"]] == \
        ["Engine dispatch via router (4 obligations)"]


def test_a_cfl_dispatch_waiting_on_sympy_names_it(monkeypatch):
    """Without SymPy, Conjecture 7's obligation cannot run. The dispatch row
    was skipped without naming the library, so CI's base profile, which
    requires every skip to name its dependency, failed."""
    import pq_verify.core as core
    with contextlib.redirect_stdout(io.StringIO()):
        e6 = core.compile_engine6()
        core.bind_engine6(e6)
    if not all(e6.get(k) for k in ("rank2", "genus2", "quintic", "genus4")):
        pytest.skip("an Engine 6 library did not build")
    monkeypatch.setattr(core, "_e6_residue_ratios", lambda: None)
    with _isolated_degraded() as degraded:
        r = core.audit_engine6_cfl(e6)
        row = [t for t in r.tests if t["name"] == "Engine dispatch via router (4 obligations)"]
        assert row and row[0]["skipped"] and row[0]["dep"] == "sympy", row
        assert "Paper7.Conjecture7 (sympy is not installed)" in row[0]["detail"]
        assert degraded["deps"] == ["sympy"]
    assert all(t["passed"] for t in r.tests if not t["skipped"]), r.tests


def test_a_skip_can_name_more_than_one_dependency():
    import pq_verify.core as core
    with _isolated_degraded() as degraded:
        r = core.AuditResult("x")
        r.add_skip("a", "needs both", ["sympy", "coq"])
        r.add_skip("b", "needs one", "sympy")
        r.add_skip("c", "needs none")
        assert [t["dep"] for t in r.tests] == ["sympy, coq", "sympy", None]
        assert degraded["deps"] == ["sympy", "coq", "sympy"]


def test_cfl_benchmark_row_fails_when_the_round_trip_does(monkeypatch):
    import pq_verify.core as core
    C = _cfl()
    with contextlib.redirect_stdout(io.StringIO()):
        r = core.audit_c_cfl({})
    assert [t["passed"] for t in r.tests] == [True]
    monkeypatch.setattr(C, "to_text", lambda spec: "")
    with contextlib.redirect_stdout(io.StringIO()):
        r = core.audit_c_cfl({})
    assert [t["passed"] for t in r.tests] == [False]


# ----------------------------------------------------------------------
# Elliptic curves (docs/ECC.md): exact point counts with certificates. The BSGS
# count it replaces did not use the twist, so it could not decide some
# curves; audit_curve passed its anomalous-trace rows whatever they found,
# called p > 10^14 "SEA needed" and passed; and the cubic engine's Sol3
# overflowed 64 bits past p ~ 3 x 10^9 and its search for p = a^2 + 3b^2
# took sqrt(p/3) steps.
# ----------------------------------------------------------------------

def _ec():
    from pq_verify import ec
    return ec


_SECP256K1 = (2**256 - 2**32 - 977, 7,
              0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141)
_P256 = (2**256 - 2**224 + 2**192 + 2**96 - 1,
         0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b,
         0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551)


def test_ec_primality_factoring_and_roots_against_definitions():
    E = _ec()
    rng = _random.Random(41)
    sieve = [True] * 20000
    sieve[0] = sieve[1] = False
    for i in range(2, 142):
        if sieve[i]:
            sieve[i * i::i] = [False] * len(sieve[i * i::i])
    assert [n for n in range(20000) if E.is_prime(n)] == [n for n in range(20000) if sieve[n]]
    # strong pseudoprimes to several bases, Carmichael numbers, a product
    # of two large primes, and large primes
    for n in (2047, 1373653, 25326001, 3215031751, 2152302898747, 3474749660383,
              341550071728321, 3825123056546413051, 318665857834031151167461,
              3317044064679887385961981, 561, 41041, 825265, 321197185, 5394826801,
              (2**61 - 1) * (2**89 - 1)):
        assert not E.is_prime(n), n
    for n in (2**61 - 1, 2**89 - 1, 2**127 - 1, 2**521 - 1, 2**255 - 19,
              _SECP256K1[0], _SECP256K1[2], _P256[0], _P256[2]):
        assert E.is_prime(n), n
    for _ in range(150):
        n = rng.randrange(1, 2**62)
        f = E.factor(n)
        assert _math_prod(q ** e for q, e in f.items()) == n and all(E.is_prime(q) for q in f)
    for p in (5, 13, 97, 1009, 2**61 - 1, _P256[0]):
        for _ in range(20):
            a = rng.randrange(p)
            r = E.sqrt_mod(a, p)
            assert (r is None) == (pow(a, (p - 1) // 2, p) == p - 1)
            assert r is None or r * r % p == a
    for p in [q for q in range(5, 3000) if E.is_prime(q)] + [2**61 - 1, _SECP256K1[0]]:
        for d in (1, 3):
            c = E.cornacchia(d, p)
            assert (c is not None) == ((p % 4 == 1) if d == 1 else (p % 3 == 1)), (d, p)
            assert c is None or c[0] ** 2 + d * c[1] ** 2 == p and min(c) > 0


def _math_prod(xs):
    out = 1
    for x in xs:
        out *= x
    return out


def _brute_count(a, b, p):
    sq = {}
    for y in range(p):
        sq[y * y % p] = sq.get(y * y % p, 0) + 1
    return 1 + sum(sq.get((x ** 3 + a * x + b) % p, 0) for x in range(p))


def test_ec_counts_by_every_method_equal_a_direct_count():
    E = _ec()
    rng = _random.Random(42)
    seen = set()
    for trial in range(60):
        p = E.NAIVE_LIMIT + 1
        while not E.is_prime(p):
            p = rng.randrange(E.NAIVE_LIMIT, 2 * E.NAIVE_LIMIT)
        kind = trial % 3
        while True:
            a = 0 if kind == 0 else rng.randrange(p)
            b = 0 if kind == 1 else rng.randrange(p)
            if (a, b) != (0, 0) and (4 * a ** 3 + 27 * b * b) % p:
                break
        c = E.Curve(a, b, p)
        got = E.count(c, _random.Random(trial))
        assert got is not None and got.n == _brute_count(a, b, p), (c, got)
        assert E.check_count(c, got)
        seen.add(got.method)
    assert seen == {"cm", "orders"}


def test_ec_twist_orders_and_cm_agree_with_baby_step_giant_step_at_63_bits(monkeypatch):
    E = _ec()
    rng = _random.Random(43)
    for trial in range(4):
        p = 4
        while not E.is_prime(p):
            p = rng.randrange(2**62, 2**63)
        a, b = (0, rng.randrange(1, p)) if trial % 2 == 0 else (rng.randrange(1, p), 0)
        c = E.Curve(a, b, p)
        cm = E.count(c)
        with monkeypatch.context() as m:
            m.setattr(E, "_cm_traces", lambda curve: None)
            bs = E.count(c)
        assert cm.method == "cm" and bs.method == "orders" and cm.n == bs.n
        assert E.check_count(c, cm) and E.check_count(c, bs)


def test_ec_secp256k1_is_counted_and_p256_order_verified():
    E = _ec()
    p, b, n = _SECP256K1
    c = E.Curve(0, b, p)
    got = E.count(c)
    assert got.method == "cm" and got.n == n and E.check_count(c, got)
    p, b, n = _P256
    c = E.Curve(p - 3, b, p)
    v = E.verify_order(c, n)
    assert v is not None and v.n == n and E.check_count(c, v)
    assert E.verify_order(c, n + 2) is None


def test_ec_check_count_rejects_tampered_certificates():
    E = _ec()
    c = E.Curve(0, 5, 10007)                   # small: naive
    good = E.count(c)
    assert E.check_count(c, good)
    assert not E.check_count(c, E.Count(good.n + 1, "naive", {"p": 10007}))
    p, b, n = _SECP256K1
    k1 = E.Curve(0, b, p)
    cm = E.count(k1)
    for other in sorted(p + 1 - t for t in E._cm_traces(k1)[0]):
        if other != n:                         # another CM candidate, same evidence
            assert not E.check_count(k1, E.Count(other, "cm", cm.certificate))
    assert not E.check_count(k1, E.Count(n, "cm", dict(cm.certificate, points=[])))
    u, v = cm.certificate["representation"][1:]
    assert not E.check_count(k1, E.Count(n, "cm", dict(cm.certificate, representation=(3, u + 1, v))))
    rng = _random.Random(44)
    q = 4
    while not E.is_prime(q):
        q = rng.randrange(2**40, 2**41)
    g = E.Curve(rng.randrange(q), rng.randrange(q), q)
    o = E.count(g)
    assert o.method == "orders" and E.check_count(g, o)
    assert not E.check_count(g, E.Count(o.n + 2, "orders", o.certificate))
    P, m, fac = o.certificate["E"][0]
    lie_fac = dict(fac)
    lie_fac[2] = lie_fac.get(2, 0) + 1
    lie = [(P, m * 2, lie_fac)] + o.certificate["E"][1:]
    assert not E.check_count(g, E.Count(o.n, "orders", dict(o.certificate, E=lie)))
    assert not E.check_count(g, E.Count(o.n, "orders", dict(o.certificate, E=[], twist=[])))
    with pytest.raises(E.ECError):
        E.Curve(0, 0, 10007)                   # singular
    with pytest.raises(E.ECError):
        E.Curve(1, 1, 10001)                   # not prime


def test_cubic_engine_decomposes_by_cornacchia_up_to_2_64_and_refuses_overflow():
    E = _ec()
    core, eng = _all_engines()
    c = eng.get("cubic")
    if c is None:
        pytest.skip("cubic engine unavailable")
    rng = _random.Random(45)
    primes = [q for q in range(7, 2000) if E.is_prime(q) and q % 3 == 1]
    for k in range(14, 64):
        for _ in range(3):
            q = 4
            while not (E.is_prime(q) and q % 3 == 1):
                q = rng.randrange(2**k, 2**(k + 1))
            primes.append(q)
    primes.append(18446744073709551557)        # the largest prime below 2^64
    for q in primes:
        if q % 3 != 1:
            continue
        d = c.find_decomp(q)
        assert d.found and (d.a, d.b) == E.cornacchia(3, q), q
        sol = c.cubic_solution_count(q)
        exact = q * q + (q - 1) * c.compute_B(d.a, d.b)
        assert sol == (exact if exact < 2**63 else -2), q
    assert c.cubic_solution_count(18446744073709551557) == -2
    for args, want in (((5, 1, 2, 2, 17), True), ((22, 1, 2, 2, 17), False),
                       ((5, 18, 2, 2, 17), False), ((5, 1, 19, 2, 17), False),
                       ((5, 1, 2, 19, 17), False)):
        assert bool(c.ecc_point_valid(*args)) == want, args


def test_cubic_jacobi_sum_gives_b():
    import pq_verify.core as core
    E = _ec()
    for p in [q for q in range(7, 1500) if E.is_prime(q) and q % 3 == 1]:
        c, d = core._cubic_jacobi_sum(p)
        assert c % 3 == 2 and d % 3 == 0 and c * c - c * d + d * d == p, p
        u, v = E.cornacchia(3, p)
        bb = 2 * v * _sigma3(v) - (u - v) * _sigma3(u - v) - (u + v) * _sigma3(u + v)
        assert 2 * c - d == bb, p


def _sigma3(n):
    r = n % 3
    return 0 if r == 0 else (1 if r == 1 else -1)


def test_curve_audit_rows_are_checks(monkeypatch):
    import pq_verify.core as core
    E = _ec()
    _, eng = _all_engines()
    names = ["Discriminant Δ ≠ 0", "j-invariant", "Point count",
             "Twist: #E + #E′ = 2p + 2", "Cubic B(a,b)", "ECC point validation",
             "Conformity D(t)", "Conservation law on family"]
    for a, b, p in [(2, 2, 17), (2, 3, 97), (1, 6, 8380417)]:
        r = core.audit_curve(eng, a, b, p)
        assert [t["name"] for t in r.tests] == names and all(t["passed"] for t in r.tests), r.tests

    def failing(a, b, p, mod, name, value):
        with monkeypatch.context() as m:
            m.setattr(mod, name, value)
            r = core.audit_curve(eng, a, b, p)
        return {t["name"] for t in r.tests if not t["passed"] and not t.get("skipped")}

    off = lambda curve, rng=None, max_points=40: E.Count(curve.p + 1, "naive", {"p": curve.p})
    assert "Point count" in failing(2, 3, 97, E, "count", off)
    real_count = E.count

    def twist_off(curve, rng=None, max_points=40):
        got = real_count(curve, rng, max_points)
        return got if curve.a == 2 else E.Count(got.n + 1, "naive", {"p": curve.p})
    assert "Twist: #E + #E′ = 2p + 2" in failing(2, 3, 97, E, "count", twist_off)
    j_off = property(lambda self: 5)
    assert "j-invariant" in failing(2, 3, 97, E.Curve, "j", j_off)
    real_valid = eng["cubic"].ecc_point_valid

    class Lenient:
        def __getattr__(self, n):
            return getattr(eng["cubic"], n)

        def ecc_point_valid(self, x, y, a, b, p):
            return real_valid(x % p, y % p, a % p, b % p, p)
    with monkeypatch.context() as m:
        r = core.audit_curve(dict(eng, cubic=Lenient()), 2, 3, 97)
    assert [t["passed"] for t in r.tests if t["name"] == "ECC point validation"] == [False]


def test_curve_audit_checks_the_cubic_engine_where_sol3_overflows():
    """Past p ~ 3 x 10^9, Sol3 = p^2 + (p-1)B does not fit 64 bits and the
    engine refuses it. The row checked nothing there and was skipped, which
    marked every self-suite run degraded (the adversarial suite audits
    p ~ 10^15); it now checks the refusal and B against complex
    multiplication."""
    core, eng = _all_engines()
    with _isolated_degraded():
        for a, b, p in [(1, 0, 1000000000000091), (0, 7, 2**61 - 1), (1, 1, 2**61 - 1)]:
            r = core.audit_curve(eng, a, b, p)
            row = [t for t in r.tests if t["name"] == "Cubic B(a,b)"]
            assert row and row[0]["passed"] is True and "refused" in row[0]["detail"], row
            assert not any(t.get("skipped") for t in r.tests), r.tests
        assert not core.DEGRADED["skipped_checks"]


# ---- Schoof-Elkies-Atkin (docs/SEA.md) ----------------------------------------------------

def _sea():
    from pq_verify import sea
    return sea


def _rand_prime(rng, bits):
    E = _ec()
    while True:
        q = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if E.is_prime(q):
            return q


def _rand_curve(rng, p):
    E = _ec()
    while True:
        a, b = rng.randrange(1, p), rng.randrange(1, p)
        if (4 * a ** 3 + 27 * b * b) % p:
            return E.Curve(a, b, p)


def _poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for k, y in enumerate(b):
            out[i + k] += x * y
    return out


@pytest.mark.parametrize("transform", (True, False), ids=["decimal's transform", "without it"])
def test_sea_polynomial_products_agree_with_schoolbook(monkeypatch, transform):
    """Kronecker substitution and decimal's number-theoretic transform give
    schoolbook's products, and Newton reduction schoolbook's remainders.

    The transform is in decimal's C implementation, which a Python may not
    have: 3.15 no longer builds it from a copy of its own by default, and
    GitHub's has none. Products are then never sent to it, whatever their
    size; every Python tries that."""
    S = _sea()
    if transform and not S._HAVE_NTT:
        pytest.skip("this Python has no C implementation of decimal (_decimal)")
    sent, real = [], S._mul_ntt
    monkeypatch.setattr(S, "_HAVE_NTT", transform)
    monkeypatch.setattr(S, "_mul_ntt", lambda *args: sent.append(args[-1]) or real(*args))
    rng = _random.Random(50)
    for p in (1000003, 2**127 - 1, 2**255 - 19):
        for n in (1, 7, 10, 33, 400, 1300):
            a = [rng.randrange(p) for _ in range(n)]
            b = [rng.randrange(p) for _ in range(n + 5)]
            a[-1] = a[-1] or 1
            b[-1] = b[-1] or 1
            ref = S._trim([x % p for x in _poly_mul(a, b)])
            assert S._mul(a, b, p) == ref, (p, n)
            if transform:
                assert real(a, b, p, n) == ref, (p, n)
            assert S._mul(a, a, p) == S._mul(a, list(a), p)
            K = [rng.randrange(p) for _ in range(n + 3)] + [1]
            assert S._Mod(K, p).reduce(S._mul(a, b, p)) == S._divmod(ref, K, p)[1], (p, n)
    assert bool(sent) is transform      # the largest products reach it, or nothing does


def test_sea_canonical_modular_polynomials_are_the_hauptmodul_relations():
    """For l = 2, 3, 5, 7 and 13, X_0(l) has genus 0 and Mueller's
    polynomial is Psi_l(F, J) = A(F) - F J, with the published A. The power
    sums mod p must give exactly that, value and J-derivative, at random J."""
    S = _sea()
    cube = lambda a: _poly_mul(a, _poly_mul(a, a))
    A = {2: cube([16, 1]), 3: _poly_mul([27, 1], cube([3, 1])), 5: cube([5, 10, 1]),
         7: _poly_mul([49, 13, 1], cube([1, 5, 1])),
         13: _poly_mul([13, 5, 1], cube([1, 19, 20, 7, 1]))}
    rng = _random.Random(51)
    for p in (1000003, 2**127 - 1):
        for l, poly in A.items():
            sums = S._power_sums(l, p)
            for _ in range(3):
                J0 = rng.randrange(p)
                value, dJ = S._psi_at(sums, l, J0, 2, p)
                want = [c % p for c in poly]
                want[1] = (want[1] - J0) % p
                assert value == S._trim(want) and dJ == [0, p - 1], (p, l)


def _direct_power_sums(l, p):
    """P_1..P_(l+1) the plain way: every power of E(x)^(2s) in full."""
    S = _sea()
    s, v = S._params(l)
    N = (l + 1) * v + 1
    P1 = S._pad(S._series_pow(S._euler(N, p), 2 * s, N, p), N)
    T = v + 1
    qinv = S._inv_series(P1[:T], T, p)
    jp = S._j_powers(T, p)
    out, Pm, qm = [], [1], [1]
    for m in range(1, l + 2):
        Pm = S._pad(S._low(Pm, P1, N, p), N)
        qm = S._pad(S._low(qm, qinv, T, p), T)
        Tm = m * v // l
        c = [Pm[m * v - l * t] for t in range(Tm + 1)]
        pp = [l * sum(c[t + r] * qm[r] for r in range(Tm - t + 1)) % p for t in range(Tm + 1)]
        poly = [0] * (Tm + 1)
        for d in range(Tm, -1, -1):
            poly[d] = pp[d]
            for t in range(d + 1):
                pp[t] = (pp[t] - poly[d] * jp[d][t]) % p
        out.append(S._trim(poly))
    return out


def test_sea_power_sums_equal_the_direct_computation():
    S = _sea()
    p = 2**61 - 1
    for l in (3, 5, 7, 11, 13, 17, 19, 23, 29):
        assert S._power_sums(l, p) == _direct_power_sums(l, p), l


def _velu(a, b, p, K):
    """(A~, B~, p1) of the normalized isogeny with kernel polynomial K."""
    d = len(K) - 1
    e = [1] + [(-1) ** i * K[d - i] % p for i in range(1, d + 1)]
    s = [0] * 4
    for m in range(1, 4):
        acc = (-1) ** (m - 1) * m * (e[m] if m <= d else 0)
        for i in range(1, m):
            acc += (-1) ** (i - 1) * (e[i] if i <= d else 0) * s[m - i]
        s[m] = acc % p
    t = (6 * s[2] + 2 * a * d) % p
    w = (10 * s[3] + 6 * a * s[1] + 4 * b * d) % p
    return (a - 5 * t) % p, (b - 7 * w) % p, 2 * s[1] % p


def test_sea_elkies_kernels_are_kernels():
    """Every isogeny Elkies' formulas give from the canonical polynomial:
    its kernel polynomial divides the l-division polynomial, and Velu's
    formulas on it return the same isogenous curve and p1."""
    S = _sea()
    rng = _random.Random(52)
    found = 0
    for bits in (24, 61, 100):
        p = _rand_prime(rng, bits)
        for _ in range(3):
            C = _rand_curve(rng, p)
            for l in (3, 5, 7, 11, 13, 17, 19, 23):
                f = S._elkies_root(l, p, C.j)
                if f is None:
                    continue
                iso = S._isogenous(C.a, C.b, p, l, S._sums(l, p), f, C.j)
                assert iso is not None, (p, l)
                K = S._kernel(C.a, C.b, iso[0], iso[1], iso[2], l, p)
                assert len(K) == (l + 1) // 2 and K[-1] == 1
                div = S._Division(C.a, C.b, p, S._Mod(K, p))
                assert div[l] == [] and _velu(C.a, C.b, p, K) == iso, (p, l)
                found += 1
    assert found >= 20, found


def test_sea_counts_equal_exact_counts_below_2_64():
    """Allowed few candidates, SEA uses Elkies primes below 2^64 too, where
    the point-order count is exact: every residue and count agrees, and
    every certificate checks."""
    S, E = _sea(), _ec()
    rng = _random.Random(53)
    for bits, r_max in ((24, 4), (40, 64), (50, 1 << 10), (63, 1 << 16)):
        for _ in range(3):
            C = _rand_curve(rng, _rand_prime(rng, bits))
            got = S.count(C, r_max=r_max)
            want = E.count(C)
            assert got.method == "sea" and got.n == want.n, (C, got, want)
            assert E.check_count(C, got)
            t = C.p + 1 - got.n
            assert got.certificate["residues"]
            for l, K, mu in got.certificate["residues"]:
                assert S.check_residue(C.a, C.b, C.p, l, K, mu) == t % l
    with pytest.raises(E.ECError):
        S.count(E.Curve(0, 7, 10007))          # j = 0: complex multiplication's
    with pytest.raises(E.ECError):
        S.count(E.Curve(5, 0, 10007))          # j = 1728


def test_sea_certificate_rejects_tampering():
    S, E = _sea(), _ec()
    rng = _random.Random(54)
    C = _rand_curve(rng, _rand_prime(rng, 48))
    c = S.count(C, r_max=1 << 8)
    cert = c.certificate
    assert E.check_count(C, c) and len(cert["residues"]) >= 3

    def bad(n=None, **changes):
        return not E.check_count(C, E.Count(c.n if n is None else n, "sea", dict(cert, **changes)))
    (l, K, mu), (l2, K2, mu2) = cert["residues"][:2]
    rest = cert["residues"][1:]
    assert bad(residues=[(l, K, mu + 1 if mu + 1 < l else mu - 1)] + rest)   # another eigenvalue
    assert bad(residues=[(l, [(K[0] + 1) % C.p] + K[1:], mu)] + rest)        # not a kernel
    assert bad(residues=[(l, K2, mu)] + rest)                                 # another prime's
    assert bad(residues=[cert["residues"][0]] + cert["residues"])             # a prime twice
    assert bad(residues=[(9, K, mu)] + rest)                                  # not a prime
    M = 2
    for q, _, _ in cert["residues"]:
        M *= q
    lo, hi = C.hasse()
    others = [x for x in (c.n + M, c.n - M, c.n + 2) if lo <= x <= hi]
    assert others and all(bad(n=x) for x in others)                           # same residues, wrong point
    assert bad(point=C.twist().random_point(rng))
    assert bad(curve="twist")
    assert bad(p=C.p + 2)
    assert bad(residues=[([l], K, mu)] + rest)                              # malformed, not a crash
    assert bad(residues=[(l, K + [0] * l + [1], mu)] + rest)                  # above the kernel's degree
    assert not E.check_count(C, E.Count(c.n, "sea", "not a dict"))
    # The residues are checked, never trusted: without them the certificate
    # is weaker but still proves the count, because the point separates
    # every candidate the parity alone leaves.
    assert E.check_count(C, E.Count(c.n, "sea", dict(cert, residues=[])))


_SEA_CURVES = {   # p, a, b, the published group order (cofactor 1)
    "secp128r1": (0xFFFFFFFDFFFFFFFFFFFFFFFFFFFFFFFF, 0xFFFFFFFDFFFFFFFFFFFFFFFFFFFFFFFC,
                  0xE87579C11079F43DD824993C2CEE5ED3, 0xFFFFFFFE0000000075A30D1B9038A115),
    "brainpoolP160r1": (0xE95E4A5F737059DC60DFC7AD95B3D8139515620F,
                        0x340E7BE2A280EB74E2BE61BADA745D97E8F7C300,
                        0x1E589A8595423412134FAA2DBDEC95C8D8675E58,
                        0xE95E4A5F737059DC60DF5991D45029409E60FC09),
}


def test_sea_counts_standard_curves_to_their_published_orders():
    E = _ec()
    for name, (p, a, b, n) in _SEA_CURVES.items():
        C = E.Curve(a, b, p)
        got = E.count(C)
        assert got.method == "sea" and got.n == n and E.check_count(C, got), name
        v = E.verify_order(C, n)                # the order certified another way
        assert v is not None and E.check_count(C, v), name


@pytest.mark.slow
def test_sea_counts_p256_to_its_published_order():
    E = _ec()
    p, b, n = _P256
    C = E.Curve(p - 3, b, p)
    got = E.count(C)
    assert got.method == "sea" and got.n == n and E.check_count(C, got)


def test_ec_count_uses_sea_from_2_64_to_its_limit():
    import pq_verify.core as core
    E = _ec()
    rng = _random.Random(55)
    C = _rand_curve(rng, _rand_prime(rng, 70))
    got = E.count(C)
    assert got.method == "sea" and E.check_count(C, got)
    assert all(C.mul(got.n, C.random_point(rng)) is None for _ in range(3))
    _, eng = _all_engines()
    with _isolated_degraded():
        r = core.audit_curve(eng, C.a, C.b, C.p)
    rows = {t["name"]: t for t in r.tests}
    assert rows["Point count"]["passed"] is True and "Schoof" in rows["Point count"]["detail"]
    assert rows["Twist: #E + #E\u2032 = 2p + 2"]["passed"] is True
    p384 = 2**384 - 2**128 - 2**96 + 2**32 - 1
    assert E.count(E.Curve(p384 - 3, 5, p384)) is None   # past SEA_BITS: CANNOT VERIFY
    # A certificate that leaves 2^128 candidates is refused at once, not searched.
    S = _sea()
    p256, b256, n256 = _P256
    big = E.Curve(p256 - 3, b256, p256)
    assert not E.check_count(big, E.Count(n256, "sea", {"p": p256, "residues": [], "parity": 1,
                                                        "curve": "E", "point": (0, 0)}))


# ---- Self-suite rows that could not fail ----------------------------------------------
# Through 2.13.0 each row below passed whatever the code under it did: a
# hard-coded True, a daemon that never read a verdict, a size table checked
# against arithmetic on itself, Python's own pow, a file that had just been
# written, an engine flag that is never 0. Each test breaks the code a row
# is about and requires the row to fail, and fails on the code before the fix.

import shutil as _shutil
import sys as _sys


def _rows(r):
    return {t["name"]: t for t in r.tests}


class _Swap:
    """An engine with some functions replaced and the rest its own."""

    def __init__(self, lib, **fns):
        self._lib, self._fns = lib, fns

    def __getattr__(self, name):
        return self._fns[name] if name in self._fns else getattr(self._lib, name)


def _gf2_unsat(lib):
    """The GF(2) engine, answering 'unsatisfiable' to everything."""
    def solve(s, res):
        lib.gf2_solve(s, res)
        res._obj.satisfiable = 0
    return _Swap(lib, gf2_solve=solve)


def test_gf2_rank_decides_consistency_and_rank():
    import itertools
    import pq_verify.core as core
    rng = _random.Random(9)
    for _ in range(300):
        nv = rng.randint(1, 7)
        eqs = [(rng.sample(range(nv), rng.randint(1, nv)), rng.randint(0, 1))
               for _ in range(rng.randint(1, 9))]
        sols = [x for x in itertools.product((0, 1), repeat=nv) if core._gf2_satisfied(eqs, list(x))]
        consistent, rank = core._gf2_rank(eqs)
        assert consistent == bool(sols)
        if sols:
            assert len(sols) == 2 ** (nv - rank)
    assert not core._gf2_satisfied([([0], 1)], [2])          # only 0 and 1 are values


def test_gf2_rows_check_an_unsatisfiable_answer():
    core, eng = _all_engines()
    lib = eng["gf2"]
    name = "GF(2) random systems (1000)"
    assert _rows(core.audit_gf2(lib))[name]["passed"] is True
    assert _rows(core.audit_gf2(_gf2_unsat(lib)))[name]["passed"] is False
    rows = _rows(core.audit_gf2_nullspace(_gf2_unsat(lib)))
    assert rows["Null-space enumeration (200 systems)"]["passed"] is False

    def flip(s, res):                     # a solution, but not the pinned one
        lib.gf2_solve(s, res)
        res._obj.assignment[0] ^= 1
    rows = _rows(core.audit_gf2_nullspace(_Swap(lib, gf2_solve=flip)))
    assert rows["Unique solution (full-rank)"]["passed"] is False


def test_every_inverse_goes_through_the_engine():
    core, eng = _all_engines()
    lib = eng["zq"]

    def off(s, res):
        lib.zq_solve(s, res)
        res._obj.assignment[100] = (res._obj.assignment[100] + 1) % core.KYBER_Q
    name = "All 3328 inverses in Z_3329"
    assert _rows(core.audit_exhaustive_inverses(lib))[name]["passed"] is True
    assert _rows(core.audit_exhaustive_inverses(_Swap(lib, zq_solve=off)))[name]["passed"] is False


def _without_slhdsa(monkeypatch):
    for mod in [m for m in _sys.modules if m == "slhdsa" or m.startswith("slhdsa.")] + ["slhdsa"]:
        monkeypatch.setitem(_sys.modules, mod, None)


def test_fips205_sizes_are_checked_against_nist_and_table_2(monkeypatch):
    import pq_verify.core as core
    for params, sizes in ((core._FIPS205_TABLE2["128s"], (32, 64, 7856)),
                          (core._FIPS205_TABLE2["192f"], (48, 96, 35664)),
                          (core._FIPS205_TABLE2["256s"], (64, 128, 29792))):
        assert core._fips205_sizes(*params) == sizes
    _without_slhdsa(monkeypatch)          # the base profile: vectors and formulas only
    with _isolated_degraded():
        rows = _rows(core.audit_fips205_params())
    names = [n for n in rows if n.endswith("FIPS 205 params")]
    assert len(names) == 12 and all(rows[n]["passed"] for n in names), rows
    assert all("NIST keyGen vectors" in rows[n]["detail"] for n in names)
    monkeypatch.setitem(core._FIPS205_TABLE2, "128s", (16, 63, 7, 9, 12, 15, 4, 30))
    with _isolated_degraded():
        rows = _rows(core.audit_fips205_params())
    assert {n for n in names if not rows[n]["passed"]} == {
        "SLH-DSA-SHA2-128s FIPS 205 params", "SLH-DSA-SHAKE-128s FIPS 205 params"}
    monkeypatch.undo()
    _without_slhdsa(monkeypatch)
    real = core._slhdsa_keygen_vectors()

    def short():
        v = dict(real)
        t, want = v["SLH-DSA-SHA2-256f"]
        v["SLH-DSA-SHA2-256f"] = (t, dict(want, pk=want["pk"][:-2]))
        return v
    monkeypatch.setattr(core, "_slhdsa_keygen_vectors", short)
    with _isolated_degraded():
        rows = _rows(core.audit_fips205_params())
    assert {n for n in names if not rows[n]["passed"]} == {"SLH-DSA-SHA2-256f FIPS 205 params"}


def test_fips205_rows_reproduce_a_nist_keygen_vector_with_slh_dsa():
    pytest.importorskip("slhdsa")
    import pq_verify.core as core
    with _isolated_degraded():
        rows = _rows(core.audit_fips205_params())
    names = [n for n in rows if n.endswith("FIPS 205 params")]
    assert len(names) == 12
    assert all(rows[n]["passed"] and "byte-exact" in rows[n]["detail"] for n in names), rows


def test_ntt_rows_compare_with_the_definition(monkeypatch):
    core, eng = _all_engines()
    rng = _random.Random(3)
    for _ in range(3):
        f = [rng.randrange(core.KYBER_Q) for _ in range(256)]
        w = [rng.randrange(core.DILI_Q) for _ in range(256)]
        assert core._mlkem_ntt_by_definition(f) == core._reference_ntt(f)
        assert core._mldsa_ntt_by_definition(w) == core._reference_ntt_dili(w)

    def no_coq(*a, **k):
        raise FileNotFoundError("coqc not in PATH")
    monkeypatch.setattr(core, "coq_check", no_coq)
    assert _rows(core.audit_full_ntt(eng["zq"]))["NTT output matches FIPS 203 reference"]["passed"]
    # The same wrong table under Algorithm 9 and every layer: only the
    # definition sees it.
    kem = [pow(core.KYBER_ZETA, i, core.KYBER_Q) for i in range(128)]
    dsa = [pow(core.DILI_ZETA, i, core.DILI_Q) for i in range(256)]
    monkeypatch.setattr(core, "_kyber_zeta_table", lambda: list(kem))
    monkeypatch.setattr(core, "_dilithium_zeta_table", lambda: list(dsa))
    assert not _rows(core.audit_full_ntt(eng["zq"]))["NTT output matches FIPS 203 reference"]["passed"]
    rows = _rows(core.audit_full_ntt_dilithium(eng["zq32"]))
    assert rows["Dilithium NTT matches FIPS 204 reference"]["passed"] is False


def test_freivalds_row_checks_the_engines_ntt():
    core, eng = _all_engines()
    lib = eng["zq"]

    def ntt_off(y, n, q, z):
        lib.zq_ntt_forward(y, n, q, z)
        y[5] = (y[5] + 1) % q
    accept_all = lambda *a: 1                   # a check sharing the defect
    name = "Correct NTT passes (10 rounds)"
    assert _rows(core.audit_freivalds_ntt(lib))[name]["passed"] is True
    bad = _Swap(lib, zq_ntt_forward=ntt_off, zq_freivalds_ntt=accept_all)
    assert _rows(core.audit_freivalds_ntt(bad))[name]["passed"] is False


def test_conformity_rows_check_their_values():
    core, eng = _all_engines()
    cf = eng.get("conformity") or pytest.skip("conformity engine unavailable")

    def never_refuses(pd):
        res = cf.conformity_compute(pd)
        res.valid = 1
        return res

    def d_off(pd):
        res = cf.conformity_compute(pd)
        res.D += 1e-6 * max(1.0, abs(res.D))
        return res
    assert _rows(core.audit_conformity(cf))["Valid computation"]["passed"] is True
    rows = _rows(core.audit_conformity(_Swap(cf, conformity_compute=never_refuses)))
    assert rows["Valid computation"]["passed"] is False
    with _isolated_degraded():
        good = _rows(core.audit_curve(eng, 2, 3, 97))
        bad = _rows(core.audit_curve(dict(eng, conformity=_Swap(cf, conformity_compute=d_off)), 2, 3, 97))
    assert good["Conformity D(t)"]["passed"] is True
    assert bad["Conformity D(t)"]["passed"] is False


def test_cfl_pipeline_row_fails_on_a_crash(monkeypatch):
    import pq_verify.core as core
    from pq_verify import cfl as C
    name = "Python CFL pipeline ×100"
    row = _rows(core.audit_c_cfl({}))[name]
    assert row["passed"] is True and "rejected with a line and column" in row["detail"]
    real = C.parse

    def fragile(text):
        if "@" in text:
            raise IndexError("list index out of range")
        return real(text)
    monkeypatch.setattr(C, "parse", fragile)
    row = _rows(core.audit_c_cfl({}))[name]
    assert row["passed"] is False and "IndexError" in row["detail"]


def test_legendre_period_is_the_complete_elliptic_integral():
    import pq_verify.core as core

    def agm(a, b):
        for _ in range(60):
            a, b = (a + b) / 2, math.sqrt(a * b)
        return a
    for z in (0.05, 0.3, 0.5, 0.8, 0.95):
        K = math.pi / (2 * agm(1.0, math.sqrt(1.0 - z)))
        f, fp, fpp = core._legendre_period(z)
        assert abs(math.pi / 2 * f - K) < 1e-13 * K
        # its own Picard-Fuchs equation, independent of any engine
        assert abs(z * (1 - z) * fpp + (1 - 2 * z) * fp - f / 4) < 1e-12 * (abs(fpp) + abs(fp) + f)


def test_riccati_row_checks_the_engines_connection():
    import pq_verify.core as core
    with contextlib.redirect_stdout(io.StringIO()):
        e6 = core.compile_engine6()
        core.bind_engine6(e6)
    lib = e6.get("rank2") or pytest.skip("rank-2 engine unavailable")

    def riccati(r):
        return [t for t in r.tests if t["name"].startswith("Riccati")][0]
    assert riccati(core.audit_engine6_rank2(lib))["passed"] is True

    def b_prime_sign(z, U, Up, Upp):            # a sign error in b'(z)
        lib.period_legendre_connection(z, U, Up, Upp)
        Up[3] = -Up[3]

    def a_scaled(z, U, Up, Upp):                # U itself not the periods' connection
        lib.period_legendre_connection(z, U, Up, Upp)
        U[2] *= 1.000001
    for bad in (b_prime_sign, a_scaled):
        row = riccati(core.audit_engine6_rank2(_Swap(lib, period_legendre_connection=bad)))
        assert row["passed"] is False, bad.__name__


@pytest.mark.skipif(_shutil.which("cryptominisat5") is None and _shutil.which("cryptominisat") is None,
                    reason="CryptoMiniSat5 is not installed")
def test_cryptominisat_row_compares_verdicts():
    core, eng = _all_engines()
    lib = eng["gf2"]
    name = "CryptoMiniSat5 comparison"
    good = _rows(core.audit_aes_sbox(lib))[name]
    assert good["passed"] is True and "agree on 101" in good["detail"]
    assert _rows(core.audit_aes_sbox(_gf2_unsat(lib)))[name]["passed"] is False


@pytest.mark.skipif(_shutil.which("coqtop") is None, reason="coqtop is not installed")
def test_coq_daemon_reads_its_verdicts():
    import pq_verify.core as core
    d = core.CoqDaemon()
    try:
        assert d.check_theorem("t_true", "(1 + 2) mod 3329 = 3")[0] is True
        took, why = d.check_theorem("t_false", "(1 + 2) mod 3329 = 4")
        assert took is False and "Error" in why
        assert d.check_theorem("t_after", "(2 + 2) mod 3329 = 4")[0] is True
        assert d.check_theorem("t_true", "(1 + 2) mod 3329 = 3")[0] is False   # exists already
    finally:
        d.close()
    rows = _rows(core.audit_coq_daemon())
    assert rows["Coq daemon rejects a false theorem"]["passed"] is True
    assert rows["Batch 16 theorems"]["passed"] is True


@pytest.mark.skipif(_shutil.which("coqc") is None, reason="coqc is not installed")
def test_coq_certificate_controls_need_a_certificate_that_pins_its_claim(monkeypatch):
    import os
    core, eng = _all_engines()
    wd = core._pqv_workdir()
    # Engine 6 and the batch certificate, stated wrongly: coqc rejects both.
    if core._e6_exact_residues() is not None:
        wrong = core.gen_engine6_coq_cert(os.path.join(wd, "e6_wrong.v"),
                                          -core._E6_LAMBDA2[0] + 1)[0]
        assert core.coq_check(wrong)[0] is False
    res = [core.AuditResult("Z_3329 (Kyber)"), core.AuditResult("Z_8380417 (Dilithium)")]
    batch = core.gen_coq_cert(res, os.path.join(wd, "batch_wrong.v"), corrupt=True)
    assert core.coq_check(batch)[0] is False
    assert core.gen_coq_cert([core.AuditResult("Cubic B(a,b) + ECC")],
                             os.path.join(wd, "none.v"), corrupt=True) is None
    # The NTT control is real only if the certificate pins the outputs: a
    # generator that states the true transform whatever it is given makes
    # the control fail.
    name = "NTT Coq certificate rejects a wrong output"
    assert _rows(core.audit_full_ntt(eng["zq"]))[name]["passed"] is True
    real = core.gen_coq_ntt_cert
    monkeypatch.setattr(core, "gen_coq_ntt_cert",
                        lambda scheme, f_in, f_out, fn: real(scheme, f_in, core._reference_ntt(f_in), fn))
    rows = _rows(core.audit_full_ntt(eng["zq"]))
    assert rows["NTT Coq certificate verified"]["passed"] is True
    assert rows[name]["passed"] is False


# ---- The four follow-ups: identity rows, Engine 6's certificate, embedding degree --------

def test_engine6_identity_rows_say_they_check_arithmetic():
    """Theorem 1, Lemma 3 at rank 2 and Observation 4 for a companion-form U
    hold for any matrices of their shape; the rows say so instead of
    reading as verification of the periods."""
    from fractions import Fraction as F
    import pq_verify.core as core
    rng = _random.Random(1)

    def rnd(n):
        return [[F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(n)] for _ in range(n)]

    def mul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
                for i in range(len(A))]

    def lin(*terms):
        return [[sum(c * M[i][j] for c, M in terms) for j in range(len(terms[0][1]))]
                for i in range(len(terms[0][1]))]
    for n in (2, 4, 8):                  # Theorem 1, as the engines compute it, for random U, U', U''
        U, Up, Upp = rnd(n), rnd(n), rnd(n)
        Q = lin((-1, Up), (-1, mul(U, U)))
        Qp = lin((-1, Upp), (-1, mul(Up, U)), (-1, mul(U, Up)))
        D = lin((2, mul(U, U)), (-2, Q))
        A = lin((-4, mul(U, Up)), (-2, Qp))
        S, Sp = lin((2, Q)), lin((2, Qp))
        in1, in2, in3 = lin((1, A), (1, Sp)), lin((1, D), (1, S)), lin((1, D), (2, S))
        R = lin((1, mul(in1, in1)), (-2, mul(in2, mul(in3, in3))))
        C = lin((1, mul(U, Q)), (-1, mul(Q, U)))
        assert R == lin((16, mul(U, mul(C, Up)))), n
    with contextlib.redirect_stdout(io.StringIO()):
        e6 = core.compile_engine6()
        core.bind_engine6(e6)
    names = {t["name"]: t for key, fn in (("rank2", core.audit_engine6_rank2),
                                          ("genus2", core.audit_engine6_genus2),
                                          ("quintic", core.audit_engine6_quintic),
                                          ("genus4", core.audit_engine6_genus4))
             if e6.get(key) for t in fn(e6[key]).tests}
    ident = [n for n in names if "identity in the engine's arithmetic" in n]
    if all(e6.get(k) for k in ("rank2", "genus2", "quintic", "genus4")):
        assert len(ident) == 6, ident
    assert all("for any" in names[n]["detail"] for n in ident), [names[n]["detail"] for n in ident]
    assert not [n for n in names if n.startswith("Theorem 1 entry-wise")]


def test_engine6_certificate_states_this_runs_residues(monkeypatch):
    pytest.importorskip("sympy")
    import os
    import pq_verify.core as core
    res = core._e6_exact_residues()
    assert [(x.p, x.q) for x in res["genus2"]] == list(core._E6_G2_TABLE1)
    num, den = core._E6_LAMBDA2                  # Res(f4)/Res(f2) = num/den at both points
    assert all(r4 * den == r2 * num for r2, r4 in res["quintic"].values())
    # A different genus-2 connection gives different residues, so the
    # certificate's Table 1 theorem is about the engine it came from.
    real = core._engine_source

    def tweaked(name):
        text = real(name)
        if name == core._SRC_GENUS2:
            text = text.replace("M[3] = T((3.0/2.0)/(z*(z - 3.0)*(z - 2.0)*(z - 1.0)));",
                                "M[3] = T((5.0/2.0)/(z*(z - 3.0)*(z - 2.0)*(z - 1.0)));", 1)
            assert "5.0/2.0" in text
        return text
    monkeypatch.setattr(core, "_E6_EXACT", [])
    monkeypatch.setattr(core, "_engine_source", tweaked)
    other = core._e6_exact_residues()
    assert [(x.p, x.q) for x in other["genus2"]] != list(core._E6_G2_TABLE1)
    if _shutil.which("coqc"):
        cert, _ = core.gen_engine6_coq_cert(os.path.join(core._pqv_workdir(), "e6_other.v"),
                                            residues=other)
        assert core.coq_check(cert)[0] is False
        good, _ = core.gen_engine6_coq_cert(os.path.join(core._pqv_workdir(), "e6_good.v"),
                                            residues=res)
        assert core.coq_check(good)[0] is True


def test_largest_prime_factor_is_bounded_and_right():
    import time
    E = _ec()
    rng = _random.Random(4)
    for _ in range(500):
        n = rng.randrange(2, 10 ** rng.randint(1, 15))
        assert E.largest_prime_factor(n) == max(E.factor(n)), n
    t0 = time.perf_counter()
    assert E.largest_prime_factor(((1 << 61) - 1) * 9223372036854775783) is None
    assert time.perf_counter() - t0 < 10
    assert E.largest_prime_factor(65537 ** 3) == 65537


def test_embedding_degree_replaces_the_near_singular_finding(monkeypatch):
    core, eng = _all_engines()
    E = _ec()
    pos = {1: (67089, 7437, 131267), 3: (13066, 76929, 132299),
           4: (110478, 24182, 136531), 6: (138116, 141734, 147457)}
    for k, (a, b, p) in pos.items():
        found = [f["description"] for f in core.audit_curve(eng, a, b, p).findings
                 if f["description"].startswith("Small embedding degree")]
        assert len(found) == 1 and found[0].startswith(f"Small embedding degree k={k} "), (k, found)
    for a, b, p in ((51725, 63044, 131267), (38135, 145724, 147457), (1, 6, 8380417), (1, 55, 8380417)):
        r = core.audit_curve(eng, a, b, p)
        assert not [f for f in r.findings if "embedding" in f["description"] or
                    "ingular fiber" in f["description"]], r.findings
        assert all("stability" not in t["detail"] for t in r.tests)
    with contextlib.redirect_stdout(io.StringIO()):
        rows = _rows(core.audit_adversarial(eng))
    assert rows["B3: Small embedding degree"]["passed"] is True
    assert _rows(core.audit_safecurves(eng))["embedding degree 6 mod 147457"]["passed"] is True
    # With the subgroup's order unknown the finding cannot be made: B3 must
    # fail, and the curve says it was not checked.
    monkeypatch.setattr(E, "largest_prime_factor", lambda n, *a, **k: None)
    with contextlib.redirect_stdout(io.StringIO()):
        rows = _rows(core.audit_adversarial(eng))
    assert rows["B3: Small embedding degree"]["passed"] is False
    r = core.audit_curve(eng, *pos[3])
    assert any(f["severity"] == "INFO" and "Embedding degree not checked" in f["description"]
               for f in r.findings)


def test_zeta_rows_read_the_engines_own_tables():
    core, eng = _all_engines()
    kem, dsa = eng["zq"], eng["zq32"]
    Q, Z, DQ, DZ = core.KYBER_Q, core.KYBER_ZETA, core.DILI_Q, core.DILI_ZETA
    assert core._engine_zeta_table(kem, 128) == [pow(Z, core._bitrev(i, 7), Q) for i in range(128)]
    assert core._engine_zeta_table(dsa, 256) == [pow(DZ, core._bitrev(i, 8), DQ) for i in range(256)]
    fips203 = "Engine zetas are FIPS 203's: 17^BitRev7(i) mod q, 17 of order 256"
    fips204 = "Engine zetas are FIPS 204's: 1753^BitRev8(i) mod q, 1753 of order 512"
    assert _rows(core.audit_fips203_zetas(kem))[fips203]["passed"] is True
    assert _rows(core.audit_fips204_zetas(dsa))[fips204]["passed"] is True
    assert all(t["passed"] for t in core.audit_twiddle_completeness(kem).tests)

    def kem_with(mutate):
        def table(buf, q, z):
            kem.zq_zeta_table(buf, q, z)
            mutate(buf)
        return _Swap(kem, zq_zeta_table=table)

    def duplicate(buf):                  # one entry repeated: not FIPS's, not distinct
        buf[5] = buf[6]

    def other_root(buf):                 # 17^3 also has order 256: consistent but not FIPS's
        for i in range(128):
            buf[i] = pow(Z, 3 * core._bitrev(i, 7), Q)
    rows = _rows(core.audit_twiddle_completeness(kem_with(duplicate)))
    assert rows["128 distinct twiddle factors"]["passed"] is False
    assert _rows(core.audit_fips203_zetas(kem_with(duplicate)))[fips203]["passed"] is False
    rows = _rows(core.audit_twiddle_completeness(kem_with(other_root)))
    assert all(rows[n]["passed"] for n in ("ζ^256 ≡ 1 mod q", "ζ^128 ≢ 1 mod q (primitive)",
                                          "128 distinct twiddle factors"))
    assert _rows(core.audit_fips203_zetas(kem_with(other_root)))[fips203]["passed"] is False

    def dsa_table(buf, q, z):
        dsa.zq32_zeta_table(buf, q, z)
        buf[200] = (buf[200] + 1) % q
    rows = _rows(core.audit_fips204_zetas(_Swap(dsa, zq32_zeta_table=dsa_table)))
    assert rows[fips204]["passed"] is False


def test_trace_finding_is_for_trace_2_only():
    core, eng = _all_engines()

    def traces(a, b, p):
        return [f["description"] for f in core.audit_curve(eng, a, b, p).findings
                if f["description"].startswith(("Trace 2", "Near-anomalous"))]
    assert traces(2, 2, 17) == [] and traces(2, 3, 97) == []     # t = -1 and t = -2
    assert len(traces(67089, 7437, 131267)) == 1                 # t = 2: #E = p - 1
    found = [f["description"] for f in core.audit_curve(eng, 0, 1, 23).findings]   # t = 0
    assert any(d.startswith("Supersingular") for d in found) and not traces(0, 1, 23)


# ---- --audit-source: CBMC and exhaustive checks of C source ----------------------------
# pq_verify/source_audit.py. The CBMC proofs themselves run in CI against the
# pinned PQClean (tools/cbmc, about 20 min); these test the parsing, the
# verdicts and the parts that run in seconds, each with a case that must fail.

import shutil as _sa_shutil
from pq_verify import source_audit as _sa

_SA_FAILED = """\
/src/ntt.c function PQCLEAN_X_ntt
[PQCLEAN_X_ntt.overflow.3] line 89 arithmetic overflow on signed type conversion in (int16_t)(zeta * r[j]): FAILURE
[PQCLEAN_X_ntt.array_bounds.1] line 90 array.r upper bound in r[j + len]: SUCCESS

/src/my dir/reduce.c function PQCLEAN_X_barrett_reduce
[PQCLEAN_X_barrett_reduce.overflow.7] line 40 arithmetic overflow on signed to unsigned type conversion in (uint16_t)-b: FAILURE

** 2 of 3 failed (2 iterations)
VERIFICATION FAILED
"""

_SA_REACHED = """\
Violated property:
  file /src/harness/h_ntt.c function harness line 19 thread 0
  reach: the end of the harness is reachable
  0 != 0

VERIFICATION FAILED
"""


def test_source_audit_reads_cbmc_failures_with_file_and_line():
    verdict, props, failed = _sa.parse(_SA_FAILED)
    assert verdict == "FAILED" and props == 3 and len(failed) == 2
    assert (failed[0]["file"], failed[0]["line"]) == ("/src/ntt.c", 89)
    assert failed[0]["class"].startswith("implementation-defined")
    assert failed[1]["file"] == "/src/my dir/reduce.c"       # a path with a space
    assert failed[1]["class"].startswith("defined")
    verdict, _, failed = _sa.parse(_SA_REACHED)
    assert verdict == "FAILED" and [f["class"] for f in failed] == ["reach"]
    assert failed[0]["line"] == 19
    assert _sa.parse("** 0 of 9 failed\nVERIFICATION SUCCESSFUL\n")[0] == "VERIFIED"
    assert _sa.parse("CONVERSION ERROR\n")[0] == "ERROR"
    assert _sa.classify("dereference failure: pointer outside object bounds").startswith(
        "undefined")


def _sa_check(function, profile, result="VERIFIED", failed=(), contracts=False):
    return {"function": function, "profile": profile, "result": result,
            "failed": [dict(f, **{"class": _sa.classify(f["text"])}) for f in failed],
            "contracts": contracts, "properties": 1, "seconds": 0.0}


_SA_EX_OK = {"checks": {n: {"cases": 1, "wrong": 0, "first": None}
                        for n in ("barrett_reduce", "montgomery_reduce", "zetas")},
             "controls": {"barrett_reduce": True, "montgomery_reduce": True, "zetas": True},
             "model": {"arithmetic_shift": True, "narrowing_wraps": True}}


def test_source_audit_log_does_not_say_failed_for_what_passes():
    """A reach run's false assertion must be violated, and a conversion that
    wraps is a note: the log says REACHED and NOTED there, not FAILED. Its word
    agrees with judge(): FAILED only where a property failed that counts."""
    reached = {"file": "h", "line": 1, "text": "reach: the end of the harness is reachable"}
    narrow = {"file": "/s/ntt.c", "line": 89,
              "text": "arithmetic overflow on signed type conversion"}
    wrap = {"file": "/s/reduce.c", "line": 18,
            "text": "arithmetic overflow on signed to unsigned type conversion"}
    ub = {"file": "/s/poly.c", "line": 123, "text": "array.coeffs upper bound"}
    cases = [
        (_sa_check("ntt", "reach", "FAILED", [reached]), "REACHED"),
        (_sa_check("ntt", "reach"), "UNREACHED"),                     # vacuous
        (_sa_check("ntt", "reach", "FAILED", [ub]), "FAILED"),        # not the reach assertion
        (_sa_check("montgomery_reduce", "conv", "FAILED", [narrow, wrap]), "NOTED"),
        (_sa_check("ntt", "conv", "FAILED", [narrow], contracts=True), "FAILED"),
        (_sa_check("poly_reduce", "conv", "FAILED", [narrow, ub]), "FAILED"),
        (_sa_check("poly_reduce", "ub", "FAILED", [ub]), "FAILED"),
        (_sa_check("ntt", "ub"), "VERIFIED"),
        (_sa_check("ntt", "ub", "TIMEOUT"), "TIMEOUT"),
        (_sa_check("ntt", "reach", "ERROR"), "ERROR"),
    ]
    for r, word in cases:
        assert _sa.log_word(r) == word, (r, word)
        findings, notes, cannot = _sa.judge("/s", [r], _SA_EX_OK)
        if word == "FAILED" and r["profile"] != "reach":
            assert findings
        if word == "NOTED":
            assert notes and not findings
        if word in ("REACHED", "VERIFIED"):
            assert not findings and not cannot
        if word in ("UNREACHED", "TIMEOUT", "ERROR"):
            assert cannot
    lines = [_sa.log_line(dict(r, seconds=11.6, solver="kissat")) for r, _ in cases[:5]]
    assert "reach REACHED" in lines[0] and "an input reaches its end" in lines[0]
    assert "FAILED" not in lines[0] and "failed" not in lines[0]
    assert "reach UNREACHED" in lines[1] and "no input reaches its end" in lines[1]
    assert "conv  NOTED" in lines[3] and "2 noted" in lines[3] and "FAILED" not in lines[3]
    assert "conv  FAILED" in lines[4] and "1 failed" in lines[4]
    assert len({ln.index(" s  kissat") for ln in lines}) == 1      # the columns line up


def test_source_audit_judge_decides_each_case():
    reach = _sa_check("ntt", "reach", "FAILED",
                      [{"file": "h", "line": 1, "text": "reach: the end of the harness is reachable"}])
    ok = [_sa_check("ntt", "ub"), _sa_check("ntt", "conv", contracts=True), reach]
    assert _sa.judge("/s", ok, _SA_EX_OK) == ([], [], [])
    ub = _sa_check("poly_frommsg", "ub", "FAILED",
                   [{"file": "/s/poly.c", "line": 123, "text": "array.coeffs upper bound"}])
    findings, _, _ = _sa.judge("/s", [ub], _SA_EX_OK)
    assert findings and findings[0].startswith("source: poly.c:123: undefined behaviour")
    narrow = {"file": "/s/ntt.c", "line": 89, "text": "arithmetic overflow on signed type conversion"}
    findings, notes, _ = _sa.judge("/s", [_sa_check("ntt", "conv", "FAILED", [narrow], True)], _SA_EX_OK)
    assert findings and not notes            # with the reductions as contracts: an overflow
    findings, notes, _ = _sa.judge("/s", [_sa_check("poly_reduce", "conv", "FAILED", [narrow])],
                                   _SA_EX_OK)
    assert notes and not findings            # in a reduction's own path: a note
    _, _, cannot = _sa.judge("/s", [_sa_check("ntt", "reach")], _SA_EX_OK)
    assert cannot and "vacuous" in cannot[0]
    _, _, cannot = _sa.judge("/s", [_sa_check("ntt", "ub", "TIMEOUT")], _SA_EX_OK)
    assert cannot
    blind = dict(_SA_EX_OK, controls=dict(_SA_EX_OK["controls"], zetas=False))
    assert _sa.judge("/s", [], blind)[2]
    wrong = dict(_SA_EX_OK, checks=dict(_SA_EX_OK["checks"],
                                         zetas={"cases": 128, "wrong": 1, "first": 1}))
    findings, _, _ = _sa.judge("/s", [], wrong)
    assert findings == ["source: ntt.c: zetas: 1 of 128 wrong, first at 1"]
    # a compiler that shifts negatives logically is not the model the proofs are in
    logical = dict(_SA_EX_OK, model={"arithmetic_shift": False, "narrowing_wraps": True})
    _, _, cannot = _sa.judge("/s", [], logical)
    assert cannot and "arithmetic_shift" in cannot[0]
    _, _, cannot = _sa.judge("/s", [], dict(_SA_EX_OK, model={}))
    assert cannot


def _sa_fake_library(tmp_path, prefix="FOO_", barrett_bug=False, zeta_bug=None):
    """A library with PQClean's file layout and reductions, enough for detect()
    and the exhaustive harness. Its zetas come from FIPS 203's definition."""
    Q = 3329

    def bitrev7(i):
        return int(format(i, "07b")[::-1], 2)
    zetas = []
    for i in range(128):
        z = pow(17, bitrev7(i), Q) * 65536 % Q
        zetas.append(z - Q if z > Q // 2 else z)
    if zeta_bug is not None:
        zetas[zeta_bug] += 1
    d = tmp_path / "lib"
    d.mkdir(parents=True)
    (d / "params.h").write_text("#define KYBER_K 3\n#define KYBER_N 256\n#define KYBER_Q 3329\n"
                                "#define KYBER_INDCPA_MSGBYTES 32\n")
    (d / "reduce.h").write_text("#include <stdint.h>\n#define QINV -3327\n"
                                f"int16_t {prefix}montgomery_reduce(int32_t a);\n"
                                f"int16_t {prefix}barrett_reduce(int16_t a);\n")
    bug = " + (a == 7)" if barrett_bug else ""
    (d / "reduce.c").write_text(
        '#include "params.h"\n#include "reduce.h"\n'
        f"int16_t {prefix}montgomery_reduce(int32_t a) {{\n"
        "    int16_t t = (int16_t)a * QINV;\n"
        "    return (int16_t)((a - (int32_t)t * KYBER_Q) >> 16);\n}\n"
        f"int16_t {prefix}barrett_reduce(int16_t a) {{\n"
        "    const int16_t v = ((1 << 26) + KYBER_Q / 2) / KYBER_Q;\n"
        "    int16_t t = ((int32_t)v * a + (1 << 25)) >> 26;\n"
        f"    t *= KYBER_Q;\n    return a - t{bug};\n}}\n")
    (d / "ntt.h").write_text(f"#include <stdint.h>\nextern const int16_t {prefix}zetas[128];\n"
                             f"void {prefix}ntt(int16_t r[256]);\n")
    (d / "ntt.c").write_text('#include "ntt.h"\n'
                             f"const int16_t {prefix}zetas[128] = {{{', '.join(map(str, zetas))}}};\n")
    (d / "poly.h").write_text(f"void {prefix}poly_reduce(void);\nvoid {prefix}poly_basemul_montgomery(void);\n"
                              f"void {prefix}poly_frommsg(void);\n")
    (d / "poly.c").write_text("")
    (d / "verify.c").write_text(f"void {prefix}cmov_int16(void);\n")
    return str(d)


def _sa_fake_dsa_library(tmp_path, prefix="FOO_", reduce32_bug=False, zeta_bug=None,
                         decompose_bug=False):
    """An ML-DSA-65 library with PQClean's file layout, reductions and rounding,
    enough for detect() and the exhaustive harness. Its zetas come from FIPS
    204's definition, kept static in ntt.c as the reference keeps them."""
    Q = 8380417

    def bitrev8(i):
        return int(format(i, "08b")[::-1], 2)
    zetas = [0]
    for i in range(1, 256):
        z = pow(1753, bitrev8(i), Q) * 2**32 % Q
        zetas.append(z - Q if z > Q // 2 else z)
    if zeta_bug is not None:
        zetas[zeta_bug] += 1
    d = tmp_path / "lib"
    d.mkdir(parents=True)
    (d / "params.h").write_text(
        "#define N 256\n#define Q 8380417\n#define D 13\n#define K 6\n#define L 5\n"
        "#define ETA 4\n#define GAMMA1 (1 << 19)\n#define GAMMA2 ((Q-1)/32)\n")
    (d / "reduce.h").write_text(
        "#include <stdint.h>\n#define QINV 58728449\n"
        f"int32_t {prefix}montgomery_reduce(int64_t a);\nint32_t {prefix}reduce32(int32_t a);\n"
        f"int32_t {prefix}caddq(int32_t a);\nint32_t {prefix}freeze(int32_t a);\n")
    bug = " + (a == 77)" if reduce32_bug else ""
    (d / "reduce.c").write_text(
        '#include "params.h"\n#include "reduce.h"\n'
        f"int32_t {prefix}montgomery_reduce(int64_t a) {{\n"
        "    int32_t t = (int32_t)((uint64_t)a * (uint64_t)QINV);\n"
        "    return (int32_t)((a - (int64_t)t * Q) >> 32);\n}\n"
        f"int32_t {prefix}reduce32(int32_t a) {{\n"
        f"    int32_t t = (a + (1 << 22)) >> 23;\n    return a - t * Q{bug};\n}}\n"
        f"int32_t {prefix}caddq(int32_t a) {{\n    return a + ((a >> 31) & Q);\n}}\n"
        f"int32_t {prefix}freeze(int32_t a) {{\n    return {prefix}caddq({prefix}reduce32(a));\n}}\n")
    (d / "rounding.h").write_text(
        "#include <stdint.h>\n"
        f"int32_t {prefix}power2round(int32_t *a0, int32_t a);\n"
        f"int32_t {prefix}decompose(int32_t *a0, int32_t a);\n"
        f"int32_t {prefix}use_hint(int32_t a, unsigned int hint);\n")
    corner = "" if decompose_bug else "    *a0 -= (((Q - 1) / 2 - *a0) >> 31) & Q;\n"
    (d / "rounding.c").write_text(
        '#include "params.h"\n#include "rounding.h"\n'
        f"int32_t {prefix}power2round(int32_t *a0, int32_t a) {{\n"
        "    int32_t a1 = (a + (1 << (D - 1)) - 1) >> D;\n"
        "    *a0 = a - (a1 << D);\n    return a1;\n}\n"
        f"int32_t {prefix}decompose(int32_t *a0, int32_t a) {{\n"
        "    int32_t a1 = (a + 127) >> 7;\n    a1 = (a1 * 1025 + (1 << 21)) >> 22;\n"
        f"    a1 &= 15;\n    *a0 = a - a1 * 2 * GAMMA2;\n{corner}    return a1;\n}}\n"
        f"int32_t {prefix}use_hint(int32_t a, unsigned int hint) {{\n"
        f"    int32_t a0, a1 = {prefix}decompose(&a0, a);\n"
        "    if (hint == 0)\n        return a1;\n"
        "    return a0 > 0 ? (a1 + 1) & 15 : (a1 - 1) & 15;\n}\n")
    (d / "ntt.h").write_text(f"#include <stdint.h>\n#include \"params.h\"\n"
                             f"void {prefix}ntt(int32_t a[N]);\n"
                             f"void {prefix}invntt_tomont(int32_t a[N]);\n")
    (d / "ntt.c").write_text('#include "ntt.h"\n#include "reduce.h"\n'
                             f"static const int32_t zetas[N] = {{{', '.join(map(str, zetas))}}};\n"
                             f"void {prefix}ntt(int32_t a[N]) {{ (void)a; (void)zetas; }}\n"
                             f"void {prefix}invntt_tomont(int32_t a[N]) {{ (void)a; }}\n")
    (d / "poly.h").write_text("#include <stdint.h>\n#include \"params.h\"\n"
                              "typedef struct { int32_t coeffs[N]; } poly;\n"
                              f"void {prefix}poly_reduce(poly *a);\n"
                              f"void {prefix}poly_pointwise_montgomery(poly *c, const poly *a, "
                              "const poly *b);\n"
                              f"int {prefix}poly_chknorm(const poly *a, int32_t B);\n")
    (d / "poly.c").write_text("")
    return str(d)


def test_source_audit_reads_an_ml_dsa_layout(tmp_path):
    src = _sa_fake_dsa_library(tmp_path)
    lay = _sa.detect(src)
    assert lay["scheme"] == "ML-DSA" and lay["parameter_set"] == "ML-DSA-65"
    assert lay["prefix"] == "FOO_"
    # the reference keeps its zeta table static and unprefixed
    assert lay["symbols"] == {"zetas": "zetas"}
    assert "-DPQV_SYM_zetas=zetas" in _sa._defines(lay)
    with pytest.raises(_sa.Unavailable, match="ML-DSA has no role barrett_reduce"):
        _sa.detect(src, symbols={"barrett_reduce": "f"})
    import os as _os
    _os.remove(_os.path.join(src, "rounding.c"))
    with pytest.raises(_sa.Unavailable, match="ML-DSA source layout.*missing rounding.c"):
        _sa.detect(src)
    # a params.h of neither scheme
    other = tmp_path / "other"
    other.mkdir()
    (other / "params.h").write_text("#define N 256\n")
    with pytest.raises(_sa.Unavailable, match="neither"):
        _sa.detect(str(other))


def test_source_audit_judges_ml_dsa_by_its_own_checks():
    ok = {"checks": {n: {"cases": 1, "wrong": 0, "first": None}
                     for n in _sa.SCHEMES["ML-DSA"]["checks"]},
          "controls": {n: True for n in _sa.SCHEMES["ML-DSA"]["checks"]},
          "model": {"arithmetic_shift": True, "narrowing_wraps": True},
          "ubsan_report": None}
    assert _sa.judge("/s", [], ok, "ML-DSA") == ([], [], [])
    # ML-KEM's checks are not ML-DSA's: judged as ML-KEM, nothing ran
    assert _sa.judge("/s", [], ok, "ML-KEM")[2]
    wrong = dict(ok, checks=dict(ok["checks"], decompose={"cases": 8380417, "wrong": 3,
                                                          "first": 8380416}))
    findings, _, cannot = _sa.judge("/s", [], wrong, "ML-DSA")
    assert not cannot and findings == ["source: rounding.c: decompose: 3 of 8380417 wrong, "
                                       "first at 8380416"]
    ubsan = dict(ok, ubsan_report="rounding.c:12:9: runtime error: signed integer overflow")
    findings, _, _ = _sa.judge("/s", [], ubsan, "ML-DSA")
    assert findings and findings[0].startswith("source: rounding.c:12: UBSan")


@pytest.mark.slow
@pytest.mark.skipif(not (_sa_shutil.which("cc") or _sa_shutil.which("gcc")), reason="needs a C compiler")
def test_source_audit_exhaustive_ml_dsa_and_its_controls(tmp_path):
    """ML-DSA's exhaustive test: four 2^32-input sweeps (about 40 s), the zeta
    table and FIPS 204's rounding. A correct library is clean with every
    control caught; planted bugs in reduce32, a zeta and decompose's q - 1
    case are each counted, in the file they are in."""
    cc = _sa_shutil.which("cc") or _sa_shutil.which("gcc")
    good = _sa_fake_dsa_library(tmp_path / "a")
    ex = _sa.exhaustive(good, _sa.detect(good), cc)
    assert "error" not in ex, ex
    assert set(ex["checks"]) == set(_sa.SCHEMES["ML-DSA"]["checks"])
    assert all(c["wrong"] == 0 for c in ex["checks"].values()), ex["checks"]
    assert ex["checks"]["caddq"]["cases"] == 2**32
    assert ex["checks"]["montgomery_reduce"]["cases"] == 2**32
    assert all(ex["controls"].values()) and all(ex["model"].values())
    assert _sa.judge(good, [], ex, "ML-DSA") == ([], [], [])
    bad = _sa_fake_dsa_library(tmp_path / "b", reduce32_bug=True, zeta_bug=9,
                               decompose_bug=True)
    ex = _sa.exhaustive(bad, _sa.detect(bad), cc)
    wrong = {n: c["wrong"] for n, c in ex["checks"].items() if c["wrong"]}
    # reduce32's bug also reaches freeze, and decompose's reaches use_hint
    assert set(wrong) == {"reduce32", "freeze", "zetas", "decompose", "use_hint"}, wrong
    assert wrong["reduce32"] == 1 and wrong["zetas"] == 1
    findings, _, cannot = _sa.judge(bad, [], ex, "ML-DSA")
    assert not cannot and any(f.startswith("source: rounding.c: decompose:") for f in findings)
    assert any(f.startswith("source: ntt.c: zetas: 1 of 255 wrong, first at 9") for f in findings)


def test_source_audit_needs_z3_for_ml_dsa_montgomery(tmp_path, monkeypatch):
    """ML-DSA's montgomery_reduce is proved with Z3; without it the job says so
    and decides nothing."""
    src = _sa_fake_dsa_library(tmp_path)
    r = _sa.check(src, _sa.detect(src), "montgomery_reduce", "ub", z3=False)
    assert r["result"] == "ERROR" and "z3 not in PATH" in r["error"]
    assert _sa.judge(src, [r], {"error": "not run"}, "ML-DSA")[2]


def test_source_audit_runs_each_job_with_its_solver(tmp_path, monkeypatch):
    """Each job runs with the solver its table names, and its result says
    which ran. A solver the scheme requires (ML-DSA: Kissat and Z3) that is
    missing is an error; one it does not (ML-KEM: Kissat) gives way to
    CBMC's MiniSat, and the result says so. The reach run uses the job's
    solver too, so its expected failure shows that solver can report one."""
    runs = []

    def cbmc(args, timeout, memory_gb=8):
        runs.append(args)
        return {"result": "VERIFIED", "properties": 1, "failed": [], "no_body": [],
                "seconds": 0.1, "error": None}
    monkeypatch.setattr(_sa, "_cbmc", cbmc)
    monkeypatch.setattr(_sa, "_split", lambda args, timeout, memory_gb, profile="ub":
                        cbmc(args, timeout))

    def solver(args):
        if "--z3" in args:
            return "z3"
        i = args.index("--external-sat-solver") if "--external-sat-solver" in args else None
        return args[i + 1] if i is not None else "minisat"
    kem = _sa_fake_library(tmp_path / "kem")
    r = _sa.check(kem, _sa.detect(kem), "ntt", "ub", kissat=True)
    assert r["solver"] == "kissat" and solver(runs[-1]) == "kissat"
    r = _sa.check(kem, _sa.detect(kem), "ntt", "ub", kissat=False)
    assert r["result"] == "VERIFIED" and r["solver"] == "minisat" and solver(runs[-1]) == "minisat"
    r = _sa.check(kem, _sa.detect(kem), "ntt", "reach", kissat=True)
    assert r["solver"] == "kissat" and solver(runs[-1]) == "kissat"
    r = _sa.check(kem, _sa.detect(kem), "poly_reduce", "ub", kissat=True)
    assert r["solver"] == "minisat" and solver(runs[-1]) == "minisat"
    dsa = _sa_fake_dsa_library(tmp_path / "dsa")
    n = len(runs)
    r = _sa.check(dsa, _sa.detect(dsa), "invntt_tomont", "ub", kissat=False)
    assert r["result"] == "ERROR" and "kissat not in PATH" in r["error"] and len(runs) == n
    r = _sa.check(dsa, _sa.detect(dsa), "invntt_tomont", "ub", kissat=True)
    assert r["solver"] == "kissat" and solver(runs[-1]) == "kissat"
    r = _sa.check(dsa, _sa.detect(dsa), "montgomery_reduce", "ub", z3=True)
    assert r["solver"] == "z3" and solver(runs[-1]) == "z3"


def test_source_audit_refuses_ml_dsa_without_its_solvers(tmp_path, monkeypatch):
    """An ML-DSA audit without Kissat or Z3 decides nothing, and says which
    is missing and how to get it, before running anything."""
    dsa = _sa_fake_dsa_library(tmp_path)
    monkeypatch.setattr(_sa, "tools", lambda: {"cbmc": "5.95.1", "cc": "cc", "cc_path": "cc",
                                               "kissat": None, "z3": "Z3 version 4.8.12"})
    monkeypatch.setattr(_sa, "selftest", lambda *a, **k: pytest.fail("ran the self-test"))
    r = _sa.pqverify_audit_source(dsa)
    assert r["status"] == "CANNOT VERIFY" and r["checks"] == []
    assert "kissat" in r["reason"] and "arminbiere/kissat" in r["reason"] and "z3" not in r["reason"]
    from pq_verify.report import to_json_source_audit
    row = dict(_sa_check("ntt", "ub"), solver="kissat")
    doc = to_json_source_audit({"source": dsa, "status": "VERIFIED", "verified": True,
                                "checks": [row], "exhaustive": _SA_EX_OK, "findings": [],
                                "notes": [], "reason": None, "artifact": None})
    assert doc["checks"][0]["solver"] == "kissat"


def test_source_audit_detects_the_layout_and_refuses_others(tmp_path):
    src = _sa_fake_library(tmp_path)
    lay = _sa.detect(src)
    assert lay["prefix"] == "FOO_" and lay["parameter_set"] == "ML-KEM-768"
    assert lay["symbols"] == {}
    # a role the library names otherwise: refused until it is named
    import os as _os
    ntt_c = _os.path.join(src, "ntt.c")
    text = open(ntt_c).read()
    open(ntt_c, "w").write(text.replace("FOO_zetas", "kyber_table"))
    ntt_h = _os.path.join(src, "ntt.h")
    header = open(ntt_h).read()
    open(ntt_h, "w").write(header.replace("FOO_zetas", "kyber_table"))
    with pytest.raises(_sa.Unavailable, match="zetas.*--source-symbol"):
        _sa.detect(src)
    lay = _sa.detect(src, symbols={"zetas": "kyber_table"})
    assert lay["symbols"] == {"zetas": "kyber_table"}
    assert "-DPQV_SYM_zetas=kyber_table" in _sa._defines(lay)
    with pytest.raises(_sa.Unavailable, match="no role"):
        _sa.detect(src, symbols={"keccak": "f"})
    open(ntt_c, "w").write(text)
    open(ntt_h, "w").write(header)
    import os as _os
    _os.remove(_os.path.join(src, "verify.c"))
    with pytest.raises(_sa.Unavailable, match="missing verify.c"):
        _sa.detect(src)
    other = tmp_path / "other"
    other.mkdir()
    with pytest.raises(_sa.Unavailable):
        _sa.detect(str(other))
    art = _sa.artifact(src)
    assert art["bound"] and len(art["sha256"]) == 64 and "reduce.c" in art["files"]


@pytest.mark.skipif(not (_sa_shutil.which("cc") or _sa_shutil.which("gcc")), reason="needs a C compiler")
def test_source_audit_refuses_source_that_could_change_what_a_harness_means(tmp_path):
    """A CBMC directive, a name the harnesses reserve, or inline assembly with
    an instruction, in a compiled file or any header it includes, is CANNOT
    VERIFY. Comments, and an empty asm template (a compiler barrier, as in
    PQClean's compat.h), are not."""
    import os as _os
    cc = _sa_shutil.which("cc") or _sa_shutil.which("gcc")
    src = _sa_fake_library(tmp_path)
    lay = _sa.detect(src)
    reduce_c = _os.path.join(src, "reduce.c")
    clean = open(reduce_c).read()
    allowed = ("/* asm, __CPROVER_assume(0), nondet_x */\n// PQV_SYM_ntt\n"
               "static inline void barrier(int b) { __asm__(\"\" : \"+r\"(b) : ); }\n")
    open(reduce_c, "w").write(allowed + clean)
    _sa.screen(src, lay, cc)
    for bad, why in (('#pragma CPROVER check disable "signed-overflow"\n', "CBMC directive"),
                     ("#define __CPROVER_assert(c, m)\n", "CBMC directive"),
                     ("#define nondet_int16() 0\n", "harnesses reserve"),
                     ('static int f(int x) { __asm__("negl %0" : "+r"(x)); return x; }\n',
                      "inline assembly")):
        open(reduce_c, "w").write(bad + clean)
        with pytest.raises(_sa.Unavailable, match=why):
            _sa.screen(src, lay, cc)
    # a header the source includes from another directory is screened too
    inc = tmp_path / "inc"
    inc.mkdir()
    (inc / "extra.h").write_text("#define CHECK __CPROVER_assume(0)\n")
    open(reduce_c, "w").write('#include "extra.h"\n' + clean)
    lay = _sa.detect(src, [str(inc)])
    with pytest.raises(_sa.Unavailable, match="extra.h:1 holds"):
        _sa.screen(src, lay, cc)


@pytest.mark.skipif(not (_sa_shutil.which("cc") or _sa_shutil.which("gcc")), reason="needs a C compiler")
def test_source_audit_holds_the_library_to_fips_203_constants(tmp_path):
    """The harnesses state their bounds in the library's KYBER_N and KYBER_Q;
    a params.h with other values is not ML-KEM and must not build."""
    import os as _os
    cc = _sa_shutil.which("cc") or _sa_shutil.which("gcc")
    src = _sa_fake_library(tmp_path)
    params = _os.path.join(src, "params.h")
    text = open(params).read()
    open(params, "w").write(text.replace("KYBER_Q 3329", "KYBER_Q 7681"))
    ex = _sa.exhaustive(src, _sa.detect(src), cc)
    assert "not FIPS 203's" in ex["error"]
    assert _sa.judge(src, [], ex)[2]                      # CANNOT VERIFY


@pytest.mark.skipif(not (_sa_shutil.which("cc") or _sa_shutil.which("gcc")), reason="needs a C compiler")
def test_source_audit_exhaustive_check_and_its_controls(tmp_path):
    cc = _sa_shutil.which("cc") or _sa_shutil.which("gcc")
    (tmp_path / "a").mkdir()
    good = _sa_fake_library(tmp_path / "a")
    ex = _sa.exhaustive(good, _sa.detect(good), cc)
    assert all(ex["controls"].values()) and set(ex["controls"]) == {
        "barrett_reduce", "montgomery_reduce", "zetas"}
    assert {n: c["wrong"] for n, c in ex["checks"].items()} == {
        "barrett_reduce": 0, "montgomery_reduce": 0, "zetas": 0}
    assert ex["checks"]["montgomery_reduce"]["cases"] == 218169344
    assert ex["model"] == {"arithmetic_shift": True, "narrowing_wraps": True}
    (tmp_path / "c").mkdir()        # its reductions and table under names of its own
    renamed = _sa_fake_library(tmp_path / "c", prefix="kyber_")
    lay = _sa.detect(renamed)
    for f in ("reduce.c", "reduce.h", "ntt.c", "ntt.h"):
        path = _pathlib.Path(renamed) / f
        path.write_text(path.read_text().replace("kyber_montgomery_reduce", "mont_red")
                        .replace("kyber_zetas", "zeta_tab"))
    lay = _sa.detect(renamed, symbols={"montgomery_reduce": "mont_red", "zetas": "zeta_tab"})
    ex = _sa.exhaustive(renamed, lay, cc)
    assert {n: c["wrong"] for n, c in ex["checks"].items()} == {
        "barrett_reduce": 0, "montgomery_reduce": 0, "zetas": 0}
    (tmp_path / "b").mkdir()
    bad = _sa_fake_library(tmp_path / "b", zeta_bug=5, barrett_bug=True)
    ex = _sa.exhaustive(bad, _sa.detect(bad), cc)
    assert ex["checks"]["zetas"]["wrong"] == 1 and ex["checks"]["zetas"]["first"] == 5
    assert ex["checks"]["barrett_reduce"]["wrong"] == 1 and ex["checks"]["barrett_reduce"]["first"] == 7
    findings, _, cannot = _sa.judge(bad, [], ex)
    assert not cannot and len(findings) == 2


@pytest.mark.skipif(not _sa_shutil.which("cbmc"), reason="needs cbmc")
def test_source_audit_cbmc_selftest_reports_each_planted_defect():
    rows = _sa.selftest()
    assert [r["control"] for r in rows] == [c[0] for c in _sa.SELFTEST]
    assert all(r["ok"] for r in rows), rows
    # selftest_model must verify; the planted defects must fail; and the call
    # with no body, which CBMC itself verifies, must be refused
    results = {r["control"]: r["result"] for r in rows}
    assert results["selftest_model"] == "VERIFIED"
    assert results["selftest_no_body"] == "ERROR"


@pytest.mark.skipif(not _sa_shutil.which("cbmc"), reason="needs cbmc")
def test_source_audit_selftest_catches_a_solver_that_cannot_find_a_failure(tmp_path, monkeypatch):
    """Each solver a job runs with must report the planted out-of-bounds
    write through CBMC, and pass selftest_model. One that always answers
    UNSAT, or none at all, fails its control, so the audit decides nothing."""
    liar, mute = tmp_path / "liar", tmp_path / "mute"
    liar.write_text("#!/bin/sh\necho 's UNSATISFIABLE'\nexit 20\n")
    mute.write_text("#!/bin/sh\nexit 0\n")
    for f in (liar, mute):
        f.chmod(0o755)
    monkeypatch.setitem(_sa.SOLVER_FLAGS, "liar", ["--external-sat-solver", str(liar)])
    monkeypatch.setitem(_sa.SOLVER_FLAGS, "mute", ["--external-sat-solver", str(mute)])
    rows = {r["control"]: r for r in _sa.selftest(solvers=["liar", "mute"])}
    assert not rows["selftest_bounds (liar)"]["ok"]
    assert rows["selftest_bounds (liar)"]["result"] == "VERIFIED"
    assert not rows["selftest_bounds (mute)"]["ok"] and not rows["selftest_model (mute)"]["ok"]
    assert all(rows[c[0]]["ok"] for c in _sa.SELFTEST)
    present = [n for n in ("kissat", "z3") if _sa_shutil.which(n)]
    if present:
        rows = _sa.selftest(solvers=present)
        assert all(r["ok"] for r in rows), rows
        assert {r["control"] for r in rows} >= {f"selftest_bounds ({n})" for n in present}


def test_source_audit_reports_a_cbmc_that_died_or_ran_out_of_memory(monkeypatch):
    import subprocess as _subprocess

    def run(out, code):
        def fake(*a, **k):
            return _subprocess.CompletedProcess(a[0], code, out, "")
        monkeypatch.setattr(_sa.subprocess, "run", fake)
        return _sa._cbmc(["x.c"], 10)
    r = run("Out of memory\n", 6)
    assert r["result"] == "ERROR" and "out of memory under the 8 GB limit" in r["error"]
    r = run("", -9)
    assert r["result"] == "ERROR" and r["error"] == "killed by signal 9"
    assert _sa.judge("/s", [dict(r, function="ntt", profile="ub", contracts=True)],
                     _SA_EX_OK)[2]                        # decided nothing: CANNOT VERIFY


def test_source_audit_refuses_a_call_with_no_body(monkeypatch):
    """CBMC takes a call to a function it has no body for to do nothing, so an
    NTT whose definition is elsewhere would keep its input's bounds and pass.
    Only the harnesses' own nondet_ inputs may have no body."""
    import subprocess as _subprocess

    def run(out):
        def fake(*a, **k):
            return _subprocess.CompletedProcess(a[0], 0, out, "")
        monkeypatch.setattr(_sa.subprocess, "run", fake)
        return _sa._cbmc(["x.c"], 10)
    passed = "\n** Results:\n** 0 of 11 failed (1 iterations)\nVERIFICATION SUCCESSFUL\n"
    r = run("**** WARNING: no body for function PQCLEAN_MLKEM768_CLEAN_ntt" + passed)
    assert r["result"] == "ERROR" and r["no_body"] == ["PQCLEAN_MLKEM768_CLEAN_ntt"]
    assert r["error"].startswith("no body for PQCLEAN_MLKEM768_CLEAN_ntt")
    assert _sa.judge("/s", [dict(r, function="ntt", profile="ub", contracts=True)],
                     _SA_EX_OK)[2]                        # CANNOT VERIFY, not a pass
    r = run("**** WARNING: no body for function nondet_int16" + passed)
    assert r["result"] == "VERIFIED" and r["no_body"] == []
    assert {"nondet_int", "nondet_int16", "nondet_uint8"} <= _sa._NONDET


def test_source_audit_schedules_cbmc_runs_within_memory():
    """At most `workers` runs at once, their peaks summing within the budget,
    and a run bigger than the budget alone; results in the tasks' order."""
    import threading, time as _time
    lock, running, seen = threading.Lock(), [], []
    costs = {"a": 10.0, "b": 10.0, "c": 4.0, "d": 1.0, "e": 1.0, "f": 20.0}

    def run(t):
        with lock:
            running.append(t)
            seen.append((sum(costs[x] for x in running), len(running), list(running)))
        _time.sleep(0.05)
        with lock:
            running.remove(t)
        return t.upper()
    out = _sa._schedule(list("abcdef"), run, 3, costs.get, 12.0)
    assert out == list("ABCDEF")
    assert all(n <= 3 for _, n, _ in seen)
    assert all(total <= 12.0 or members == ["f"] for total, _, members in seen)


def test_source_audit_split_checks_every_property_exactly_once(monkeypatch):
    """A split job checks its properties in three groups, each its own CBMC
    run; every property CBMC lists is in exactly one, or the run is refused,
    and a failure in any group fails the job."""
    full = {"f.overflow.1": ("arithmetic overflow on signed * in (int64_t)z * (signed long int)a[0]",
                             "ntt.c", "58"),
            "f.overflow.2": ("arithmetic overflow on signed - in a - t", "ntt.c", "59"),
            "s.assertion.1": ("montgomery_reduce contract: input in {-2^31 q, ..., 2^31 q - 1}",
                              "stubs.c", "11"),
            "h.assertion.1": ("ntt: every output in (-9q, 9q)", "h_ntt.c", "19")}
    lean = {k: v for k, v in full.items() if k != "s.assertion.1"}
    calls, verdicts, bounded = [], {}, set()

    def properties(args, timeout):
        return dict(lean if "-DPQV_NO_PRECONDITION" in args else full)

    def cbmc(args, timeout, memory_gb=8):
        chosen = sorted(args[i + 1] for i, a in enumerate(args) if a == "--property")
        calls.append(("-DPQV_NO_PRECONDITION" in args, chosen))
        bad = [n for n in chosen if verdicts.get(n) == "FAILED"]
        return {"result": "FAILED" if bad else "VERIFIED", "properties": len(chosen),
                "failed": [{"property": n, "class": "undefined behaviour or a false property",
                            "file": "ntt.c", "line": 1, "text": "x"} for n in bad],
                "no_body": [], "seconds": 1.0, "error": None}
    monkeypatch.setattr(_sa, "_properties", properties)
    monkeypatch.setattr(_sa, "_cbmc", cbmc)
    monkeypatch.setattr(_sa, "_type_bounded", lambda args, timeout: set(bounded))
    r = _sa._split(["x.c"], 10, 8)
    assert r["result"] == "VERIFIED" and r["properties"] == 4 and r["by_types"] == []
    assert calls == [(True, ["f.overflow.2", "h.assertion.1"]), (False, ["s.assertion.1"]),
                     (True, ["f.overflow.1"])]
    # a product its operands' types bound is decided without the solver
    bounded.add(("ntt.c", "58", full["f.overflow.1"][0]))
    calls.clear()
    r = _sa._split(["x.c"], 10, 8)
    assert r["result"] == "VERIFIED" and r["by_types"] == ["f.overflow.1"]
    assert [c[1] for c in calls] == [["f.overflow.2", "h.assertion.1"], ["s.assertion.1"]]
    bounded.clear()
    # conv adds only conversion checks, in the rest group: the others are ub's
    calls.clear()
    r = _sa._split(["x.c"], 10, 8, "conv")
    assert r["result"] == "VERIFIED" and [c[1] for c in calls] == [["f.overflow.2",
                                                                    "h.assertion.1"]]
    verdicts["f.overflow.1"] = "FAILED"
    r = _sa._split(["x.c"], 10, 8)
    assert r["result"] == "FAILED" and [f["property"] for f in r["failed"]] == ["f.overflow.1"]
    # a property only one build has would be checked by no group: refused
    lean["only.lean"] = ("array bounds", "ntt.c", "60")
    r = _sa._split(["x.c"], 10, 8)
    assert r["result"] == "ERROR" and "cover every property" in r["error"]
    del lean["only.lean"]
    # a name the lean build gives another property: the names cover, the
    # properties do not, so it is refused too
    lean["f.overflow.2"], lean["h.assertion.1"] = lean["h.assertion.1"], lean["f.overflow.2"]
    r = _sa._split(["x.c"], 10, 8)
    assert r["result"] == "ERROR" and "cover every property" in r["error"]


def test_source_audit_split_reach_needs_its_assertion(monkeypatch):
    """A split job's reach run checks only its reach assertion; a harness
    without one cannot show its end is reachable, so the run is an error."""
    monkeypatch.setattr(_sa, "detect", lambda *a, **k: None)
    layout = {"scheme": "ML-DSA", "prefix": "P_", "symbols": {"zetas": "zetas"}, "includes": []}
    listed, calls = {}, []
    monkeypatch.setattr(_sa, "_properties", lambda args, timeout: dict(listed))

    def cbmc(args, timeout, memory_gb=8):
        calls.append(sorted(args[i + 1] for i, a in enumerate(args) if a == "--property"))
        return {"result": "FAILED", "properties": 1, "failed": [], "no_body": [],
                "seconds": 0.1, "error": None}
    monkeypatch.setattr(_sa, "_cbmc", cbmc)
    listed.update({"h.assertion.1": ("ntt: every output in (-9q, 9q)", "h_ntt.c", "19"),
                   "h.assertion.2": ("reach: the end of the harness is reachable", "h_ntt.c", "21")})
    r = _sa.check("/lib", layout, "ntt", "reach", kissat=True)
    assert r["result"] == "FAILED" and calls == [["h.assertion.2"]]
    del listed["h.assertion.2"]
    r = _sa.check("/lib", layout, "ntt", "reach", kissat=True)
    assert r["result"] == "ERROR" and "no reach assertion" in r["error"] and len(calls) == 1


@pytest.mark.skipif(not _sa_shutil.which("cbmc"), reason="needs cbmc")
def test_source_audit_decides_a_product_by_its_operand_types(tmp_path):
    """From CBMC's own typed program: an int32 by an int32 in int64 cannot
    overflow; an int64 by an int64 can, and stays a check."""
    src = tmp_path / "t.c"
    src.write_text("#include <stdint.h>\nint32_t nondet_int32(void);\n"
                   "int64_t nondet_int64(void);\nint64_t g, h;\nvoid harness(void) {\n"
                   "  int32_t x = nondet_int32(), y = nondet_int32();\n"
                   "  int64_t u = nondet_int64(), v = nondet_int64();\n"
                   "  g = (int64_t)x * y;\n  h = u * v;\n}\n")
    found = _sa._type_bounded([str(src), "--function", "harness", "--signed-overflow-check"], 60)
    assert {line for _, line, _ in found} == {"8"}


def test_source_audit_report_counts_only_what_was_decided():
    from pq_verify.report import to_json_source_audit, to_sarif
    reach = _sa_check("ntt", "reach", "FAILED",
                      [{"file": "h", "line": 1, "text": "reach: the end of the harness is reachable"}])
    note = _sa_check("poly_reduce", "conv", "FAILED",
                     [{"file": "r", "line": 39, "text": "arithmetic overflow on signed type conversion"}])
    result = {"source": "/s", "status": "FINDINGS PRESENT", "verified": False,
              "checks": [_sa_check("ntt", "ub"), reach, note, _sa_check("ntt", "conv", "TIMEOUT")],
              "exhaustive": _SA_EX_OK, "findings": ["source: ntt.c:89: a value does not fit"],
              "finding_rules": ["PQV010"], "finding_keys": ["cbmc:ntt:ub:ntt.c:overflow"],
              "notes": ["n"], "reason": None, "artifact": None}
    doc = to_json_source_audit(result)
    assert doc["schema"] == "pq-verify/source-audit-result" and not doc["verified"]
    assert doc["summary"]["checks_passed"] == 6 and doc["summary"]["checks_total"] == 7
    # a result without a target, as before: the finding's file and line read from its words
    sarif = to_sarif([{"name": "source", "findings": doc["findings"],
                       "finding_rules": doc["finding_rules"],
                       "finding_keys": doc["finding_keys"]}])
    hit = sarif["runs"][0]["results"][0]
    assert hit["ruleId"] == "PQV010"
    loc = hit["locations"][0]["physicalLocation"]
    assert loc["artifactLocation"]["uri"] == "ntt.c" and loc["region"]["startLine"] == 89
    gone = to_json_source_audit(dict(result, status="CANNOT VERIFY", findings=[],
                                     finding_rules=[], finding_keys=[], reason="r"))
    assert gone["findings"] == ["cannot verify: r"] and gone["finding_rules"] == ["PQV000"]
    assert gone["finding_keys"] == ["cannot-verify"] and gone["finding_locations"] == [None]


def test_source_audit_cli_gates_a_source_it_cannot_read(tmp_path, capsys):
    from pq_verify.cli import main
    missing = str(tmp_path / "absent")
    assert main(["--audit-source", missing]) == 1
    assert main(["--audit-source", missing, "--no-fail"]) == 0
    assert main(["--source-include", str(tmp_path)]) == 2
    assert main(["--source-symbol", "ntt=f"]) == 2
    assert main(["--audit-source", missing, "--source-symbol", "keccak=f"]) == 2
    assert main(["--audit-source", missing, "--source-symbol", "ntt"]) == 2
    assert "CANNOT VERIFY" in capsys.readouterr().out


# ----------------------------------------------------------------------
# --audit-contained: a library in pq-verify's contained worker, scored in
# pq-verify's own process. tests/data/mlkem_ref.c is a small correct ML-KEM
# with compile-time defects; tests/data/contained_acts.c plants one behaviour
# per -DACT_* in an otherwise correct library.
# ----------------------------------------------------------------------

def _contained_or_skip():
    from pq_verify import contained
    why = contained.available()
    if why:
        pytest.skip(why)
    return contained


def _contained_lib(tmp_path, act=None, path=None, k=2, defines=()):
    import shutil, subprocess
    # Skip before compiling: contained_acts.c is Linux code (O_TMPFILE, /proc),
    # and where the worker cannot run, its compile error says nothing.
    _contained_or_skip()
    data = pathlib.Path(__file__).resolve().parent / "data"
    so = tmp_path / f"lib{act or 'ref'}{k}{''.join(d.split('=')[0] for d in defines)}.so"
    cmd = [shutil.which("cc") or "gcc", "-std=gnu11", "-O1", "-fPIC", "-shared", f"-DK={k}",
           *(f"-D{d}" for d in defines)]
    if act:
        cmd += ["-DPQV_HOOK=pqv_act", f"-DACT_{act}"] + ([f'-DACT_PATH="{path}"'] if path else [])
    cmd += ["-o", str(so), str(data / "mlkem_ref.c")]
    cmd += ([str(data / "contained_acts.c")] if act else []) + ["-lpthread"]
    subprocess.run(cmd, check=True, capture_output=True)
    return str(so)


def _contained(so, param_set="ML-KEM-512", **kw):
    """A quick contained audit: NIST's vectors only, unless asked for more."""
    C = _contained_or_skip()
    for k, v in (("accumulated", 0), ("edge", False), ("fresh", 0), ("timeout", 20)):
        kw.setdefault(k, v)
    return C.pqverify_audit_contained(so, param_set, verbose=False, **kw)


@pytest.mark.parametrize("breaks, why", [
    ("close", "the harness could not be stopped cleanly: [Errno 5] Input/output error"),
    ("ended", "the audit could not be finished: [Errno 5] Input/output error"),
], ids=["stopping the worker", "the last checks"])
def test_a_contained_audit_that_cannot_end_cleanly_cannot_verify(tmp_path, monkeypatch,
                                                                breaks, why):
    """Stopping the worker and its tree is part of containment. An error
    stopping it, or in the checks made after it stopped, escaped as a
    traceback with no report. CANNOT VERIFY, exit 1, the reason kept."""
    import json
    C = _contained_or_skip()
    so = _contained_lib(tmp_path)
    if breaks == "close":
        real = C.ContainedHarness.close

        def close(self):
            first = not self._closed
            real(self)
            if first:
                raise OSError(5, "Input/output error")
        monkeypatch.setattr(C.ContainedHarness, "close", close)
    else:
        def ended(self):
            raise OSError(5, "Input/output error")
        monkeypatch.setattr(C.ContainedHarness, "ended", ended)
    out = tmp_path / "c.json"
    code, text = _cli("--audit-contained", so, "ML-KEM-512", "--accumulated", "0",
                      "--json", str(out))
    doc = json.loads(out.read_text())
    assert code == 1 and (doc["status"], doc["verified"]) == ("CANNOT VERIFY", False), text
    assert [f for f in doc["findings"] if why in f], doc["findings"]


def _stopped_by_the_filter(r):
    return (r["status"] == "FINDINGS PRESENT" and _failing(r) == {"containment"}
            and r["failures"][0]["case"] == "ISO-SECCOMP-VIOLATION"
            and r["containment"]["worker_ended"] == "killed by SIGSYS")


def test_contained_audit_verifies_a_correct_library(tmp_path):
    import hashlib
    pytest.importorskip("kyber_py")
    so = _contained_lib(tmp_path)
    r = _contained(so, edge=True, accumulated=100, fresh=4)
    assert r["status"] == "VERIFIED", r.get("reason") or r["failures"][:3]
    assert {"keyGen", "encaps", "decaps", "ekCheck", "dkCheck", "edgeEk", "accumulated",
            "fresh:keyGen", "fresh:encaps", "fresh:decaps", "fresh:ekCheck", "fresh:dkCheck",
            "containment", "bounds"} <= set(r["detail"])
    assert r["detail"]["fresh:decaps"] == (4, 4) and r["detail"]["containment"] == (1, 1)
    c = r["containment"]
    assert (c["seccomp"], c["no_new_privs"], c["capabilities"]) == ("filter", True, "none")
    assert c["core_dump_limit"] == "zero"
    assert c["confirmed_before_load"] is True and c["library_mapped_before_asked"] is False
    assert c["escapees"] == [] and c["sealed_copy_unchanged"] is True
    assert c["file_on_disk_changed_during_audit"] is False
    # bound to the file's bytes, and the sealed copy is what the worker mapped
    digest = hashlib.sha256(open(so, "rb").read()).hexdigest()
    assert r["artifact"]["sha256"] == digest and r["artifact"]["bound"] is True
    assert [o["sha256"] for o in r["loaded_objects"] if o.get("sealed_copy_of")] == [digest]
    assert r["symbols"]["keypair"] == "pqvref_mlkem512_keypair_derand"


@pytest.mark.parametrize("k,param_set", [(3, "ML-KEM-768"), (4, "ML-KEM-1024")])
def test_contained_audit_serves_every_parameter_set(tmp_path, k, param_set):
    r = _contained(_contained_lib(tmp_path, k=k), param_set)
    assert r["status"] == "VERIFIED", r.get("reason") or r["failures"][:3]
    assert r["detail"]["keyGen"] == (25, 25) and r["detail"]["decaps"] == (10, 10)


def test_the_fresh_seed_is_new_each_run_reported_and_replayable(tmp_path):
    """The questions NIST never published come from a seed drawn for the run.
    It is in the result; a second run draws another; and handing one back
    reproduces the run, which the result then says is a replay."""
    pytest.importorskip("kyber_py")
    from pq_verify.harness_audit import fresh_kem_sets
    C = _contained_or_skip()
    so = _contained_lib(tmp_path)
    sent = []
    spawn = C.ContainedHarness._spawn

    class Tap:                              # everything written to the worker
        def __init__(self, f):
            self.f = f

        def write(self, b):
            sent.append(bytes(b))
            return self.f.write(b)

        def __getattr__(self, name):
            return getattr(self.f, name)

    def tapped(self):
        proc = spawn(self)
        proc.stdin = Tap(proc.stdin)
        return proc

    C.ContainedHarness._spawn = tapped
    try:
        a = _contained(so, fresh=3)
    finally:
        C.ContainedHarness._spawn = spawn
    b = _contained(so, fresh=3)
    fa, fb = a["fresh"], b["fresh"]
    assert a["status"] == b["status"] == "VERIFIED"
    assert len(bytes.fromhex(fa["seed"])) == 32 and fa["seed"] != fb["seed"]
    assert fa["seed_source"] == "drawn for this run" and fa["tests_per_group"] == 3
    # No expected answer was ever sent to the worker: not a shared secret,
    # and not the ciphertext an encapsulation question expects back.
    wire = b"".join(sent).lower()
    kg, ed = fresh_kem_sets("ML-KEM-512", bytes.fromhex(fa["seed"]), 3)
    answers = [t["k"] for g in ed["testGroups"] for t in g["tests"] if "k" in t]
    answers += [t["c"] for g in ed["testGroups"] if g["function"] == "encapsulation"
                for t in g["tests"]]
    answers += [t["dk"] for g in kg["testGroups"] for t in g["tests"]]
    assert len(answers) == 12 and all(len(x) >= 64 for x in answers)
    assert not [x for x in answers if x.lower().encode() in wire]
    # ...while every question was (the tap works)
    assert all(t["d"].lower().encode() in wire for g in kg["testGroups"] for t in g["tests"])
    # A replay asks the same questions and says that it is one.
    again = _contained(so, fresh=3, fresh_seed=bytes.fromhex(fa["seed"]))
    assert again["fresh"]["seed"] == fa["seed"]
    assert again["fresh"]["seed_source"] == "supplied by the caller"
    assert any("reproduces an earlier result" in n for n in again["harness_notes"])
    assert not any("reproduces" in n for n in a["harness_notes"])


def test_a_contained_audit_that_asked_no_fresh_question_says_so(tmp_path, monkeypatch):
    """Without kyber-py the fresh questions cannot be built. They were not
    applicable, as they still are: the audit's other checks ran and passed,
    so its verdict stands. But the run printed the seed it had "drawn for
    this run", said "nothing this run needed was missing", and, given a
    seed, that it "reproduces an earlier result". It is degraded now, and
    says which questions were not asked, and why."""
    import json as _json, sys
    from pq_verify import core
    so = _contained_lib(tmp_path)
    for k in ("engines", "deps", "skipped_checks"):
        monkeypatch.setitem(core.DEGRADED, k, [])
    for m in [m for m in sys.modules if m.split(".")[0] == "kyber_py"] + ["kyber_py"]:
        monkeypatch.setitem(sys.modules, m, None)          # as on a base install
    r = _contained(so, fresh=2, fresh_seed=bytes(range(32)))
    assert r["status"] == "VERIFIED" and r["not_applicable"]["fresh"][0] == 10
    assert "fresh" not in r["outcomes"]                    # questions, not a stage
    assert core.DEGRADED["deps"] == ["kyber-py"]
    assert core.DEGRADED["skipped_checks"] == ["ML-KEM-512 fresh questions"]
    assert not any("reproduces" in n for n in r["harness_notes"])
    assert r["fresh"]["asked"] is False and "kyber-py" in r["fresh"]["not_asked"]
    for k in ("deps", "skipped_checks"):
        core.DEGRADED[k].clear()
    rpt = tmp_path / "r.json"
    code, out = _cli("--audit-contained", so, "ML-KEM-512", "--accumulated", "0",
                     "--fresh-count", "2", "--json", str(rpt))
    doc = _json.loads(rpt.read_text())
    assert code == 0 and doc["status"] == "VERIFIED" and doc["fresh"]["asked"] is False
    assert "10 fresh questions not asked: kyber-py" in doc["scope"]["statement"]
    assert "none asked, so no seed was used" in out and "(drawn for this run)" not in out
    assert "DEGRADED RUN" in out and "ML-KEM-512 fresh questions" in out, out[-600:]


def test_contained_audit_catches_wrong_answers(tmp_path):
    pytest.importorskip("kyber_py")
    r = _contained(_contained_lib(tmp_path, defines=("MUT_NO_REJECT",)), fresh=4)
    assert r["status"] == "FINDINGS PRESENT"
    assert _failing(r) == {"decaps", "fresh:decaps"}       # no implicit rejection
    assert r["detail"]["containment"] == (1, 1)
    r = _contained(_contained_lib(tmp_path, defines=("MUT_NO_EK_CHECK",)), fresh=4)
    assert _failing(r) == {"ekCheck", "fresh:ekCheck"}     # FIPS 203 section 7.2
    r = _contained(_contained_lib(tmp_path, defines=("MUT_NO_DK_CHECK",)), fresh=4)
    assert _failing(r) == {"dkCheck", "fresh:dkCheck"}     # section 7.3


def test_published_answers_can_be_looked_up_and_fresh_questions_cannot(tmp_path):
    """The worker can read any file the user can, NIST's published answers
    among them (pq-verify ships them). So a library that cannot compute ML-KEM
    passes every NIST vector by looking the answers up, in a contained audit
    as anywhere. The fresh questions are what it fails."""
    import shutil, struct, subprocess
    pytest.importorskip("kyber_py")
    C = _contained_or_skip()
    from pq_verify.core import _KEM_SIZES
    ps = "ML-KEM-512"
    ek_n, dk_n, ct_n = _KEM_SIZES[ps][:3]
    h = bytes.fromhex
    recs = []
    for g in _acvp_file("ML-KEM-keyGen-FIPS203")["testGroups"]:
        if g["parameterSet"] == ps:
            recs += [(1, h(t["d"]) + h(t["z"]), h(t["ek"]) + h(t["dk"])) for t in g["tests"]]
    for g in _acvp_file("ML-KEM-encapDecap-FIPS203")["testGroups"]:
        if g["parameterSet"] != ps:
            continue
        if g["function"] == "encapsulation":
            recs += [(2, h(t["ek"]) + h(t["m"]), h(t["c"]) + h(t["k"])) for t in g["tests"]]
        elif g["function"] == "decapsulation":
            recs += [(3, h(t["c"]) + h(t["dk"]), h(t["k"])) for t in g["tests"]]
    table = tmp_path / "published-answers.bin"
    table.write_bytes(b"".join(struct.pack("<BII", op, len(i), len(o)) + i + o
                               for op, i, o in recs))
    data = pathlib.Path(__file__).resolve().parent / "data"
    so = tmp_path / "liblookup.so"
    subprocess.run([shutil.which("cc") or "gcc", "-std=gnu11", "-O1", "-fPIC", "-shared",
                    "-DK=2", "-DMUT_COMPRESS", "-DACT_LOOKUP", f'-DACT_PATH="{table}"',
                    "-DINNER=pqvref_mlkem512_", f"-DLOOKUP_EK={ek_n}", f"-DLOOKUP_DK={dk_n}",
                    f"-DLOOKUP_CT={ct_n}", "-o", str(so), str(data / "mlkem_ref.c"),
                    str(data / "contained_acts.c")], check=True, capture_output=True)
    names = dict(keypair="lookup_keypair_derand", encaps="lookup_enc_derand",
                 decaps="lookup_dec")
    published = _contained(str(so), **names)
    assert published["status"] == "VERIFIED" and published["passed"] == 82
    fresh = _contained(str(so), fresh=8, **names)
    assert fresh["status"] == "FINDINGS PRESENT"
    assert _failing(fresh) == {"fresh:encaps", "fresh:decaps"}
    assert fresh["detail"]["fresh:encaps"] == (0, 8)
    assert fresh["detail"]["encaps"] == (25, 25)           # NIST's still pass
    table.unlink()                                         # the control: no file, no passes
    assert _failing(_contained(str(so), **names)) == {"encaps", "decaps"}
    assert C.FRESH_DEFAULT >= 8                            # and the CLI asks them by default


def _acvp_file(suite):
    import os
    from pq_verify.core import _load_vector_json, _pkg_dir
    return _load_vector_json(os.path.join(_pkg_dir(), "vectors", suite,
                                          "internalProjection.json"),
                             f"{suite}/internalProjection.json")


@pytest.mark.parametrize("act", ["OPENDIR", "THREAD", "READ", "PARENT_MEM"])
def test_the_worker_allows_what_a_library_may_do(tmp_path, act):
    """Listing a directory (the open the filter's first mask stopped), starting
    a thread and reading a file are allowed. PARENT_MEM tries pq-verify's own
    memory, environment, memory map and open files through /proc, and aborts
    if one opens: a pass shows none did."""
    path = None
    if act == "READ":
        path = tmp_path / "readable.txt"
        path.write_text("a file the user can read\n")
    r = _contained(_contained_lib(tmp_path, act, path))
    assert r["status"] == "VERIFIED", (r.get("reason"), r["containment"])


def test_a_library_cannot_raise_the_workers_core_limit(tmp_path):
    """The worker sets its core-dump limit to zero, soft and hard, and
    drops every capability before any library is mapped; raising a hard
    limit needs CAP_SYS_RESOURCE. The filter allows setrlimit, and prlimit64
    on the worker itself, and need not refuse them. It could not refuse only
    a raise: it sees the pointer, not the limit. CORE_LIMIT tries each raise
    and aborts if the limit is then not zero. The control: outside the
    worker, wherever the hard limit is not zero, it aborts."""
    import resource, signal, subprocess, sys
    so = _contained_lib(tmp_path, "CORE_LIMIT")
    r = _contained(so)
    assert r["status"] == "VERIFIED", (r.get("reason"), r["containment"])
    # made non-dumpable first (PR_SET_DUMPABLE), so its abort dumps nothing
    control = ("import ctypes, sys; ctypes.CDLL(None).prctl(4, 0, 0, 0, 0); "
               "ctypes.CDLL(sys.argv[1]).pqv_act(bytes(64))")
    ran = subprocess.run([sys.executable, "-I", "-c", control, so], cwd=tmp_path)
    hard = resource.getrlimit(resource.RLIMIT_CORE)[1]
    assert ran.returncode == (-signal.SIGABRT if hard else 0)


def _worker_preload(monkeypatch, shim):
    """Run the contained worker with the library `shim` preloaded."""
    import subprocess
    C = _contained_or_skip()
    exe, _ = C.worker()
    real = subprocess.Popen

    def popen(argv, *a, env=None, **kw):
        if env is not None and argv and argv[0] == exe:
            env = dict(env, LD_PRELOAD=str(shim))
        return real(argv, *a, env=env, **kw)
    monkeypatch.setattr(C.subprocess, "Popen", popen)


def _worker_setrlimit(tmp_path, monkeypatch, body):
    """Run the contained worker with a setrlimit of its own, preloaded: the
    worker calls it once, to set its core-dump limit to zero."""
    import shutil, subprocess
    _contained_or_skip()
    src = tmp_path / "setrlimit.c"
    src.write_text("#include <errno.h>\nstruct rlimit;\n"
                   "int setrlimit(int r, const struct rlimit *l)\n"
                   "{ (void)r; (void)l; " + body + " }\n")
    shim = tmp_path / "libsetrlimit.so"
    subprocess.run([shutil.which("cc") or "gcc", "-shared", "-fPIC", "-o", str(shim),
                    str(src)], check=True, capture_output=True)
    _worker_preload(monkeypatch, shim)


def test_the_worker_stops_if_its_core_limit_cannot_be_set(tmp_path, monkeypatch):
    """Lowering a limit can be refused too: SELinux checks any change to
    a hard limit. The worker ignored the refusal and went on with the hard
    limit it inherited, which a library could then raise its own limit to.
    It now stops before the library is mapped, and the audit cannot verify."""
    so = _contained_lib(tmp_path)
    _worker_setrlimit(tmp_path, monkeypatch, "errno = EPERM; return -1;")
    r = _contained(so)
    assert (r["status"], r["verified"]) == ("CANNOT VERIFY", False), r.get("reason")
    assert r["reason"] == ("the worker stopped: the core-dump limit could not be set "
                           "to zero: Operation not permitted")
    assert r["containment"]["worker_ended"] == "exited with status 3"   # its fatal()
    assert r["loaded_objects"] == [] and r["total"] == 0                # nothing mapped or run


def test_the_core_limit_is_confirmed_before_the_library_is_mapped(tmp_path, monkeypatch):
    """The worker's own comment said pq-verify checked it had no core
    dumps; pq-verify checked the filter, no_new_privs and the capabilities,
    not the limit. A setrlimit that says it worked and did nothing left the
    worker with the limit it inherited, and the audit verified. pq-verify
    now reads the limit in /proc/<pid>/limits, and the library is not
    mapped unless it is zero. Where pq-verify itself runs with a hard limit
    of zero, the worker inherits zero and there is nothing to refuse."""
    import resource
    so = _contained_lib(tmp_path)
    soft, hard = resource.getrlimit(resource.RLIMIT_CORE)
    _worker_setrlimit(tmp_path, monkeypatch, "return 0;")
    r = _contained(so)
    if hard == 0:
        assert r["status"] == "VERIFIED", r.get("reason")
        return
    shown = lambda v: "unlimited" if v == resource.RLIM_INFINITY else str(v)
    assert (r["status"], r["total"], r["loaded_objects"]) == ("CANNOT VERIFY", 0, []), \
        r.get("reason")
    assert r["reason"] == ("containment could not be confirmed: the worker's core-dump limit "
                           f"is not zero (soft {shown(soft)}, hard {shown(hard)})")


@pytest.mark.parametrize("act", ["CREAT", "OPEN_WRITE", "TMPFILE", "FCHMOD"])
def test_the_filter_stops_writes_and_changes_to_files(tmp_path, act):
    import os, stat
    target = tmp_path / "target"
    if act == "FCHMOD":
        target.write_text("secret\n")
        os.chmod(target, 0o600)
    r = _contained(_contained_lib(tmp_path, act, target))
    assert _stopped_by_the_filter(r), (r["status"], r.get("reason"), r["containment"])
    if act == "FCHMOD":
        assert stat.S_IMODE(target.stat().st_mode) == 0o600
    else:
        assert not target.exists()


def test_a_library_that_forks_while_it_loads_is_stopped(tmp_path):
    """The filter is in force before the library is mapped, so its
    constructors run under it."""
    r = _contained(_contained_lib(tmp_path, "FORK_CTOR"))
    assert _stopped_by_the_filter(r), (r["status"], r.get("reason"))
    assert r["containment"]["confirmed_before_load"] is True
    assert "handshake" in r["reason"] and r["containment"]["escapees"] == []


def test_a_signal_to_another_process_is_stopped_and_one_to_itself_is_not(tmp_path):
    assert _stopped_by_the_filter(_contained(_contained_lib(tmp_path, "SIGNAL")))
    r = _contained(_contained_lib(tmp_path, "ABORT"))      # abort() signals the worker itself
    assert r["status"] == "CANNOT VERIFY" and "killed by SIGABRT" in r["reason"]
    assert r["containment"]["worker_ended"] == "killed by SIGABRT"


def test_every_system_call_on_the_list_stops_the_worker(tmp_path):
    """Each one is made, by a planted library, with arguments of zero; the
    kernel must kill the worker every time. The list is the worker's own
    (`pqv_worker --policy`), so a call added to it is tested here."""
    C = _contained_or_skip()
    from pq_verify.core import _KEM_SIZES
    from pq_verify.harness_audit import HarnessDied
    pol = C.policy()
    for name in ("fchmod", "fchown", "fchmodat2", "ftruncate", "fallocate", "mknodat",
                 "utimensat", "setxattr", "lsetxattr", "fsetxattr", "removexattr",
                 "lremovexattr", "fremovexattr", "execve", "socket", "ptrace", "setsid",
                 "unlinkat", "renameat2", "openat2", "io_uring_setup"):
        assert name in pol["denied"], name
    import platform
    if platform.machine() == "x86_64":
        assert {"creat", "mknod", "fork", "vfork", "chmod"} <= set(pol["denied"])
    assert len(pol["denied"]) >= 90 and len(set(pol["denied"].values())) == len(pol["denied"])
    pinned = C.pin(_contained_lib(tmp_path, "SYSCALL"))
    exe, _ = C.worker()
    names = ["pqvref_mlkem512_" + s for s in ("keypair_derand", "enc_derand", "dec")]

    def attempt(nr, a0=0, a1=0, a2=0, itself=0):
        """'stopped' if the kernel killed the worker for it, 'went on' if not.
        `itself` puts the worker's own process id in that many leading
        arguments."""
        h = C.ContainedHarness(pinned, exe, names, _KEM_SIZES["ML-KEM-512"][:3], timeout=20)
        if itself:
            a0 = h.proc.pid
            a1 = h.proc.pid if itself == 2 else a1
        coins = nr.to_bytes(2, "little") + b"".join(
            (x & 0xFFFFFFFF).to_bytes(4, "little") for x in (a0, a1, a2))
        try:
            h.call("ML_KEM_KeyGen", {"randomness": coins.ljust(64, b"\0")}, {"param_set": 512})
            return "went on"
        except HarnessDied:
            return "stopped" if h.violated() else f"died otherwise ({h.ended()})"
        finally:
            h.close()

    try:
        with C._RUN_LOCK, C._Hardened():
            assert attempt(0xFFF) == "went on"             # no such call: the control
            got = {name: attempt(nr) for name, nr in pol["denied"].items()}
            assert {n: g for n, g in got.items() if g != "stopped"} == {}
            cond = pol["conditional"]
            # the rules that read an argument, on each side of the line
            assert attempt(cond["clone"]) == "stopped"                   # no CLONE_THREAD
            assert attempt(cond["clone3"]) == "went on"                  # answered ENOSYS
            assert attempt(cond["openat"], -100, 0, 0) == "went on"      # O_RDONLY
            for flags in (0o1, 0o2, 0o100, 0o1000, 0o2000, 0o20000000):  # WRONLY .. TMPFILE
                assert attempt(cond["openat"], -100, 0, flags) == "stopped", oct(flags)
            assert attempt(cond["openat"], -100, 0, 0o200000) == "went on"   # O_DIRECTORY
            if "open" in cond:
                assert attempt(cond["open"], 0, 0o1) == "stopped"
                assert attempt(cond["open"], 0, 0) == "went on"
            for name in ("kill", "tgkill", "tkill", "rt_sigqueueinfo", "rt_tgsigqueueinfo"):
                assert attempt(cond[name], 1) == "stopped", name         # process 1
                # signal 0, or an invalid request, to the worker itself
                assert attempt(cond[name], itself=2 if "tg" in name else 1) == "went on", name
            assert attempt(cond["prlimit64"], 1) == "stopped"
            assert attempt(cond["prlimit64"], 0) == "went on"            # itself
            for request in (0x5412, 0x541C, 0x40086602, 0x401c5820):     # TIOCSTI ..
                assert attempt(cond["ioctl"], 0, request) == "stopped", hex(request)
            assert attempt(cond["ioctl"], 0, 0x5401) == "went on"        # TCGETS
    finally:
        pinned.close()


def test_a_process_left_behind_is_found_stopped_and_reported(tmp_path):
    """With the filter on, a library cannot start a process. The sweep is
    what stands behind the filter, so it is tested with the filter off: a
    daemon (double fork, setsid) is found, killed and reported, and a run
    without the filter is never VERIFIED."""
    import os
    r = _contained(_contained_lib(tmp_path, "DAEMON"), use_filter=False)
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"containment"}
    assert r["failures"][0]["case"] == "ISO-ESCAPEE"
    left = r["containment"]["escapees"]
    assert left and not [e for e in left if os.path.exists(f"/proc/{e['pid']}")]
    clean = _contained(_contained_lib(tmp_path), use_filter=False)
    assert clean["status"] == "CANNOT VERIFY" and "without its filter" in clean["reason"]
    assert clean["passed"] == clean["total"] > 0 and clean["verified"] is False
    assert clean["containment"]["confirmed_before_load"] is False
    assert "containment" not in clean["detail"] and clean["outcomes"]["containment"] == "not_run"


def test_a_process_orphaned_by_the_workers_death_is_found_stopped_and_reported(tmp_path):
    """The worker dies first (abort) and its child, which still holds the
    worker's pipes, becomes pq-verify's own child. It used to be listed and
    left running."""
    import os, time
    t0 = time.monotonic()
    r = _contained(_contained_lib(tmp_path, "ORPHAN"), use_filter=False)
    assert time.monotonic() - t0 < 10          # the death is seen, not waited out
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"containment"}
    assert r["failures"][0]["case"] == "ISO-ESCAPEE"
    assert r["containment"]["worker_ended"] == "killed by SIGABRT"
    left = r["containment"]["escapees"]
    assert len(left) == 1 and not os.path.exists(f"/proc/{left[0]['pid']}")


def test_the_sealed_copy_is_what_runs_whatever_happens_to_the_file(tmp_path, monkeypatch):
    """The file is replaced on disk, by a library that fails, the moment it
    has been copied. What runs, and what the result is bound to, is the copy."""
    import hashlib, os, shutil
    C = _contained_or_skip()
    good = _contained_lib(tmp_path)
    bad = _contained_lib(tmp_path, defines=("MUT_NO_REJECT",))
    target = str(tmp_path / "target.so")
    shutil.copyfile(good, target)
    pin = C.pin

    def pin_then_swap(path):
        pinned = pin(path)
        shutil.copyfile(bad, target + ".new")
        os.replace(target + ".new", target)
        return pinned

    monkeypatch.setattr(C, "pin", pin_then_swap)
    r = _contained(target)
    assert r["status"] == "VERIFIED", r.get("reason") or r["failures"][:2]
    assert r["artifact"]["sha256"] == hashlib.sha256(open(good, "rb").read()).hexdigest()
    assert r["containment"]["file_on_disk_changed_during_audit"] is True
    assert any("the sealed copy" in n for n in r["harness_notes"])
    monkeypatch.undo()
    assert _contained(target)["status"] == "FINDINGS PRESENT"      # what is on disk now
    pinned = C.pin(good)                                           # and the seal holds
    try:
        for change in (lambda: os.write(pinned.fd, b"x"), lambda: os.ftruncate(pinned.fd, 0)):
            with pytest.raises(OSError):
                change()
        assert pinned.sealed() and pinned.rehash() == pinned.sha256
    finally:
        pinned.close()
    # A Python without os.memfd_create (one built against an old C library)
    # gets its memory file from the kernel directly.
    monkeypatch.delattr(os, "memfd_create", raising=False)
    pinned = C.pin(good)
    try:
        assert pinned.sealed() and pinned.rehash() == pinned.sha256
        with pytest.raises(OSError):
            os.write(pinned.fd, b"x")
    finally:
        pinned.close()
    assert _contained(good)["status"] == "VERIFIED"


def test_a_crash_or_a_hang_in_a_contained_library_cannot_verify(tmp_path):
    r = _contained(_contained_lib(tmp_path, "CRASH"))
    assert r["status"] == "CANNOT VERIFY" and r["total"] == 0
    assert "killed by SIG" in r["reason"] and "ML_KEM_KeyGen" in r["reason"]
    r = _contained(_contained_lib(tmp_path, "HANG"), timeout=2)
    assert r["status"] == "CANNOT VERIFY" and "within 2 s" in r["reason"]
    assert r["containment"]["worker_ended"] == "stopped by pq-verify when the audit ended"


def test_a_write_outside_a_buffer_in_the_worker_is_a_finding(tmp_path):
    r = _contained(_contained_lib(tmp_path, defines=("MUT_OVERRUN",)))
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"bounds"}
    assert list(r["detail"])[-2:] == ["containment", "bounds"]      # whichever of them fails
    assert "the K buffer, after the end" in r["failures"][0]["case"]
    assert r["detail"]["encaps"] == (25, 25)       # the answers themselves were right


def test_a_write_past_an_input_buffer_in_the_worker_is_a_finding(tmp_path):
    """The worker put the inputs it handed the library between guard bytes
    but checked only the outputs' guards, so a decaps that wrote past the
    ciphertext it was given passed --audit-contained. The in-process audit,
    which checks every buffer it hands over, failed it; now both do."""
    from pq_verify.core import pqverify_audit_kem
    so = _contained_lib(tmp_path, defines=("MUT_OVERRUN_INPUT",))
    r = _contained(so)
    assert r["status"] == "FINDINGS PRESENT" and _failing(r) == {"bounds"}, r["failures"]
    assert "dec: the c buffer, after the end" in r["failures"][0]["case"]
    assert r["detail"]["decaps"] == (10, 10)       # the answers themselves were right
    with contextlib.redirect_stdout(io.StringIO()):
        inproc = pqverify_audit_kem(so, "ML-KEM-512", edge=False, accumulated=0)
    assert inproc["detail"]["bounds"] == (0, 1)
    first = inproc["bounds"]["outside"][0]
    assert (first["function"], first["argument"], first["where"]) == ("decaps", 2, "after the end")


def test_containment_that_cannot_be_confirmed_cannot_verify(tmp_path, monkeypatch):
    """pq-verify reads the worker's state from /proc before it lets the
    library be mapped. If the kernel does not say the filter is in force, the
    library is never loaded."""
    C = _contained_or_skip()
    so = _contained_lib(tmp_path)
    status = C._status
    monkeypatch.setattr(C, "_status", lambda pid: dict(status(pid), Seccomp="0"))
    r = _contained(so)
    assert r["status"] == "CANNOT VERIFY" and r["total"] == 0
    assert "no seccomp filter is in force" in r["reason"]
    assert r["loaded_objects"] == []               # nothing of the library's was mapped
    monkeypatch.setattr(C, "_status", lambda pid: dict(status(pid), CapEff="0000000000000001"))
    assert "still holds capabilities" in _contained(so)["reason"]
    monkeypatch.setattr(C, "_status", status)
    monkeypatch.setattr(C, "_core_limit", lambda pid: None)        # a limits file without it
    assert _contained(so)["reason"] == ("containment could not be confirmed: the worker's "
                                        "core-dump limit is not zero (not shown)")


def test_contained_audit_reads_the_symbol_table_itself(tmp_path, monkeypatch):
    """The other audits ask nm for a library's exports. Here no program is
    run on the file outside the worker, and the names are the same."""
    import os, shutil
    from pq_verify import symbols as S
    C = _contained_or_skip()
    so = _contained_lib(tmp_path)
    fd = os.open(so, os.O_RDONLY)
    try:
        mine = C.exported_functions(fd)
    finally:
        os.close(fd)
    assert sorted(mine) == ["pqvref_mlkem512_" + s for s in ("dec", "enc_derand",
                                                              "keypair_derand")]
    if shutil.which("nm"):
        assert sorted(mine) == sorted(S.exported_functions(so))

    def no_nm(args):
        raise AssertionError("nm was run on the library")

    monkeypatch.setattr(S, "_nm", no_nm)
    r = _contained(so)
    assert r["status"] == "VERIFIED" and r["symbols"]["decaps"] == "pqvref_mlkem512_dec"
    # not an ELF, a truncated one, a header that points nowhere: no names, no crash
    blob = open(so, "rb").read()
    for bad in (b"", b"\x7fELF", b"MZ" + bytes(200), blob[:200],
                blob[:0x28] + b"\xff" * 8 + blob[0x30:]):
        p = tmp_path / "bad.so"
        p.write_bytes(bad)
        fd = os.open(p, os.O_RDONLY)
        try:
            assert C.exported_functions(fd) == []
        finally:
            os.close(fd)


def test_the_symbol_reader_reads_nothing_past_the_end_of_the_file(tmp_path, monkeypatch):
    """A section header can claim any offset and size. The reader asked
    the OS for each in full, and found the file short only after: a 20 kB
    library claiming a 256 MiB string table had 256 MiB allocated, and under
    a memory limit the MemoryError escaped the audit. Each read is now
    checked against the file's size first."""
    import os, struct
    C = _contained_or_skip()
    blob = bytes(open(_contained_lib(tmp_path), "rb").read())
    shoff, = struct.unpack_from("<Q", blob, 0x28)
    shnum, = struct.unpack_from("<H", blob, 0x3C)

    def field(i, at):
        return shoff + 64 * i + at

    dynsym = next(i for i in range(shnum) if struct.unpack_from("<I", blob, field(i, 4))[0] == 11)
    dynstr, = struct.unpack_from("<I", blob, field(dynsym, 40))
    asked, real = [], os.pread

    def pread(fd, n, offset):
        asked.append(n)
        return real(fd, n, offset)
    monkeypatch.setattr(C.os, "pread", pread)
    for where, fmt, value in ((field(dynstr, 32), "<Q", 1 << 28),    # .dynstr's size
                              (field(dynsym, 32), "<Q", 1 << 28),    # .dynsym's size
                              (field(dynstr, 24), "<Q", 2**62),      # .dynstr's offset
                              (0x3C, "<H", 0xFFFF)):                 # e_shnum
        bad = bytearray(blob)
        struct.pack_into(fmt, bad, where, value)
        p = tmp_path / "claims.so"
        p.write_bytes(bad)
        fd = os.open(p, os.O_RDONLY)
        try:
            asked.clear()
            assert C.exported_functions(fd) == [], (where, value)
            assert max(asked) <= len(blob), (where, value, max(asked))
        finally:
            os.close(fd)


def test_contained_audit_says_why_it_cannot_bind_a_file(tmp_path):
    _contained_or_skip()
    text = tmp_path / "not-a-library.so"
    text.write_text("this is not a shared object\n")
    r = _contained(str(text))
    assert r["status"] == "CANNOT VERIFY" and "no derandomised entry point" in r["reason"]
    r = _contained(str(text), keypair="a", encaps="b", decaps="c")
    assert r["status"] == "CANNOT VERIFY" and "could not load the library" in r["reason"]
    r = _contained(_contained_lib(tmp_path), keypair="no_such_symbol")
    assert r["status"] == "CANNOT VERIFY" and "no symbol: no_such_symbol" in r["reason"]
    with pytest.raises(ValueError):
        _contained(_contained_lib(tmp_path), "ML-DSA-44")


def test_contained_audit_cli_gate_report_and_sarif(tmp_path):
    import hashlib, json as _json
    pytest.importorskip("kyber_py")
    _contained_or_skip()
    so = _contained_lib(tmp_path)
    rpt, sarif = tmp_path / "r.json", tmp_path / "r.sarif"
    code, out = _cli("--audit-contained", so, "ML-KEM-512", "--accumulated", "0",
                     "--fresh-count", "2", "--json", str(rpt), "--sarif", str(sarif))
    assert code == 0, out[-600:]
    assert "CONTAINED AUDIT" in out and "confirmed before the library was mapped" in out
    doc = _json.loads(rpt.read_text())
    digest = hashlib.sha256(open(so, "rb").read()).hexdigest()
    assert doc["schema"] == "pq-verify/contained-audit-result" and doc["verified"] is True
    assert doc["artifact"]["sha256"] == digest and doc["artifact"]["isolation"] == "contained worker"
    assert doc["artifact"]["loaded_objects"][0]["sha256"] == digest
    assert doc["containment"]["seccomp"] == "filter" and doc["fresh"]["tests_per_group"] == 2
    assert doc["stages"]["fresh:decaps"] == {"passed": 2, "total": 2}
    assert list(doc["stages"])[-2:] == ["containment", "bounds"]
    # the seed is printed, after the worker is gone, and matches the report
    assert f"seed {doc['fresh']['seed']} (drawn for this run)" in out
    run = _json.loads(sarif.read_text())["runs"][0]
    assert run["artifacts"][0]["hashes"]["sha-256"] == digest and run["results"] == []
    # a library the filter stops fails the gate, under a rule of its own
    bad = _contained_lib(tmp_path, "OPEN_WRITE", tmp_path / "never-written")
    code, out = _cli("--audit-contained", bad, "ML-KEM-512", "--accumulated", "0",
                     "--json", str(rpt), "--sarif", str(sarif))
    assert code == 1 and "FAILING: contained audit FINDINGS PRESENT" in out
    doc = _json.loads(rpt.read_text())
    assert doc["status"] == "FINDINGS PRESENT" and "ISO-SECCOMP-VIOLATION" in doc["findings"][0]
    hit = _json.loads(sarif.read_text())["runs"][0]["results"][0]
    assert hit["ruleId"] == "PQV011"
    assert not (tmp_path / "never-written").exists()
    # replaying a seed
    seed = "ab" * 32
    code, out = _cli("--audit-contained", so, "ML-KEM-512", "--accumulated", "0",
                     "--fresh-count", "1", "--fresh-seed", seed, "--json", str(rpt))
    doc = _json.loads(rpt.read_text())
    assert code == 0 and doc["fresh"]["seed"] == seed
    assert doc["fresh"]["seed_source"] == "supplied by the caller"
    # input errors are exit 2, never a finding
    for argv in (["--audit-contained", so, "ML-KEM-999"],
                 ["--audit-contained", so, "ML-DSA-44"],
                 ["--audit-contained", str(tmp_path / "absent.so"), "ML-KEM-512"],
                 ["--audit-contained", so, "ML-KEM-512", "--fresh-seed", "abcd"],
                 ["--audit-contained", so, "ML-KEM-512", "--fresh-count", "0"],
                 ["--fresh-seed", seed]):
        code, out = _cli(*argv)
        assert code == 2, (argv, out[-200:])


def test_what_cannot_run_a_contained_audit_says_so(monkeypatch, tmp_path):
    """Not Linux, no compiler: CANNOT VERIFY with the reason, never a pass."""
    from pq_verify import contained as C
    monkeypatch.setattr(C, "available", lambda: "the contained worker needs Linux")
    so = tmp_path / "x.so"
    so.write_bytes(b"\x7fELF")
    r = C.pqverify_audit_contained(str(so), "ML-KEM-768", verbose=False)
    assert r["status"] == "CANNOT VERIFY" and r["verified"] is False
    assert r["reason"] == "the contained worker needs Linux"
    from pq_verify.report import to_json_contained_audit
    doc = to_json_contained_audit(r)
    assert doc["findings"] == ["cannot verify: the contained worker needs Linux"]
    assert doc["artifact"]["bound"] is False and doc["verified"] is False


# ----------------------------------------------------------------------
# pq_verify.verdict: the verdict from each stage's outcome. The rule is
# validated on every combination of outcomes it models; the reports that go
# through it are listed, and so are those not migrated yet.
# ----------------------------------------------------------------------

_RANK = {"pass": 3, "not_applicable": 2, "cannot_check": 1, "not_run": 1, "fail": 0}
_VERDICT_RANK = {"VERIFIED": 2, "CANNOT VERIFY": 1, "FINDINGS PRESENT": 0}


def test_the_verdict_rule_holds_on_every_combination_of_outcomes():
    """Every assignment of the five outcomes to up to five stages, with and
    without a finding outside the stages (7,812 cases), against the
    invariants a verdict must keep. Exhaustive validation of the rule on its
    modelled domain, not a proof of the audits that report the outcomes."""
    import itertools
    from pq_verify import verdict as V
    seen = 0
    for k in range(6):
        for combo in itertools.product(V.OUTCOMES, repeat=k):
            outcomes = {f"s{i}": o for i, o in enumerate(combo)}
            for findings in (False, True):
                seen += 1
                status, verified = V.verdict(outcomes, findings)
                assert verified == (status == "VERIFIED")
                if verified:                       # no vacuous pass, no pass with a gap
                    assert "pass" in combo and not findings
                    assert not set(combo) & {"fail", "cannot_check", "not_run"}
                # a failure or a finding, and only they, make FINDINGS PRESENT
                assert (status == "FINDINGS PRESENT") == (findings or "fail" in combo)
                if (not findings and "pass" in combo
                        and set(combo) <= {"pass", "not_applicable"}):
                    assert verified                # nothing is held back from a pass
                canonical = dict(zip(outcomes, sorted(combo)))
                assert V.verdict(canonical, findings) == (status, verified)   # order
                for i, o in enumerate(combo):      # a worse outcome never helps
                    for worse in V.OUTCOMES:
                        if _RANK[worse] < _RANK[o]:
                            w = V.verdict(dict(outcomes, **{f"s{i}": worse}), findings)
                            assert _VERDICT_RANK[w[0]] <= _VERDICT_RANK[status], (combo, i, worse)
                assert _VERDICT_RANK[V.verdict(outcomes, True)[0]] <= _VERDICT_RANK[status]
    assert seen == 2 * sum(5 ** k for k in range(6)) == 7812


def test_stage_outcomes_follow_each_audit_s_policy():
    """What an audit says about a stage, as an outcome: its counts, the
    stages it requires, those that could not be checked and those that do
    not apply. Counts that are not counts are refused, never read as a
    pass."""
    from pq_verify import verdict as V
    got = V.stage_outcomes(
        {"a": (3, 3), "b": (2, 3), "ct:unavailable": (0, 1), "not_run:c": (0, 1),
         "d": (0, 0), "e": (1, 1)},
        required=["a", "f"], cannot={"ct:unavailable", "e"},
        not_applicable={"g": (1, "no such case"), "a": (1, "one case of a")})
    assert got == {"a": "pass", "b": "fail", "ct:unavailable": "cannot_check",
                   "not_run:c": "not_run", "d": "not_run", "e": "pass",
                   "g": "not_applicable", "f": "not_run"}
    for bad in [(2, 1), (True, 1), (1,), "11", (1.0, 1), (-1, 1), None]:
        with pytest.raises(ValueError):
            V.stage_outcomes({"a": bad})
    with pytest.raises(ValueError):
        V.verdict({"a": "passed"})
    assert V.verdict({}) == ("CANNOT VERIFY", False)
    assert V.verdict({"a": "not_applicable"}) == ("CANNOT VERIFY", False)


def test_finalize_refuses_a_report_that_disagrees_with_its_outcomes():
    """A report whose own fields disagree with its outcomes is a pq-verify
    defect: CANNOT VERIFY, with a finding that names the disagreement."""
    from pq_verify import verdict as V

    def report(stages, findings=(), summary=None):
        p = sum(c[0] for c in stages.values())
        t = sum(c[1] for c in stages.values())
        return {"stages": {s: {"passed": c[0], "total": c[1]} for s, c in stages.items()},
                "findings": list(findings),
                "summary": summary or {"checks_passed": p, "checks_total": t,
                                       "findings": len(findings)}}
    ok = V.finalize(report({"a": (2, 2)}), {"a": "pass"})
    assert (ok["status"], ok["verified"], ok["findings"]) == ("VERIFIED", True, [])
    for doc, outcomes, why in [
            (report({"a": (1, 2)}), {"a": "pass"}, "stage a is a pass at 1/2"),
            (report({"a": (2, 2)}), {"a": "fail"}, "stage a is fail at 2/2"),
            (report({"a": (2, 2)}), {}, "stage a has no outcome"),
            (report({"a": (2, 2)}, summary={"checks_passed": 3, "checks_total": 3,
                                            "findings": 0}),
             {"a": "pass"}, "the summary counts 3/3, the stages 2/2"),
            (report({"a": (2, 2)}, findings=["x"]), {"a": "pass"},
             "verified with 1 finding(s) listed"),
            (report({"a": (1, 2)}), {"a": "fail"},
             "FINDINGS PRESENT with no finding listed to say why"),
            (report({"a": (2, 2)}), {"a": "pass", "b": "fail"},
             "stage b is fail and not among the stages reported")]:
        out = V.finalize(doc, outcomes)
        assert (out["status"], out["verified"]) == ("CANNOT VERIFY", False), why
        assert why in out["findings"][-1], (why, out["findings"])
        assert out["findings"][-1].startswith("cannot verify: ")       # PQV000
        assert out["summary"]["findings"] == len(out["findings"])


# Report builders whose verdict goes through pq_verify.verdict.finalize, each
# with the tests that inject faults into its route (here, or in
# tests/test_verdict_routes.py); and those not migrated yet. Every to_json*
# builder in report.py is in exactly one of the two, so a new builder cannot
# bypass both.
_ROUTE_TESTS = (
    "test_an_audit_that_verifies_reports_the_outcome_of_every_stage",
    "test_a_required_stage_that_never_ran_is_not_verified",
    "test_a_report_that_disagrees_with_its_audit_cannot_verify")
# a check beside the others that the route may be unable to make
_COULD_NOT_TESTS = (
    "test_a_check_that_could_not_run_cannot_verify",
    "test_a_finding_stands_beside_a_check_that_could_not_run")
_STOPPED = ("test_an_audit_that_stopped_cannot_verify",)    # in its child process
_FINALIZED = {
    "to_json_kem": _ROUTE_TESTS + _COULD_NOT_TESTS + _STOPPED,
    "to_json_dsa": _ROUTE_TESTS + _COULD_NOT_TESTS + _STOPPED + (
        "test_an_ml_dsa_randomness_finding_is_a_finding_whatever_the_stages_say",),
    "to_json_slhdsa_audit": _ROUTE_TESTS + _COULD_NOT_TESTS + _STOPPED,
    "to_json_fndsa_audit": _ROUTE_TESTS + _COULD_NOT_TESTS + _STOPPED + (
        "test_cases_that_do_not_apply_do_not_hide_a_stage_that_never_ran",),
    "to_json_hqc_audit": _ROUTE_TESTS + _STOPPED,
    "to_json_hbs_audit": _ROUTE_TESTS + _STOPPED + (
        "test_cases_that_do_not_apply_do_not_hide_a_stage_that_never_ran",),
    "to_json_harness_audit": _ROUTE_TESTS + _COULD_NOT_TESTS + (
        "test_a_harness_that_stopped_cannot_verify",),
    "to_json_contained_audit": _ROUTE_TESTS + _COULD_NOT_TESTS + (
        "test_a_contained_worker_that_stopped_is_not_verified",),
    "to_json_mceliece_audit": (
        "test_mceliece_audit_that_could_not_check_constant_time_cannot_verify",
        "test_mceliece_audit_with_a_required_stage_that_never_ran_is_not_verified",
        "test_mceliece_cases_that_do_not_apply_do_not_hide_a_stage_that_never_ran",
        "test_mceliece_audit_keeps_a_finding_beside_a_check_it_could_not_make",
        "test_mceliece_audit_that_stopped_cannot_verify",
        "test_a_mceliece_report_that_disagrees_with_its_checks_cannot_verify"),
}
_NOT_YET_FINALIZED = {
    "to_json", "to_json_response", "to_json_hbs", "to_json_fndsa", "to_json_mceliece",
    "to_json_hqc", "to_json_source_audit", "to_json_acvp", "to_json_hybrid"}


def test_every_report_builder_is_finalized_or_listed_as_not_yet():
    """Generated from report.py's source, not kept by hand: each builder
    either returns, on every path, the report as finalize() left it, and has
    route tests; or is listed as not yet migrated. Migrating one moves it
    between the lists. A builder that finalized one path and returned another
    as it was would be neither."""
    import ast
    from tests import test_verdict_routes
    src = (pathlib.Path(__file__).resolve().parent.parent / "pq_verify"
           / "report.py").read_text()

    def finalizes(node, by=("finalize", "_finalize_audit")):
        return isinstance(node, ast.Call) and getattr(node.func, "id", None) in by

    def returns(fn):
        return [n.value for n in ast.walk(fn) if isinstance(n, ast.Return)]
    functions = {fn.name: fn for fn in ast.parse(src).body if isinstance(fn, ast.FunctionDef)}
    builders = {n for n in functions if n.startswith("to_json")}
    finalized = {n for n in builders if any(map(finalizes, ast.walk(functions[n])))}
    assert finalized == set(_FINALIZED), finalized ^ set(_FINALIZED)
    assert builders - finalized == _NOT_YET_FINALIZED, (builders - finalized) ^ _NOT_YET_FINALIZED
    for name in finalized:
        assert all(map(finalizes, returns(functions[name]))), name
    ends = returns(functions["_finalize_audit"])
    assert ends and all(finalizes(r, by=("finalize",)) for r in ends)
    for name, tests in _FINALIZED.items():
        missing = [t for t in tests if not callable(
            globals().get(t) or getattr(test_verdict_routes, t, None))]
        assert not missing, (name, missing)


# ----------------------------------------------------------------------
# Coverage: a verdict covers only what ran.
#
# A stage no vector reached was not checked. The ML-KEM audit has failed such
# a stage since #117 (keyGen, encaps and decaps); every route that reads
# NIST's vectors from a source the run chooses (--vector-dir, --live) is held
# to the same rule here, with the pinned bundle as the measure of what NIST
# publishes for a parameter set. Each directory below is the pinned bundle's
# own files with some test groups left out of the questions.
# ----------------------------------------------------------------------

_KEM_AUDIT_FILES = {"ML-KEM-keyGen-FIPS203": ("internalProjection.json",),
                    "ML-KEM-encapDecap-FIPS203": ("internalProjection.json",)}
_KEM_SUITE_FILES = {"ML-KEM-keyGen-FIPS203": ("prompt.json", "expectedResults.json"),
                    "ML-KEM-encapDecap-FIPS203": ("internalProjection.json",)}
_DSA_FILES = {f"ML-DSA-{m}-FIPS204": ("prompt.json", "expectedResults.json")
              for m in ("keyGen", "sigGen", "sigVer")}
_SLHDSA_FILES = {f"SLH-DSA-{m}-FIPS205": ("prompt.json", "expectedResults.json")
                 for m in ("keyGen", "sigGen", "sigVer")}
_LMS_FILES = {d: ("prompt.json", "expectedResults.json")
              for d in ("LMS-keyGen-1.0", "LMS-sigGen-1.0", "LMS-sigGen-SP800-208",
                        "LMS-sigVer-1.0", "LMS-sigVer-SP800-208")}


def _vector_dir(tmp_path, files, drop=None, name="vectors"):
    """A --vector-dir holding the pinned bundle's `files` ({suite: names}),
    with every test group for which drop(suite, group) is true left out of
    the files that pose the questions; expectedResults.json keeps every
    answer, so only the questions are missing."""
    import copy, json, os
    from pq_verify.core import _load_vector_json, _pkg_dir
    root = tmp_path / name
    for suite, names in files.items():
        (root / suite).mkdir(parents=True, exist_ok=True)
        for f in names:
            doc = copy.deepcopy(_load_vector_json(
                os.path.join(_pkg_dir(), "vectors", suite, f), f"{suite}/{f}"))
            if drop and f != "expectedResults.json":
                doc["testGroups"] = [g for g in doc["testGroups"] if not drop(suite, g)]
            (root / suite / f).write_text(json.dumps(doc))
    return str(root)


def _not_run(detail):
    return {k[len("not_run:"):] for k in detail if k.startswith("not_run:")}


def _kem_768_key_checks(suite, g):
    return (g.get("parameterSet") == "ML-KEM-768"
            and g.get("function", "").endswith("KeyCheck"))


def test_kem_audit_fails_a_key_check_no_vector_reached(tmp_path):
    """#117 failed a keyGen, encaps or decaps stage that no vector reached,
    and left out the key checks: vectors without them verified a library
    that was never asked to refuse an invalid key."""
    from pq_verify.core import pqverify_audit_kem
    from pq_verify.report import to_json_kem
    so = _mlkem_ref_so(tmp_path)
    vd = _vector_dir(tmp_path, _KEM_AUDIT_FILES, drop=_kem_768_key_checks)
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_audit_kem(so, "ML-KEM-768", vector_dir=vd, edge=False, accumulated=0)
    assert _not_run(r["detail"]) == {"ekCheck", "dkCheck"}
    assert r["verified"] is False and r["status"] == "CANNOT VERIFY"
    doc = to_json_kem(r, param_set="ML-KEM-768")
    assert doc["status"] == "CANNOT VERIFY" and doc["verified"] is False
    gone = [f for f in doc["findings"] if "no NIST vector ran" in f]
    assert gone == ["stage dkCheck: no NIST vector ran, so it was not checked",
                    "stage ekCheck: no NIST vector ran, so it was not checked"]
    assert {doc["finding_rules"][doc["findings"].index(f)] for f in gone} == {"PQV000"}
    with contextlib.redirect_stdout(io.StringIO()):          # the control
        full = pqverify_audit_kem(so, "ML-KEM-768", edge=False, accumulated=0,
                                  vector_dir=_vector_dir(tmp_path, _KEM_AUDIT_FILES, name="all"))
    assert full["verified"] is True and not _not_run(full["detail"])


def test_dsa_audit_fails_a_stage_no_vector_reached(tmp_path):
    """Vectors without ML-DSA-65's sigVer groups: every sigVer stage vanished
    and the audit said VERIFIED (PQClean's ML-DSA-65 was 347/347 that way)."""
    from pq_verify.report import to_json_dsa
    path, keep = _dsa_shim(tmp_path)
    vd = _vector_dir(tmp_path, _DSA_FILES,
                     drop=lambda s, g: "sigVer" in s and g.get("parameterSet") == "ML-DSA-65")
    r = _audit_shim(path, edge=False, vector_dir=vd)
    assert _not_run(r["detail"]) == {"sigVerInternal", "sigVerPure", "sigVerPreHash"}
    assert r["verified"] is False and r["status"] == "CANNOT VERIFY"
    doc = to_json_dsa(r, param_set="ML-DSA-65")
    assert doc["status"] == "CANNOT VERIFY"
    want = "ML-DSA: stage sigVerPure: no NIST vector ran, so it was not checked"
    assert want in doc["findings"] and doc["finding_rules"][doc["findings"].index(want)] == "PQV000"
    assert doc["scope"]["complete"] is False
    full = _audit_shim(path, edge=False,                     # the control
                       vector_dir=_vector_dir(tmp_path, _DSA_FILES, name="all"))
    assert full["verified"] is True and not _not_run(full["detail"])


def test_slhdsa_audit_fails_a_stage_no_vector_reached(tmp_path):
    """slhdsa-c's SLH-DSA-SHA2-128f without its sigVer groups was 103/103
    VERIFIED with "SCOPE: full: every case pq-verify has for this target ran"."""
    from pq_verify.report import to_json_slhdsa_audit
    so = _slhdsa_oracle(tmp_path)
    vd = _vector_dir(tmp_path, _SLHDSA_FILES,
                     drop=lambda s, g: "sigVer" in s
                     and g.get("parameterSet") == "SLH-DSA-SHA2-128f")
    r = _slhdsa_audit(so, vector_dir=vd)
    assert _not_run(r["detail"]) == {"sigVerInternal", "sigVerPure", "sigVerPreHash"}
    assert r["verified"] is False and r["status"] == "CANNOT VERIFY"
    doc = to_json_slhdsa_audit(r, param_set="SLH-DSA-SHA2-128f")
    assert doc["status"] == "CANNOT VERIFY"
    assert not doc["scope"]["complete"] and "not run" in doc["scope"]["statement"]
    want = "SLH-DSA: stage sigVerPure: no NIST vector ran, so it was not checked"
    assert want in doc["findings"] and doc["finding_rules"][doc["findings"].index(want)] == "PQV000"
    full = _slhdsa_audit(so, vector_dir=_vector_dir(tmp_path, _SLHDSA_FILES, name="all"))
    assert full["verified"] is True and not _not_run(full["detail"])


def test_a_stage_the_library_cannot_be_asked_needs_no_vectors(tmp_path):
    """The rule holds a stage to vectors only where the library has the
    entry point for it: a build without pre-hash entry points, given vectors
    without pre-hash groups, has nothing missing."""
    so = _slhdsa_oracle(tmp_path, flags=("-DPQVTEST_NO_PREHASH",))
    vd = _vector_dir(tmp_path, _SLHDSA_FILES, drop=lambda s, g: g.get("preHash") == "preHash")
    r = _slhdsa_audit(so, vector_dir=vd)
    assert not _not_run(r["detail"]), r["detail"]
    full = _slhdsa_oracle(tmp_path)                           # it has them: required
    assert _not_run(_slhdsa_audit(full, vector_dir=vd)["detail"]) == {
        "sigGenPreHash", "sigVerPreHash"}


def test_a_run_whose_only_failures_could_not_be_checked_is_cannot_verify(tmp_path,
                                                                        monkeypatch):
    """Constant time asked for and unavailable, every other stage passing:
    the run said FINDINGS PRESENT, though nothing had been found. A finding
    on evidence still says FINDINGS PRESENT."""
    from pq_verify import ct_audit
    from pq_verify.core import pqverify_audit_kem
    from pq_verify.report import to_json_kem

    def unavailable(*a, **k):
        raise ct_audit.Unavailable("valgrind is not installed")
    monkeypatch.setattr(ct_audit, "run_kem", unavailable)
    with contextlib.redirect_stdout(io.StringIO()):
        good = pqverify_audit_kem(_mlkem_ref_so(tmp_path), "ML-KEM-768", edge=False,
                                  accumulated=0, constant_time=True)
        bad = pqverify_audit_kem(_mlkem_ref_so(tmp_path, defines=("MUT_COMPRESS",)),
                                 "ML-KEM-768", edge=False, accumulated=0,
                                 constant_time=True)
    assert good["detail"]["ct:unavailable"] == (0, 1)
    assert good["status"] == "CANNOT VERIFY" and good["verified"] is False
    assert to_json_kem(good, param_set="ML-KEM-768")["status"] == "CANNOT VERIFY"
    assert bad["status"] == "FINDINGS PRESENT"
    assert to_json_kem(bad, param_set="ML-KEM-768")["status"] == "FINDINGS PRESENT"


def test_an_ml_dsa_run_whose_constant_time_could_not_run_is_cannot_verify(tmp_path,
                                                                         monkeypatch):
    """ML-DSA treated an unhooked build (ct:cannot-verify) this way and not a
    constant-time run that could not start (ct:unavailable)."""
    from pq_verify import dsa_audit
    monkeypatch.setattr(dsa_audit, "_constant_time", lambda v, ps: (
        {"unavailable": (0, 1)}, {"unavailable": "valgrind is not installed"}))
    path, keep = _dsa_shim(tmp_path)
    r = _audit_shim(path, edge=False, constant_time=True)
    assert r["detail"]["ct:unavailable"] == (0, 1)
    assert r["status"] == "CANNOT VERIFY" and r["verified"] is False


def test_acvp_suites_name_the_groups_their_vectors_lack(tmp_path):
    """The ACVP suites check pq-verify's references against whatever vectors
    they read. A directory without ML-DSA-65's sigVer groups still printed
    "keyGen + sigGen (byte-exact) + sigVer (bool-exact), Levels 2/3/5"; the
    SLH-DSA suite printed "all 12 FIPS 205 parameter sets" whatever ran. Now
    each lists what the pinned bundle has and the source lacked, and marks
    the run degraded (--require-full-coverage fails it)."""
    from pq_verify import core
    from pq_verify.hbs_suite import pqverify_lms_acvp
    sha2_128f = ("SLH-DSA-SHA2-128f",)
    cases = [
        ("ML-KEM ACVP", lambda **k: core.pqverify_acvp(**k), _KEM_SUITE_FILES,
         _kem_768_key_checks, "kyber_py", ("all groups", "Levels 1, 3, 5")),
        ("ML-DSA ACVP", lambda **k: core.pqverify_mldsa_acvp(**k), _DSA_FILES,
         lambda s, g: "sigVer" in s and g.get("parameterSet") == "ML-DSA-65",
         "dilithium_py", ("Levels 2/3/5",)),
        ("SLH-DSA ACVP", lambda **k: core.pqverify_slhdsa_acvp(param_sets=sha2_128f, **k),
         _SLHDSA_FILES,
         lambda s, g: "sigVer" in s and g.get("parameterSet") == sha2_128f[0],
         "slhdsa", ("all 12",)),
        ("LMS ACVP", lambda **k: pqverify_lms_acvp(**k), _LMS_FILES,
         lambda s, g: s == "LMS-sigVer-1.0", None, ()),
    ]
    before = {k: list(v) for k, v in core.DEGRADED.items()}
    try:
        for label, run, files, drop, dep, claims in cases:
            if dep:
                pytest.importorskip(dep)
            for k in core.DEGRADED:
                core.DEGRADED[k][:] = []
            vd = _vector_dir(tmp_path, files, drop=drop, name=label.replace(" ", "-"))
            with contextlib.redirect_stdout(io.StringIO()) as out:
                r = run(vector_dir=vd)
            assert r["missing"], label
            assert any(s.startswith(label) for s in core.DEGRADED["skipped_checks"]), (
                label, core.DEGRADED["skipped_checks"])
            for claim in claims:
                assert claim not in out.getvalue(), (label, claim)
            for k in core.DEGRADED:                           # the control
                core.DEGRADED[k][:] = []
            with contextlib.redirect_stdout(io.StringIO()):
                r = run(vector_dir=_vector_dir(tmp_path, files, name=label + "-all"))
            assert r["missing"] == [] and not core.DEGRADED["skipped_checks"], label
    finally:
        for k, v in before.items():
            core.DEGRADED[k][:] = v


def test_the_kem_acvp_suite_says_verified_only_when_something_was(tmp_path):
    """With no vector to run it printed "ML-KEM VERIFIED end-to-end ... all
    groups" (0 == 0) while returning verified=False."""
    from pq_verify import core
    pytest.importorskip("kyber_py")
    before = {k: list(v) for k, v in core.DEGRADED.items()}
    try:
        vd = _vector_dir(tmp_path, _KEM_SUITE_FILES, drop=lambda s, g: True)
        with contextlib.redirect_stdout(io.StringIO()) as out:
            r = core.pqverify_acvp(vector_dir=vd)
    finally:
        for k, v in before.items():
            core.DEGRADED[k][:] = v
    assert r["verified"] is False and r["total"] == 0
    assert "VERIFIED" not in out.getvalue()


def _kem_suite_dir(tmp_path, mutate, name):
    """The pinned ML-KEM suite files as a --vector-dir, after mutate(encapDecap)."""
    import json, os
    vd = _vector_dir(tmp_path, _KEM_SUITE_FILES, name=name)
    path = os.path.join(vd, "ML-KEM-encapDecap-FIPS203", "internalProjection.json")
    with open(path) as fh:
        doc = json.load(fh)
    mutate(doc)
    with open(path, "w") as fh:
        json.dump(doc, fh)
    return vd


def _strip_a_decaps_key(doc):
    t = _decaps_groups(doc)[0]["tests"][0]
    for k in ("dk", "d", "z"):
        t.pop(k, None)
    return 1


def _add_an_unknown_function(doc):
    import copy
    g = copy.deepcopy(_decaps_groups(doc)[0])
    g["function"], g["tgId"] = "decapsulationKeyRefresh", 10_000
    doc["testGroups"].append(g)
    return len(g["tests"])


@pytest.mark.parametrize("mutate", [_strip_a_decaps_key, _add_an_unknown_function])
def test_the_kem_acvp_suite_is_not_verified_with_a_test_it_could_not_run(tmp_path, mutate):
    """A test the vectors held and the suite could not run (a decapsulation
    test with no key, a function the suite does not know) printed NOT RUN,
    and the suite still returned verified=True: --acvp exited 0 and its
    report said VERIFIED. A group the vectors lack stays scope."""
    pytest.importorskip("kyber_py")
    from pq_verify import core
    from pq_verify.report import to_json_acvp
    n = []
    vd = _kem_suite_dir(tmp_path, lambda d: n.append(mutate(d)), mutate.__name__)
    with _isolated_degraded():
        with contextlib.redirect_stdout(io.StringIO()) as out:
            r = core.pqverify_acvp(vector_dir=vd)
        assert [s for s in core.DEGRADED["skipped_checks"]
                if s == f"ML-KEM ACVP ({n[0]} test(s) the suite could not run)"]
    assert (r["skipped"], r["verified"]) == (n[0], False), out.getvalue()
    assert r["passed"] == r["total"] > 0                  # nothing it ran failed
    assert f"NOT RUN: {n[0]} test(s) the suite could not run" in out.getvalue()
    doc = to_json_acvp({"ML-KEM (FIPS 203)": r})
    assert (doc["verified"], doc["status"]) == (False, "CANNOT VERIFY")
    assert doc["suites"]["ML-KEM (FIPS 203)"]["skipped"] == n[0]
    with _isolated_degraded():
        code, out = _cli("--acvp", "--vector-dir", vd)
    assert code == 1 and "FAILING: ACVP CANNOT VERIFY" in out, out
    # The control: a group the vectors lack is a partial scope, as before.
    with _isolated_degraded():
        with contextlib.redirect_stdout(io.StringIO()):
            r = core.pqverify_acvp(vector_dir=_vector_dir(
                tmp_path, _KEM_SUITE_FILES, drop=_kem_768_key_checks, name="scope"))
    assert r["missing"] and r["skipped"] == 0 and r["verified"] is True
    doc = to_json_acvp({"ML-KEM (FIPS 203)": r})
    assert doc["status"] == "VERIFIED" and doc["scope"]["complete"] is False


@pytest.mark.parametrize("unrunnable", ["reference", "bundle"])
def test_the_slhdsa_suite_is_not_verified_with_a_set_it_cannot_run(tmp_path, monkeypatch,
                                                                     unrunnable):
    """A group whose parameter set the reference does not have was left out
    with a SKIP line, and the suite verified on what was left. A set the
    pinned bundle lacks (one NIST adds, under --live) was not even listed
    among the groups not run."""
    slhdsa = pytest.importorskip("slhdsa")
    import copy, json, os
    import slhdsa.lowlevel.parameters as params
    from pq_verify import core
    from pq_verify.report import to_json_acvp
    keep = ("SLH-DSA-SHA2-128f", "SLH-DSA-SHAKE-128f")
    if unrunnable == "reference":            # the installed reference lacks a set
        monkeypatch.delattr(params, "shake_128f")
        kw, n = {"param_sets": keep}, 10 + 42
    else:                                    # the vectors hold a set nobody knows
        files = {d: v for d, v in _SLHDSA_FILES.items() if "sigGen" not in d}
        vd = _vector_dir(tmp_path, files, name="slh",
                         drop=lambda s, g: g.get("parameterSet") != keep[0])
        path = os.path.join(vd, "SLH-DSA-sigVer-FIPS205", "prompt.json")
        with open(path) as fh:
            doc = json.load(fh)
        new = copy.deepcopy(doc["testGroups"][0])
        new["parameterSet"], new["tgId"] = "SLH-DSA-SHA2-128x", 10_000
        doc["testGroups"].append(new)
        with open(path, "w") as fh:
            json.dump(doc, fh)
        kw, n = {"vector_dir": vd}, len(new["tests"])
    with _isolated_degraded():
        with contextlib.redirect_stdout(io.StringIO()) as out:
            r = core.pqverify_slhdsa_acvp(**kw)
        assert [s for s in core.DEGRADED["skipped_checks"]
                if s.startswith(f"SLH-DSA ACVP ({n} test(s) the suite could not run")]
    assert r["passed"] == r["total"] > 0, out.getvalue()
    assert (r["skipped"], r["verified"]) == (n, False)
    assert f"NOT RUN: {n} test(s) the suite could not run" in out.getvalue()
    doc = to_json_acvp({"SLH-DSA (FIPS 205)": r})
    assert (doc["verified"], doc["status"]) == (False, "CANNOT VERIFY")


def test_the_acvp_report_holds_every_suite_to_its_own_verdict():
    """The report verified on the counts it summed: a suite that ran no
    vector (verified False, 0 of 0) beside one that passed read VERIFIED."""
    from pq_verify.report import to_json_acvp
    kem = {"verified": False, "passed": 0, "total": 0,
           "missing": ["keyGen/ML-KEM-512"], "skipped": 0}
    dsa = {"verified": True, "passed": 615, "total": 615, "missing": []}
    doc = to_json_acvp({"ML-KEM (FIPS 203)": kem, "ML-DSA (FIPS 204)": dsa})
    assert (doc["verified"], doc["status"]) == (False, "CANNOT VERIFY")
    doc = to_json_acvp({"ML-DSA (FIPS 204)": dsa})
    assert (doc["verified"], doc["status"]) == (True, "VERIFIED")


def test_the_edge_check_with_nothing_to_run_is_not_verified(monkeypatch):
    from pq_verify import edge
    empty = lambda *a, **k: {"stages": {}, "failures": [], "not_applicable": 0}
    monkeypatch.setattr(edge, "run_kem", empty)
    monkeypatch.setattr(edge, "run_dsa", empty)
    monkeypatch.setattr(edge, "ReferenceKEM", lambda ps: None)
    monkeypatch.setattr(edge, "ReferenceDSA", lambda ps: None)
    r = edge.pqverify_edge(verbose=False)
    assert r["total"] == 0 and r["verified"] is False and r["status"] != "VERIFIED"


def test_vector_source_flags_need_a_route_that_reads_vectors(tmp_path):
    """--vector-dir and --live were ignored, without a word, by every route
    that does not read ACVP vectors -- --audit-kem among them, which audited
    against the pinned bundle while the user named another. A modifier
    without its task is an input error (exit 2), as for every other one."""
    vd = str(tmp_path)
    lib = tmp_path / "lib.so"
    lib.write_bytes(b"\x7fELF")
    for argv in (["--vector-dir", vd], ["--live"],
                 ["--audit-hbs", str(lib), "--vector-dir", vd],
                 ["--audit-fndsa", str(lib), "FN-DSA-512", "--live"],
                 ["--audit-contained", str(lib), "ML-KEM-768", "--vector-dir", vd],
                 ["--acvp", "--live", "--vector-dir", vd]):
        code, out = _cli(*argv)
        assert code == 2, (argv, out[-300:])


def test_audit_kem_reads_the_vector_directory_it_is_given(tmp_path):
    import json as _json
    so = _mlkem_ref_so(tmp_path)
    vd = _vector_dir(tmp_path, _KEM_AUDIT_FILES, drop=_kem_768_key_checks)
    rpt = tmp_path / "kem.json"
    code, out = _cli("--audit-kem", so, "ML-KEM-768", "--vector-dir", vd,
                     "--accumulated", "0", "--json", str(rpt))
    doc = _json.loads(rpt.read_text())
    assert "vectors : local:" in out, out[-600:]
    assert doc["status"] == "CANNOT VERIFY" and code == 1
    assert "stage ekCheck: no NIST vector ran, so it was not checked" in doc["findings"]


def test_a_vector_directory_that_lacks_a_file_is_an_input_error(tmp_path):
    """A mistyped --vector-dir reached the audit, which stopped on the
    missing file, and the CLI said "the dynamic linker could not load it"
    and exited 1, the code CI reads as a faulty library."""
    lib = tmp_path / "lib.so"
    lib.write_bytes(b"\x7fELF")
    absent = str(tmp_path / "absent")
    keygen_only = _vector_dir(tmp_path, {"ML-KEM-keyGen-FIPS203": ("internalProjection.json",)},
                              name="keygen-only")
    keygen_suite = _vector_dir(tmp_path, {"ML-KEM-keyGen-FIPS203": ("prompt.json",
                                                                    "expectedResults.json")},
                               name="keygen-suite")
    for argv, named in (
            (["--audit-dsa", str(lib), "ML-DSA-65", "--vector-dir", absent], absent),
            (["--acvp", "--vector-dir", absent], absent),
            (["--audit-kem", str(lib), "ML-KEM-768", "--vector-dir", keygen_only],
             "ML-KEM-encapDecap-FIPS203/internalProjection.json"),
            # on main: a prompt of keyGen questions alone, exit 0
            (["--emit-prompt", "ML-KEM-512", "--prompt-out", str(tmp_path / "p.json"),
              "--vector-dir", keygen_suite], "ML-KEM-encapDecap-FIPS203/prompt.json")):
        code, out = _cli(*argv)
        assert code == 2, (argv, out[-400:])
        assert named in out and "dynamic linker" not in out, (argv, out[-400:])


_RESPONSE_KEM_FILES = {d: ("prompt.json", "expectedResults.json")
                       for d in ("ML-KEM-keyGen-FIPS203", "ML-KEM-encapDecap-FIPS203")}


def _answer_from(local, prompt):
    """A response giving every question of `prompt` the answer `local` holds
    for it: a perfect responder to the prompt it was sent."""
    from pq_verify.response import _load
    out = {"schema": "pq-verify/acvp-response", "schema_version": "1.0",
           "promptId": prompt["promptId"], "parameterSet": prompt["parameterSet"],
           "suites": []}
    for s in prompt["suites"]:
        E = _load(local, s["suite"], "expectedResults.json")
        exp = {t["tcId"]: t for g in E["testGroups"] for t in g["tests"]}
        out["suites"].append({"suite": s["suite"], "testGroups": [
            {"tgId": g["tgId"], "tests": [
                {"tcId": t["tcId"], **{f: exp[t["tcId"]][f] for f in g["answerFields"]
                                       if f in exp[t["tcId"]]}}
                for t in g["tests"]]} for g in s["testGroups"]]})
    return out


def test_a_response_to_a_prompt_missing_a_group_is_incomplete(tmp_path, capsys):
    """--emit-prompt and --verify-response read the --vector-dir they are
    given. One without ML-KEM-512's decapsulation key checks posed none, and
    a response answering every question it did pose was VERIFIED, "byte-exact
    vs pinned NIST values": a verdict on an implementation never asked to
    check a decapsulation key, against values that were not the pinned
    bundle's. The pinned bundle is the measure here as in the audits."""
    import os
    from pq_verify.core import DEGRADED, _pkg_dir
    vd = _vector_dir(tmp_path, _RESPONSE_KEM_FILES,
                     drop=lambda s, g: g.get("parameterSet") == "ML-KEM-512"
                     and g.get("function") == "decapsulationKeyCheck")
    prompt = build_prompt("ML-KEM-512", vector_dir=vd)
    before = len(DEGRADED["skipped_checks"])
    r = verify_response(_write(tmp_path, _answer_from(vd, prompt)), vector_dir=vd,
                        verbose=True)
    out = capsys.readouterr().out
    assert r["status"] == "INCOMPLETE" and not r["verified"], r["status"]
    assert r["answered"] == r["questions"] == r["passed"] > 0   # what it asked was right
    assert r["not_asked"] == ["ML-KEM-encapDecap-FIPS203/decapsulationKeyCheck"]
    assert any("never asked" in f for f in r["findings"])
    assert any("never asked" in d for d in DEGRADED["skipped_checks"][before:])
    assert "the expected values in the vectors read" in out
    assert "pinned NIST values" not in out
    # a source with every group: nothing unasked, VERIFIED
    whole = _vector_dir(tmp_path, _RESPONSE_KEM_FILES, name="whole")
    prompt = build_prompt("ML-KEM-512", vector_dir=whole)
    r = verify_response(_write(tmp_path, _answer_from(whole, prompt), "whole.json"),
                        vector_dir=whole, verbose=False)
    assert r["status"] == "VERIFIED" and r["not_asked"] == []
    # and the pinned bundle itself
    pinned = os.path.join(_pkg_dir(), "vectors")
    prompt = build_prompt("ML-KEM-512")
    r = verify_response(_write(tmp_path, _answer_from(pinned, prompt), "pinned.json"),
                        verbose=True)
    assert r["status"] == "VERIFIED" and r["not_asked"] == []
    assert "pinned NIST values" in capsys.readouterr().out


def test_fresh_questions_read_no_vector_source(tmp_path):
    """--fresh-key questions are derived from a seed, not read, so
    --vector-dir and --live beside them did nothing: the prompt was written
    and the run exited 0. They are input errors, as with no task that reads
    vectors."""
    import os
    vd = _vector_dir(tmp_path, _RESPONSE_KEM_FILES)
    for i, src in enumerate((["--vector-dir", vd], ["--live"])):
        key = str(tmp_path / f"fresh{i}.key")
        code, out = _cli("--emit-prompt", "ML-KEM-512", "--fresh-key", key,
                         "--prompt-out", str(tmp_path / f"p{i}.json"), *src)
        assert code == 2 and "does nothing without" in out, (src, out[-300:])
        assert not os.path.exists(key)


def test_an_os_error_in_the_audit_process_keeps_its_errno(tmp_path, monkeypatch):
    """The child sent an OSError back as its text alone, so the parent could
    not tell a full disk from a library the dynamic linker refused."""
    import errno
    from pq_verify.isolate import run
    monkeypatch.syspath_prepend(str(_ISOLATE_TARGETS))
    with pytest.raises(OSError) as full:
        run("isolate_targets", "fail_with_errno", (errno.ENOSPC,), timeout=120)
    assert full.value.errno == errno.ENOSPC
    # no errno, and still not the linker's: the class the child raised comes back
    with pytest.raises(FileNotFoundError) as gone:
        run("isolate_targets", "fail_without_errno", ("file",), timeout=120)
    assert gone.value.raised_as == "FileNotFoundError"
    with pytest.raises(OSError) as offline:
        run("isolate_targets", "fail_without_errno", ("url",), timeout=120)
    assert offline.value.raised_as == "URLError" and offline.value.errno is None
    bad = tmp_path / "not-a-library.so"
    bad.write_text("not a library\n")
    with pytest.raises(OSError) as refused:
        run("isolate_targets", "load", (str(bad),), timeout=120)
    assert refused.value.errno is None and refused.value.raised_as == "OSError"


def _library_missing_a_dependency(tmp_path):
    """A shared object that needs one that is gone: what the dynamic linker
    refuses."""
    import shutil, subprocess
    if not shutil.which("gcc"):
        pytest.skip("gcc not available")
    (tmp_path / "dep.c").write_text("int pqvdep(void) { return 1; }\n")
    (tmp_path / "top.c").write_text("int pqvdep(void); int pqvtop(void) { return pqvdep(); }\n")
    subprocess.run(["gcc", "-shared", "-fPIC", "-o", str(tmp_path / "libpqvdep.so"),
                    str(tmp_path / "dep.c")], check=True, capture_output=True)
    subprocess.run(["gcc", "-shared", "-fPIC", "-o", str(tmp_path / "libpqvtop.so"),
                    str(tmp_path / "top.c"), "-L", str(tmp_path), "-lpqvdep"],
                   check=True, capture_output=True)
    (tmp_path / "libpqvdep.so").unlink()
    return str(tmp_path / "libpqvtop.so")


def test_the_cli_blames_the_linker_only_for_what_the_linker_refused(tmp_path):
    code, out = _cli("--audit-kem", _library_missing_a_dependency(tmp_path), "ML-KEM-768",
                     "--accumulated", "0")
    assert code == 1 and "the dynamic linker could not load it" in out
    assert "libpqvdep.so" in out


def test_an_operating_system_error_in_an_audit_is_not_blamed_on_the_linker(tmp_path,
                                                                          monkeypatch):
    """A full disk during the audit read "the dynamic linker could not load it
    ([Errno 28] No space left on device)", and so did NIST's server
    unreachable under --live, and a vector file that was gone."""
    import errno, os, urllib.error
    from pq_verify import core
    so = _mlkem_ref_so(tmp_path)
    monkeypatch.setenv("PQV_IN_PROCESS", "1")
    for exc, says in ((OSError(errno.ENOSPC, os.strerror(errno.ENOSPC)),
                       "No space left on device"),
                      (urllib.error.URLError("NIST's server is unreachable"),
                       "unreachable"),
                      (FileNotFoundError("the vector file the audit reads"),
                       "the vector file")):
        def stop(*a, _exc=exc, **k):
            raise _exc
        monkeypatch.setattr(core, "pqverify_audit_kem", stop)
        code, out = _cli("--audit-kem", so, "ML-KEM-768", "--accumulated", "0")
        assert code == 1 and says in out, (exc, out[-400:])
        assert "dynamic linker" not in out, (exc, out[-400:])
        assert "operating-system error" in out, (exc, out[-400:])


def test_every_route_that_reads_nist_vectors_is_held_to_its_coverage():
    """Each public function that takes a vector_dir is one the tests above
    hold to the rule, or is a step of one. A new one fails here until it is
    added, with a test that a source lacking a group cannot pass it."""
    import importlib, inspect, pkgutil
    held = {
        # vendor audits: a stage no vector reached fails (tests above)
        "pq_verify.core.pqverify_audit_kem",
        "pq_verify.dsa_audit.pqverify_audit_dsa",
        "pq_verify.slhdsa_audit.pqverify_audit_slhdsa",
        "pq_verify.slhdsa_audit.load_cases",          # its reader
        "pq_verify.slhdsa_audit.run",                 # its stages
        # ACVP suites: what the source lacked is listed and degrades the run
        "pq_verify.core.pqverify_acvp",
        "pq_verify.core.pqverify_mldsa_acvp",
        "pq_verify.core.pqverify_slhdsa_acvp",
        "pq_verify.hbs_suite.pqverify_lms_acvp",
        "pq_verify.core.pqverify_acvp_all",           # the four suites above
        # prompt/response: a group the pinned bundle has that the source
        # lacks was never asked, and the response is INCOMPLETE (tests
        # above); an unanswered question is INCOMPLETE too
        "pq_verify.response.verify_response",
        "pq_verify.response.emit_prompt",             # says what it did not ask
        "pq_verify.response.build_prompt",            # emit_prompt's document
        "pq_verify.response.available_parameter_sets",  # lists sets, no verdict
    }
    found = set()
    for m in pkgutil.iter_modules(pq_verify.__path__):
        try:
            mod = importlib.import_module(f"pq_verify.{m.name}")
        except ImportError:
            continue
        for name, fn in vars(mod).items():
            if (inspect.isfunction(fn) and fn.__module__ == mod.__name__
                    and not name.startswith("_")
                    and "vector_dir" in inspect.signature(fn).parameters):
                found.add(f"{mod.__name__}.{name}")
    assert found == held, (sorted(found - held), sorted(held - found))
