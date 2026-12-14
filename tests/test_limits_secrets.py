"""LIMITS.md says pq-verify does not detect a secret that a library leaves in
memory after use. These tests hold that line to the code.

tests/data/mlkem_ref.c built with -DMUT_KEEP_SECRET copies the message
Decaps decrypts, the secret its shared key is derived from, into a global and
leaves it there. The first test shows the copy is really made, so the second
cannot pass for want of one; the second shows that --audit-kem still verifies
the library; the third that LIMITS.md says so. If an audit ever learns to
find such a copy, the second test fails, and LIMITS.md has to say what that
check covers instead.
"""
import contextlib
import ctypes
import io
import pathlib
import shutil
import subprocess

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
EK, DK, CT = 1184, 2400, 1088                       # ML-KEM-768 sizes, in bytes


def _keep_secret_so(tmp_path):
    cc = shutil.which("cc") or shutil.which("gcc")
    if not cc:
        pytest.skip("no C compiler")
    so = tmp_path / "libmlkemref3_keep_secret.so"
    subprocess.run([cc, "-std=gnu11", "-O1", "-fPIC", "-shared", "-DK=3",
                    "-DMUT_KEEP_SECRET", "-o", str(so),
                    str(ROOT / "tests" / "data" / "mlkem_ref.c")],
                   check=True, capture_output=True)
    return str(so)


def test_the_library_leaves_a_copy_of_its_secret_after_decaps(tmp_path):
    lib = ctypes.CDLL(_keep_secret_so(tmp_path))
    u8 = ctypes.c_uint8
    ek, dk, ct = (u8 * EK)(), (u8 * DK)(), (u8 * CT)()
    ss, ss_again = (u8 * 32)(), (u8 * 32)()
    m = bytes(range(100, 132))
    assert lib.pqvref_mlkem768_keypair_derand(ek, dk, (u8 * 64)(*range(64))) == 0
    assert lib.pqvref_mlkem768_enc_derand(ct, ss, ek, (u8 * 32)(*m)) == 0
    kept = (u8 * 32).in_dll(lib, "pqvref_kept")
    assert bytes(kept) == bytes(32)                  # nothing kept before Decaps
    assert lib.pqvref_mlkem768_dec(ss_again, ct, dk) == 0
    assert bytes(ss_again) == bytes(ss)              # a correct Decaps,
    assert bytes(kept) == m                          # and its secret left behind


def test_kem_audit_still_verifies_a_library_that_leaves_its_secret(tmp_path):
    from pq_verify.core import pqverify_audit_kem
    with contextlib.redirect_stdout(io.StringIO()):
        r = pqverify_audit_kem(_keep_secret_so(tmp_path), "ML-KEM-768",
                               edge=False, accumulated=0)
    assert r["verified"] is True and r["status"] == "VERIFIED", r["status"]


def test_limits_says_a_secret_left_in_memory_is_not_detected():
    text = (ROOT / "LIMITS.md").read_text(encoding="utf-8")
    assert "\n## Outside the code\n" in text
    outside = text.split("\n## Outside the code\n", 1)[1].split("\n## ", 1)[0]
    item = next((i for i in outside.split("\n- ")
                 if i.startswith("**Secrets left in memory.**")), None)
    assert item, "LIMITS.md's 'Outside the code' has no 'Secrets left in memory' item"
    flat = " ".join(item.split())
    assert "does not check whether a library wipes its secrets after use" in flat
    assert "is not detected" in flat
