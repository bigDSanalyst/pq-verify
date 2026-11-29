"""The ML-DSA audit's calling conventions, at the C boundary.

PQClean's and pq-crystals ref's ML-DSA APIs share the pqcrystals convention
and the names crypto_sign_signature / crypto_sign_verify, and differ in what
those take: PQClean's take no context (five arguments), beside *_ctx forms
that do; the ref's take it (seven), and it exports no *_ctx form. ctypes
cannot tell them apart from the name, so pq_verify.dsa_audit reads which is
bound off the binding, and calls each as its own header declares. These hold
it to that, with a stand-in of each shape over dilithium-py.

Kept apart from test_pqverify.py for that file's size alone; the shim builder
and the audit runner are imported from there.
"""
import contextlib
import io

from tests.test_pqverify import _audit_shim, _dsa_shim

_PQCLEAN = "PQCLEAN_MLDSA65_CLEAN_crypto_sign_"
# NIST's ML-DSA-65 pure groups: 30 sigGen and 15 sigVer, of which all but 2
# and 1 carry a context.
_PQCLEAN_PLAIN = {"sigGenPure": (2, 2, 28), "sigVerPure": (1, 1, 14)}


def _assert_plain_pqclean_api(r, ctx=True):
    """The audit went through the five-argument signature()/verify(): the
    empty-context vectors byte-exact, the others not applicable with the
    reason, nothing counted as a pass that did not run. `ctx`: the library
    has the *_ctx forms, which the reason names."""
    assert r["via"]["sigGenPure"] == _PQCLEAN + "signature"
    assert r["via"]["sigVerPure"] == _PQCLEAN + "verify"
    for stage, (p, t, na) in _PQCLEAN_PLAIN.items():
        assert r["detail"][stage] == (p, t), stage
        assert r["not_applicable"][stage][0] == na, stage
        why = r["not_applicable"][stage][1]
        assert why.startswith(r["via"][stage] + " takes no context"), why
        assert ("needs " + r["via"][stage] + "_ctx" in why) is ctx, why
    assert r["verified"] and r["status"] == "VERIFIED" and r["rng"] == []
    # the internal and pre-hash stages are as through any pqcrystals library
    assert r["detail"]["keyGen"] == (25, 25)
    assert r["detail"]["sigGenInternal"] == (30, 30)
    assert r["detail"]["sigVerInternal"] == (15, 15)


def test_dsa_audit_calls_pqcleans_plain_api_as_declared(tmp_path):
    """PQClean's crypto_sign_signature and crypto_sign_verify take no context
    (five arguments, api.h at 0586a82); pq-crystals ref's take it (seven),
    and ctypes cannot tell the two apart. With the *_ctx forms left out of
    the build, main bound the plain forms and called them with the ref's
    arguments: the context pointer stood where the key is read from, the
    library read on past a one-byte buffer, and the correct library was
    FINDINGS PRESENT -- sigGenPure 0/30, every signature "differs from NIST";
    sigVerPure 12/15, the twelve invalid signatures "rejected" by the garbage
    key as readily as the three valid ones."""
    from pq_verify.dsa_audit import VendorDSA, pqverify_audit_dsa
    from pq_verify.report import to_json_dsa
    trimmed, keep = _dsa_shim(tmp_path, source="mldsa_pqclean_shim.c",
                              flags=("-DPQVTEST_NO_CTX",))
    with contextlib.redirect_stdout(io.StringIO()) as out:
        r = pqverify_audit_dsa(trimmed, "ML-DSA-65", edge=False, accumulated=0)
    _assert_plain_pqclean_api(r, ctx=False)
    assert (f"  n/a   {'sigGenPure':15s} 28 vector(s): " + _PQCLEAN
            + "signature takes no context") in out.getvalue()
    doc = to_json_dsa(r, param_set="ML-DSA-65")
    assert doc["verified"] and doc["scope"]["complete"] is False
    assert doc["scope"]["not_applicable"] == 42 + 30 + 15 + 12
    # which form is bound is read off the binding: the ref's plain form takes
    # a context (mldsa_shim.c, no *_ctx form); PQClean's does not, beside its
    # *_ctx forms or, trimmed, under its own namespace. With both forms
    # exported the plain one is not bound at all, so it has no entry.
    ref, keep2 = _dsa_shim(tmp_path)
    full, keep3 = _dsa_shim(tmp_path, source="mldsa_pqclean_shim.c")
    takes = {shape: VendorDSA(path, "ML-DSA-65").plain_takes_ctx
             for shape, path in (("ref", ref), ("pqclean", full), ("trimmed", trimmed))}
    assert takes == {"ref": {"sign": True, "verify": True},
                     "pqclean": {},
                     "trimmed": {"sign": False, "verify": False}}


def test_dsa_audit_uses_an_explicitly_named_entry_point_before_the_ctx_form(tmp_path):
    """--dsa-symbol sign=.../verify= named PQClean's plain forms, which
    resolve_symbols keeps (2.12.0). via() still chose the *_ctx forms that
    auto-detection found beside them, so the named entry points were never
    called: the report's `via` said *_signature_ctx. The named one is used
    now, and a case with a context through it is not applicable, as through
    liboqs's context-less OQS_SIG_*_sign."""
    path, keep = _dsa_shim(tmp_path, source="mldsa_pqclean_shim.c")
    auto = _audit_shim(path, edge=False)
    assert auto["verified"]
    assert auto["via"]["sigGenPure"] == _PQCLEAN + "signature_ctx"
    assert auto["via"]["sigVerPure"] == _PQCLEAN + "verify_ctx"
    assert auto["detail"]["sigGenPure"] == (30, 30)
    assert "sigGenPure" not in auto["not_applicable"]
    named = _audit_shim(path, edge=False, symbols={"sign": _PQCLEAN + "signature",
                                                     "verify": _PQCLEAN + "verify"})
    _assert_plain_pqclean_api(named)
    # the *_ctx form named explicitly is used as before, beside or not
    ctx = _audit_shim(path, edge=False, symbols={"sign_ctx": _PQCLEAN + "signature_ctx",
                                                   "verify_ctx": _PQCLEAN + "verify_ctx"})
    assert ctx["via"]["sigGenPure"] == _PQCLEAN + "signature_ctx"
    assert ctx["detail"]["sigGenPure"] == (30, 30)
    # a *_ctx symbol named under the plain role is called with its context:
    # the name says it takes one, whatever the role says
    slip = _audit_shim(path, edge=False, symbols={"sign": _PQCLEAN + "signature_ctx",
                                                    "verify": _PQCLEAN + "verify_ctx"})
    assert slip["detail"]["sigGenPure"] == (30, 30)
    assert slip["detail"]["sigVerPure"] == (15, 15)
