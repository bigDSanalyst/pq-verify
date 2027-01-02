/*
 * Test shim: PQClean's ML-DSA-65 API shape (PQClean 0586a82,
 * crypto_sign/ml-dsa-65/clean/api.h), forwarded to callbacks the test
 * registers (backed by dilithium-py) and linked with pq-verify's randomness
 * harness.
 *
 * What makes it worth a shim of its own: PQClean's plain crypto_sign_signature
 * and crypto_sign_verify take NO context -- five arguments -- beside the *_ctx
 * forms, which take it (seven). pq-crystals ref's plain forms (mldsa_shim.c)
 * take it, and it exports no *_ctx form. ctypes cannot tell the two apart
 * from the symbol name, so the audit has to know which is bound.
 *
 * -DPQVTEST_NO_CTX leaves the *_ctx forms out, as a build with a version
 * script might: the plain forms are then the only pure entry points.
 *
 * -DPQVTEST_AS_SHIPPED is PQClean's library as its users have it: without the
 * internal API below, and with keypair() and signature() drawing from the
 * system, not from pq-verify's harness (leave the harness out of the build).
 */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef PQVTEST_AS_SHIPPED
#include <sys/random.h>
#define randombytes getentropy
#else
int randombytes(uint8_t *out, size_t n);
#endif

typedef int (*kp_cb)(uint8_t *pk, uint8_t *sk, const uint8_t *seed);
typedef int (*sig_cb)(uint8_t *sig, size_t *siglen, const uint8_t *m, size_t mlen,
                      const uint8_t *pre, size_t prelen, const uint8_t *rnd,
                      const uint8_t *sk);
typedef int (*ver_cb)(const uint8_t *sig, size_t siglen, const uint8_t *m, size_t mlen,
                      const uint8_t *pre, size_t prelen, const uint8_t *pk);

static kp_cb KP;
static sig_cb SG;
static ver_cb VF;

void pqvtest_register(kp_cb kp, sig_cb sg, ver_cb vf, int extra_rng) {
  (void)extra_rng;
  KP = kp; SG = sg; VF = vf;
}

#define NAME(x) PQCLEAN_MLDSA65_CLEAN_crypto_sign_##x

int NAME(keypair)(uint8_t *pk, uint8_t *sk) {
  uint8_t seed[32];
  randombytes(seed, 32);
  return KP(pk, sk, seed);
}

#ifndef PQVTEST_AS_SHIPPED
/* PQClean has no internal API; these stand in for it as in mldsa_shim.c, so
 * the internal and pre-hash stages have an entry point. */
int NAME(signature_internal)(uint8_t *sig, size_t *siglen,
                             const uint8_t *m, size_t mlen,
                             const uint8_t *pre, size_t prelen,
                             const uint8_t *rnd, const uint8_t *sk) {
  return SG(sig, siglen, m, mlen, pre, prelen, rnd, sk);
}

int NAME(verify_internal)(const uint8_t *sig, size_t siglen,
                          const uint8_t *m, size_t mlen,
                          const uint8_t *pre, size_t prelen,
                          const uint8_t *pk) {
  return VF(sig, siglen, m, mlen, pre, prelen, pk);
}
#endif

static int sign_pre(uint8_t *sig, size_t *siglen, const uint8_t *m, size_t mlen,
                    const uint8_t *pre, size_t prelen, const uint8_t *sk) {
  uint8_t rnd[32];
  randombytes(rnd, 32);
  return SG(sig, siglen, m, mlen, pre, prelen, rnd, sk);
}

static void ctx_pre(uint8_t *pre, const uint8_t *ctx, size_t ctxlen) {
  pre[0] = 0;
  pre[1] = (uint8_t)ctxlen;
  if (ctxlen) memcpy(pre + 2, ctx, ctxlen);
}

/* Five arguments: no context. M' = 00 00 || m. */
int NAME(signature)(uint8_t *sig, size_t *siglen,
                    const uint8_t *m, size_t mlen, const uint8_t *sk) {
  return sign_pre(sig, siglen, m, mlen, (const uint8_t *)"\0\0", 2, sk);
}

int NAME(verify)(const uint8_t *sig, size_t siglen,
                 const uint8_t *m, size_t mlen, const uint8_t *pk) {
  return VF(sig, siglen, m, mlen, (const uint8_t *)"\0\0", 2, pk);
}

#ifndef PQVTEST_NO_CTX
/* Seven arguments: the context-taking forms, FIPS 204's own interface. */
int NAME(signature_ctx)(uint8_t *sig, size_t *siglen,
                        const uint8_t *m, size_t mlen,
                        const uint8_t *ctx, size_t ctxlen, const uint8_t *sk) {
  uint8_t pre[257];
  if (ctxlen > 255) return -1;
  ctx_pre(pre, ctx, ctxlen);
  return sign_pre(sig, siglen, m, mlen, pre, 2 + ctxlen, sk);
}

int NAME(verify_ctx)(const uint8_t *sig, size_t siglen,
                     const uint8_t *m, size_t mlen,
                     const uint8_t *ctx, size_t ctxlen, const uint8_t *pk) {
  uint8_t pre[257];
  if (ctxlen > 255) return -1;
  ctx_pre(pre, ctx, ctxlen);
  return VF(sig, siglen, m, mlen, pre, 2 + ctxlen, pk);
}
#endif
