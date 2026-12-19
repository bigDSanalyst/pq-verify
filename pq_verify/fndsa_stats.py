"""The statistics of an FN-DSA library's signatures -- DRAFT TRACK, ahead of
FIPS 206.

A Falcon signature is a short vector s = (s1, s2) that the signer's Gaussian
sampler draws from a spherical discrete Gaussian of parameter sigma (165.74
for FN-DSA-512, 168.39 for FN-DSA-1024), centred on 0, over the lattice coset
the message's hash point picks. The sign stage checks each signature for
validity: short enough, canonically encoded, its nonce new. A sampler that is
biased, or that draws with the wrong sigma, still produces valid signatures,
and its output leaks the secret key over enough of them. Falcon's
known-answer tests catch such a sampler only where they can be run, with the
NIST DRBG standing in for the library's randomness; a library whose signing
randomness pq-verify does not control cannot be held to them.

This stage asks the library for N signatures (1,000 by default) of distinct
messages under one key from its own keypair, recomputes s1 = c - s2 h mod q
for each, exactly, and tests the N * 2n coefficients against what an exact
sampler gives:
    valid       every signature decodes and lies within the norm bound
    centred     the 2n per-coefficient means: chi-square on 2n degrees of freedom
    scale       the variance of all the coefficients together, against sigma^2
    symmetric   as many positive coefficients as negative
    covariance  at each of the n/2 points of the FFT, the centred 2x2
                covariance of (s1, s2) must be the identity times the
                variance. Falcon's sampler works point by point in the FFT
                domain, along the Gram-Schmidt directions of the secret basis;
                a tree that stretches some directions and shrinks others keeps
                the variance and shows here. The sums are exact (s1 adj(s1),
                s2 adj(s2), s1 adj(s2), each a Kronecker product); see
                covariance().
    shape       the distribution. Each coefficient of an exact sampler's
                signature closely follows the discrete Gaussian D_{Z,sigma}
                (sigma is above the lattice's smoothing parameter; measured
                below), so the histograms of |s1| and of |s2| are each held
                to the D_{Z,sigma'} whose sigma' fits their own mean square.
                The fit leaves the scale to the scale test, and |x| the sign
                to the symmetry test: what is left is the shape. 16 bins of
                equal probability, the top one halved while each half
                expects about 50 draws, so that the far tail has bins of
                its own (25 bins for FN-DSA-512 at 1,000 signatures, 26 for
                FN-DSA-1024); Pearson's chi-square, summed over the two; see
                shape().
    logratio    the variance of log|x/y| over the pairs of nonzero
                neighbours (s[2i], s[2i+1]), against its value for
                D_{Z,sigma} from the second-order Mellin-zeta form of the
                log-ratio paper (logratio_reference(), 1.2e-13 from the
                exact sum). The ratio drops the scale, |.| the sign, and a
                pair with a zero is not counted; what moves it is mass taken
                from or given to the small values, where log|x| has its
                largest leverage and the shape test's first bin pools
                |x| <= 13. A sampler that draws again 12% of the time when
                |x| <= 3 moves it by about 9 standard errors at 1,000
                signatures, every test above passing; see logratio().
    integer     SAGA's chi-square: the signed coefficients, s1 and s2
                together, against D_{Z,sigma} at the parameter set's own
                sigma, in SAGA's buckets (pooled from the left until each
                expects 10 draws: 1,171 for FN-DSA-512 at 1,000 signatures,
                1,253 for FN-DSA-1024), with no coefficient past SAGA's
                14 sigma. It sees what the log-ratio cannot: a sampler that
                returns 0 for 0.12% of its draws fails it at about 11 and
                passes every other test; see integer().
A test fails beyond 6 standard deviations (the chi-squares one-sided, the
log-ratio two-sided). A correct library fails one about 3.6 times in 10^8
audits of FN-DSA-512 and 2.2 times in 10^8 of FN-DSA-1024, mostly on the
centring and covariance chi-squares: the exact tail at 6 standard
deviations is 1.4e-8 for each on FN-DSA-512 (1,024 degrees of freedom; the
covariance's, matched as a scaled chi-square, about 1,017) and 7.1e-9 on
FN-DSA-1024, against 2.0e-9 for each of the scale and symmetry tests, which
are near normal, 2.0e-9 for the log-ratio, 9.7e-10 for the integer
chi-square and at most 7.1e-10 for the shape. The shape's chi-square, on 48
degrees of freedom (50 for FN-DSA-1024), is too skewed for
(chi2 - d) / sqrt(2d); its z is Wilson and Hilferty's normal score, which
reaches 6 where the chi-square's exact tail is 7.1e-10, and fitting sigma
only lowers that (Chernoff and Lehmann). The integer chi-square's score
reaches 6 at its exact tail of 9.7e-10, for 100 to 100,000 signatures. The
log-ratio's z is a studentised variance: a squared log-ratio has skewness
3.45, but over 509,500 pairs the one-term Edgeworth expansion puts 1.3e-9
of the tail below -6 and 0.6e-9 above +6.

alpha= (limits()) holds the checks to a family-wise false-alarm rate
instead: a third of it to the first five checks together, a third to the
log-ratio, a third to the integer chi-square, as procedure (vi) of the
log-ratio paper does at 1e-3. Simulated audits of independent D_{Z,sigma}
coefficients (20,000 of FN-DSA-512 at 1,000 signatures, the covariance
test left out) fail 0.080% of the time at alpha = 1e-3; a sampler that
draws again 7.5% of the time when |x| <= 3 fails 99.4% of them, the first
five checks alone, at the same rate, 2%.

On PQClean's Falcon, 149 keys (116 of FN-DSA-512, 33 of FN-DSA-1024, 1,000
signatures each) stayed within 3.7 on the first three tests; the 95 of them
run with the covariance test (68 and 27) within 3.1 on it, and the 84 run
with the shape test (60 and 24) within 2.3 on it, its z averaging -0.34 and
-0.01 with standard deviations of 0.86 and 0.91. The 90 run with the
log-ratio and integer tests (60 and 30) stayed within 2.7 on the first, its
z averaging +0.11 and +0.12 with standard deviations of 1.08 and 0.81, and
within 2.9 on the second (-0.07 and -0.23; 0.97 and 1.23); their variance
of log|x/y|, pooled, is 2.27812 +- 0.00077 against 2.277494 for FN-DSA-512
and 2.28000 +- 0.00057 against 2.279544 for FN-DSA-1024. Simulated spherical
Gaussian signatures give the covariance's z a mean of +0.08 +- 0.10 and a
standard deviation of 0.94 (80 runs of FN-DSA-512). Simulated audits of
independent D_{Z,sigma} coefficients give the shape's z a mean of -0.21
and a standard deviation of 1.01, its upper tail lighter than a normal
one's: 46 of 4,000,000 runs of FN-DSA-512 passed 4, against 127, and 30
of 2,000,000 of FN-DSA-1024, against 63.

On PQClean's Falcon-512 with 1,000 signatures, four planted defects still
sign validly:
  - a sampler whose sign bit is 1 with probability 136/256 instead of 1/2
    drifts by 51 to 62 standard deviations (20 keys);
  - one that draws with a sigma 2% low sits 21 to 27 standard deviations
    below the expected variance (18 keys);
  - one whose top-level conditioning coefficient (the l10 that ffSampling
    adds to the first half's target) is 0.5% too large has a covariance 22
    to 40 standard deviations off, the centring, scale and symmetry tests
    within 3.0 (20 keys);
  - a signer that redraws whenever some |s2| exceeds 597 (3.6 sigma, where
    the encoding allows 2047), one signature in seven, fails the shape test
    alone, at 7.5 to 9.1 (20 keys): the tail of |s2| is gone, while its
    variance is only about half a percent low (the scale test's z -0.1 to
    -4.8).
The shape test, run on half the keys of the first three (29), saw none of
them, staying within 2.0. On 2 keys of each, the log-ratio saw none of the
four (|z| within 1.6), and the integer chi-square failed the sigma 2% low
alone (z 12.4 and 13.3). No planted signer moves the log-ratio. Its defect,
mass moved at the small values, is hard for a valid signature to carry:
each coefficient is a basis-weighted sum of many draws, which averages a
sampler's own faults towards a Gaussian, and a change to s2 alone changes
s1 = c - s2 h with it and breaks the norm bound, so what remains is a rule
that redraws finished signatures, as the fourth signer does on its tail.

Not seen here:
  - a defect inside the sampler that the signing basis averages away. Each
    coefficient of a signature sums the 2n values ffSampling drew for it,
    weighted by the secret basis, so it comes out near Gaussian whatever
    the draws' own shape. A base sampler with one row of its table zeroed,
    so that every value above 6 comes out one less (about one draw in
    4,000), leaves every statistic within noise, the shape's included
    (measured, PQClean, 16 keys; the shape test on 8 of them).
  - a covariance off only at particular coefficients, which the FFT
    averages across its points, and correlations between different points
    of the FFT;
  - one that shows only after more signatures, under other keys, or for
    particular messages;
  - a smaller bias than the test resolves. At 1,000 signatures, a sign bit
    within about one point of 1/2, or a sigma within about half a percent,
    passes; so does the conditioning coefficient 0.1% off (its covariance
    grows with the square of the error: 9 to 13 at 0.3%), and a signer that
    redraws on a bound beyond about 3.7 sigma (3.9 for FN-DSA-1024), where
    the shape's expected z falls to 6. The drift, covariance and shape
    statistics grow with the number of signatures, the variance one with
    its square root.
  - timing, and the key generator's own randomness.
"""
import bisect as _bisect
import cmath as _cmath
import math as _math
from collections import Counter as _Counter
from statistics import NormalDist as _NormalDist

from . import fndsa as F

SIGMA = {9: 165.7366171829776, 10: 168.38857144654395}   # Falcon round 3's sigma
SIGNATURES = 1000
THRESHOLD = 6.0
CHECKS = ("valid", "centred", "scale", "symmetric", "covariance", "shape",
          "logratio", "integer")
SHAPE_BINS = 16         # bins of |x| of equal probability...
SHAPE_TAIL = 50         # ...the top one halved while each half expects this many
INTEGER_TAU = 14        # SAGA's support for D_{Z,sigma}: -ceil(14 sigma) <= x < ceil(14 sigma)...
INTEGER_POOL = 10       # ...its integers pooled from the left until each bucket expects this many
# alpha=: the stage's family-wise false-alarm rate, a third to each family
# (Bonferroni), each family's third split evenly among its checks
FAMILIES = (("centred", "scale", "symmetric", "covariance", "shape"), ("logratio",),
            ("integer",))
TWO_SIDED = frozenset({"scale", "symmetric", "logratio"})
# The constants of logratio_reference(), from mpmath at 40 digits:
_EULER = 0.57721566490153286        # Euler's constant
_ZETA2_0 = -2.0063564559085849      # zeta''(0) = gamma_1 + gamma^2/2 - pi^2/24 - log(2 pi)^2/2
_DF1 = -0.015224228529196635        # zeta'(-2)/2 = -zeta(3)/(8 pi^2)
_DF2 = 0.032881758093712598         # -zeta''(-2)/2


def _message(i):
    return b"pq-verify FN-DSA signature statistics " + i.to_bytes(4, "big")


def accumulator(logn):
    """What the tests need, summed as the signatures arrive."""
    n = 1 << logn
    return {"logn": logn, "count": 0, "invalid": 0, "first_invalid": None,
            "sums": [0] * (2 * n), "squares": 0, "positive": 0, "negative": 0,
            "largest_norm": 0, "r11": [0] * n, "r22": [0] * n, "r12": [0] * n,
            "abs1": _Counter(), "abs2": _Counter(), "signed": _Counter(),
            # pairs of nonzero neighbours, then the power sums 1..4 of their log|x/y|
            "logratio": [0, 0.0, 0.0, 0.0, 0.0]}


def _adj(x):
    """x(1/X) in Z[X]/(X^n + 1): its value at each root of X^n + 1 is the
    conjugate of x's there."""
    n = len(x)
    return [x[0]] + [-x[n - k] for k in range(1, n)]


def add(acc, s):
    """Count one valid signature's coefficients s = s1 || s2."""
    norm = sum(x * x for x in s)
    acc["count"] += 1
    acc["largest_norm"] = max(acc["largest_norm"], norm)
    acc["squares"] += norm
    sums = acc["sums"]
    for j, x in enumerate(s):
        sums[j] += x
    acc["positive"] += sum(1 for x in s if x > 0)
    acc["negative"] += sum(1 for x in s if x < 0)
    n = len(s) // 2
    s1, s2 = list(s[:n]), list(s[n:])
    acc["abs1"].update(map(abs, s1))
    acc["abs2"].update(map(abs, s2))
    acc["signed"].update(s)
    # log|x/y| for the neighbours (x, y) = (s[2i], s[2i + 1]), both nonzero;
    # n is even, so no pair straddles s1 and s2
    log = _math.log
    pairs, p1, p2, p3, p4 = 0, 0.0, 0.0, 0.0, 0.0
    for x, y in zip(s[0::2], s[1::2]):
        if x and y:
            r = log(abs(x)) - log(abs(y))
            r2 = r * r
            pairs += 1
            p1 += r
            p2 += r2
            p3 += r2 * r
            p4 += r2 * r2
    lr = acc["logratio"]
    lr[0] += pairs
    lr[1] += p1
    lr[2] += p2
    lr[3] += p3
    lr[4] += p4
    # s1 adj(s1), s2 adj(s2) and s1 adj(s2), exactly: at each root w of
    # X^n + 1 they are |s1(w)|^2, |s2(w)|^2 and s1(w) conj(s2(w)), the
    # covariance of (s1, s2) at that point of the FFT, summed
    from .fndsa_audit import _zmul
    a2 = _adj(s2)
    for key, prod in (("r11", _zmul(s1, _adj(s1))), ("r22", _zmul(s2, a2)),
                      ("r12", _zmul(s1, a2))):
        r = acc[key]
        for k, x in enumerate(prod):
            r[k] += x


def collect(v, pk, sk, count):
    """Ask the library for `count` signatures under (pk, sk); recompute s1
    for each, exactly; accumulate. The signatures are not kept."""
    from .fndsa_audit import _zmul
    logn, h = F.decode_public_key(pk)
    n, beta2 = 1 << logn, F.PARAMS[logn][2]
    acc = accumulator(logn)

    def invalid(i, why):
        acc["invalid"] += 1
        acc["first_invalid"] = acc["first_invalid"] or f"signature {i}: {why}"
    for i in range(count):
        msg = _message(i)
        try:
            sig = v.sign(sk, msg)
            if len(sig) < 2 + F.NONCE_LEN or sig[0] != 0x30 + logn:
                raise F.Reject("not a detached signature for this parameter set")
            nonce = sig[1:1 + F.NONCE_LEN]
            s2 = F._body(logn, sig[1 + F.NONCE_LEN:])
        except (RuntimeError, F.Reject) as exc:
            invalid(i, exc)
            continue
        c = F.hash_to_point(nonce, msg, n)
        s2h = _zmul(list(s2), h)
        s1 = [F._centre((ci - pi) % F.Q) for ci, pi in zip(c, s2h)]
        s = s1 + list(s2)
        norm = sum(x * x for x in s)
        if norm > beta2:
            invalid(i, f"norm^2 {norm} exceeds {beta2}")
            continue
        add(acc, s)
    return acc


def analyse(acc, asked, alpha=None):
    """[(check, ok, z, detail)] from collect()'s accumulators. `asked` is
    how many signatures were requested; `alpha`, if given, the family-wise
    false-alarm rate to hold the statistical checks to (see limits())."""
    lim = limits(alpha)
    logn = acc["logn"]
    sigma = SIGMA[logn]
    beta2 = F.PARAMS[logn][2]
    N, d = acc["count"], 2 * (1 << logn)
    out = [("valid", acc["invalid"] == 0, None,
            f"{N} of {asked} decode and lie within the norm bound"
            + (f", the largest at {acc['largest_norm'] / beta2:.3f} of it" if N else "")
            + (f"; first failure: {acc['first_invalid']}" if acc["invalid"] else ""))]
    if N < 2:
        for name in CHECKS[1:]:
            out.append((name, False, None, "too few valid signatures to test"))
        return out
    total = N * d
    var = acc["squares"] / total
    chi2 = sum(t * t for t in acc["sums"]) / (N * var)
    z_mean = (chi2 - d) / _math.sqrt(2 * d)
    out.append(("centred", z_mean <= lim["centred"], z_mean,
                f"the {d} coefficient means: chi-square {chi2:.1f} on {d} degrees of "
                f"freedom, z = {z_mean:+.2f} (a biased sampler shows as more)"))
    z_var = (var / sigma ** 2 - 1) / _math.sqrt(2 / total)
    out.append(("scale", abs(z_var) <= lim["scale"], z_var,
                f"variance {var / sigma ** 2:.4f} sigma^2 for sigma = {sigma:.2f}, "
                f"z = {z_var:+.2f}"))
    pos, neg = acc["positive"], acc["negative"]
    z_sign = (pos - neg) / _math.sqrt(pos + neg) if pos + neg else 0.0
    out.append(("symmetric", abs(z_sign) <= lim["symmetric"], z_sign,
                f"{pos:,} positive and {neg:,} negative coefficients, z = {z_sign:+.2f}"))
    q, mean, sd = covariance(acc)
    if q is None:
        out.append(("covariance", False, None,
                    "every signature is the same: nothing varies, so no covariance to test"))
    else:
        z_cov = (q - mean) / sd
        out.append(("covariance", z_cov <= lim["covariance"], z_cov,
                    f"the 2x2 covariance of (s1, s2) at the {d // 4} points of the FFT, "
                    f"against the variance times I: Q = {q:.1f}, {mean:.0f} +- {sd:.1f} for "
                    f"a spherical sampler, z = {z_cov:+.2f} (a covariance of the wrong "
                    f"shape shows as more)"))
    parts = shape(acc)
    if parts is None:
        out.append(("shape", False, None,
                    "every coefficient of s1 or of s2 is 0: no distribution to test"))
    else:
        chi2 = sum(p["chi2"] for p in parts)
        df = sum(p["df"] for p in parts)
        z_shape = wilson_hilferty(chi2, df)
        worst = max(parts, key=lambda p: p["worst"]["part"])
        w = worst["worst"]
        where = (f"|{worst['name']}| >= {w['lo']} ({w['lo'] / worst['sigma']:.2f} sigma)"
                 if w["hi"] is None else
                 f"{w['lo']} <= |{worst['name']}| < {w['hi']} ({w['lo'] / worst['sigma']:.2f} "
                 f"to {w['hi'] / worst['sigma']:.2f} sigma)")
        out.append(("shape", z_shape <= lim["shape"], z_shape,
                    "|s1| and |s2| against the discrete Gaussian of each one's own mean square, "
                    + ", ".join(f"{p['name']}: chi-square {p['chi2']:.1f} on {p['df']} degrees "
                                f"of freedom ({p['df'] + 1} bins)" for p in parts)
                    + f"; z = {z_shape:+.2f} (a distribution of the wrong shape shows as "
                    f"more); the bin furthest from it: {where}, {w['observed']:,} where "
                    f"{w['expected']:,.1f} were expected"))
    lr = logratio(acc)
    if lr is None:
        out.append(("logratio", False, None,
                    "fewer than two pairs of nonzero neighbours, or every pair the same "
                    "ratio: no log-ratio variance to test"))
    else:
        out.append(("logratio", abs(lr["z"]) <= lim["logratio"], lr["z"],
                    f"log|x/y| over the {lr['pairs']:,} pairs of nonzero neighbours "
                    f"(s[2i], s[2i+1]): variance {lr['variance']:.5f} +- {lr['se']:.5f} "
                    f"against {lr['reference']:.6f} for D_Z,sigma (its Mellin-zeta form), "
                    f"z = {lr['z']:+.2f} (mass moved to or from the small values shows "
                    f"here; zeros, signs and the scale do not)"))
    ic = integer(acc)
    w = ic["worst"]
    span = (f"x = {w['lo']}" if w["lo"] == w["hi"] else f"{w['lo']} <= x <= {w['hi']}")
    out.append(("integer", ic["z"] <= lim["integer"] and not ic["outliers"], ic["z"],
                f"the signed coefficients against D_Z,sigma for sigma = {sigma:.2f}: "
                f"chi-square {ic['chi2']:.1f} on {ic['df']} degrees of freedom "
                f"({ic['df'] + 1} buckets, SAGA's, each expecting at least {INTEGER_POOL}), "
                f"z = {ic['z']:+.2f} (a defect at a few integers, zero among them, shows as "
                f"more); the bucket furthest from it: {span}, {w['observed']:,} where "
                f"{w['expected']:,.1f} were expected"
                + (f"; {ic['outliers']:,} coefficients beyond SAGA's support of "
                   f"{INTEGER_TAU} sigma" if ic["outliers"] else "")))
    return out


def limits(alpha=None):
    """{check: the largest z it passes with}, |z| for the two-sided checks
    (TWO_SIDED), z for the others. With no alpha every check has THRESHOLD.
    With alpha, the family-wise false-alarm rate of the stage's statistical
    checks (procedure (vi) of the log-ratio paper, at alpha = 1e-3): a third
    to each of the three FAMILIES, by Bonferroni, each family's third shared
    evenly among its checks, a two-sided check's share split between its
    tails. Bonferroni needs no independence: the checks share their data,
    and the stage's rate is at most alpha whatever their dependence."""
    if alpha is None:
        return {name: THRESHOLD for name in CHECKS[1:]}
    if not 0 < alpha < 1:
        raise ValueError(f"alpha must lie strictly between 0 and 1, not {alpha!r}")
    normal = _NormalDist()
    out = {}
    for family in FAMILIES:
        for name in family:
            share = alpha / len(FAMILIES) / len(family)
            # -inv_cdf(tail), not inv_cdf(1 - tail): 1 - tail rounds to 1 below 1e-16
            out[name] = -normal.inv_cdf(share / 2 if name in TWO_SIDED else share)
    return out


def logratio_reference(sigma):
    """Var[log|x/y|] for x and y independent from D_{Z,sigma} conditioned on
    x, y != 0: 2 [F2/F0 - (F1/F0)^2], F_j = sum over m >= 1 of
    (log m)^j exp(-m^2 / (2 sigma^2)). This is the second-order Mellin-zeta
    form of Maino, "Harmonic-Sum Mellin Asymptotics for Logarithmic
    Variances of One- and Two-Dimensional Discrete Gaussians" (Theorem 2.1
    and Remark 2.2), each F_j to O(sigma^-4), so the variance to
    O(sigma^-5 log sigma): 1.2e-13 off the exact sum at FN-DSA-512's sigma
    and 1.1e-13 at FN-DSA-1024's, against a standard error near 5e-3 at
    1,000 signatures. It is an asymptotic formula: at sigma = 2 it is still
    within 1.2e-4, and no use for a base sampler's sigma near 1.3."""
    a = sigma * _math.sqrt(_math.pi / 2)
    log_2pi = _math.log(2 * _math.pi)
    # mu = (psi(1/2) + log(2 sigma^2)) / 2, with psi(1/2) = -gamma - 2 log 2
    mu = 0.5 * (-_EULER - 2 * _math.log(2) + _math.log(2 * sigma * sigma))
    s2 = sigma * sigma
    p0 = a - 0.5
    p1 = a * mu + 0.5 * log_2pi + _DF1 / s2
    p2 = a * (mu * mu + _math.pi ** 2 / 8) + _ZETA2_0 + _DF2 / s2
    return 2 * (p2 / p0 - (p1 / p0) ** 2)


def logratio(acc):
    """The log-ratio gate: the sample variance V of log|x/y| over the pairs
    of nonzero neighbours, against logratio_reference(sigma), as
    z = (V - V_sigma) / sqrt((m4 - V^2) / pairs), m4 the sample's fourth
    central moment. The ratio drops the scale and |.| the sign, and a pair
    with a zero is not counted, so a wrong sigma, a sign bias or extra zeros
    leave it alone; what moves it is mass taken from or given to the small
    values (and, more weakly, the far tail), where log|x| has the most
    leverage. None for fewer than two pairs or a sample of one ratio."""
    pairs, p1, p2, p3, p4 = acc["logratio"]
    if pairs < 2:
        return None
    m, e2, e3, e4 = p1 / pairs, p2 / pairs, p3 / pairs, p4 / pairs
    c2 = e2 - m * m
    c4 = e4 - 4 * m * e3 + 6 * m * m * e2 - 3 * m ** 4
    v = c2 * pairs / (pairs - 1)
    se2 = (c4 - v * v) / pairs
    if se2 <= 0:
        return None
    ref = logratio_reference(SIGMA[acc["logn"]])
    se = _math.sqrt(se2)
    return {"pairs": pairs, "variance": v, "se": se, "reference": ref, "z": (v - ref) / se}


def integer_buckets(sigma, total):
    """(starts, probabilities): the buckets of SAGA's chi-square
    (UnivariateSamples) for `total` draws from D_{Z,sigma}, on its support
    -ceil(14 sigma) <= x < ceil(14 sigma). From the left, each integer joins
    the next until the bucket expects INTEGER_POOL draws; the last bucket,
    however small, joins the one before it. starts[i] is bucket i's least
    integer; integer() counts anything below starts[0] in bucket 0 and
    anything past the support in the last."""
    top = _math.ceil(INTEGER_TAU * sigma)
    w = [_math.exp(-k * k / (2 * sigma * sigma)) for k in range(-top, top)]
    mass = _math.fsum(w)
    least = INTEGER_POOL / total
    starts, probs = [], []
    start, cur = None, 0.0
    for i, x in enumerate(w):
        if start is None:
            start = i - top
        cur += x / mass
        if cur >= least and i < len(w) - 1:
            starts.append(start)
            probs.append(cur)
            start, cur = None, 0.0
    if starts:
        probs[-1] += cur
    else:
        starts, probs = [-top], [cur]
    return starts, probs


def integer(acc):
    """Pearson's chi-square of the signed coefficients, s1 and s2 together,
    against D_{Z,sigma} at the parameter set's own sigma (not fitted), in
    SAGA's buckets (integer_buckets()): {chi2, df, z (Wilson and Hilferty's
    normal score), worst bucket, outliers (coefficients past SAGA's support,
    which fail the check whatever the chi-square)}."""
    sigma = SIGMA[acc["logn"]]
    hist = acc["signed"]
    total = sum(hist.values())
    top = _math.ceil(INTEGER_TAU * sigma)
    starts, probs = integer_buckets(sigma, total)
    observed = [0] * len(probs)
    outliers = 0
    for k, c in hist.items():
        if not -top <= k < top:
            outliers += c
        observed[max(_bisect.bisect_right(starts, k) - 1, 0)] += c
    chi2, worst = 0.0, None
    for i, (o, p) in enumerate(zip(observed, probs)):
        e = total * p
        part = (o - e) ** 2 / e
        chi2 += part
        if worst is None or part > worst["part"]:
            worst = {"part": part, "observed": o, "expected": e, "lo": starts[i],
                     "hi": starts[i + 1] - 1 if i + 1 < len(starts) else top - 1}
    df = max(len(probs) - 1, 1)
    return {"chi2": chi2, "df": df, "z": wilson_hilferty(chi2, df), "worst": worst,
            "outliers": outliers}


def wilson_hilferty(chi2, df):
    """The normal score of a chi-square on df degrees of freedom (Wilson and
    Hilferty's cube root). At the chi-square's exact 6-standard-deviation
    point it gives 5.94 to 5.96 for df from 40 to 64, the range the shape
    test meets (100 to 100,000 signatures): it errs towards passing."""
    a = 2 / (9 * df)
    return ((chi2 / df) ** (1 / 3) - (1 - a)) / _math.sqrt(a)


def _folded(sigma, amax):
    """P(|x| = k), k = 0..amax, x drawn from the discrete Gaussian D_{Z,sigma}
    (weight exp(-x^2 / (2 sigma^2)) at each integer). amax = 14 sigma leaves
    out less than e^-98 of the mass."""
    w = [_math.exp(-k * k / (2 * sigma * sigma)) for k in range(amax + 1)]
    w = [w[0]] + [2 * x for x in w[1:]]
    total = _math.fsum(w)
    return [x / total for x in w]


def shape_bins(sigma, total):
    """(edges, probabilities): the bins of |x| for `total` draws, bin i
    holding edges[i-1] <= |x| < edges[i] (from 0; the last bin has no top),
    and each one's probability under D_{Z,sigma}. SHAPE_BINS bins of equal
    probability as near as the integers allow; then the top one is halved,
    and its upper half halved again, as long as each half would expect
    SHAPE_TAIL draws (less a fraction of one draw where an edge rounds to
    an integer), so that the far tail, which a signer that redraws on some
    bound cuts away, has bins of its own."""
    amax = int(14 * sigma) + 2
    p = _folded(sigma, amax)
    halvings = 0
    while total / (SHAPE_BINS * 2 ** (halvings + 1)) >= SHAPE_TAIL:
        halvings += 1
    bounds = ([b / SHAPE_BINS for b in range(1, SHAPE_BINS)]
              + [1 - 1 / (SHAPE_BINS * 2 ** j) for j in range(1, halvings + 1)])
    edges, cum, k = [], 0.0, 0
    for u in bounds:                    # the least k with P(|x| < k) >= u
        while k <= amax and cum < u:
            cum += p[k]
            k += 1
        if k <= amax and (not edges or k > edges[-1]):
            edges.append(k)
    probs = [0.0] * (len(edges) + 1)
    for k, x in enumerate(p):
        probs[_bisect.bisect_right(edges, k)] += x
    return edges, probs


def shape(acc):
    """For s1 and s2 apart: Pearson's chi-square of the histogram of |x|
    against D_{Z,sigma_hat}, sigma_hat^2 that component's own mean square
    (the maximum-likelihood fit). The fit takes the scale out, so this
    tests the shape alone; |x| takes the sign out, which the symmetry test
    has. Each component's chi-square is counted on (bins - 1) degrees of
    freedom: with sigma fitted from the raw coefficients its law lies
    between the chi-squares on (bins - 2) and (bins - 1) (Chernoff and
    Lehmann, 1954), so the larger is the conservative choice. None when a
    component is all zero."""
    parts = []
    for name, hist in (("s1", acc["abs1"]), ("s2", acc["abs2"])):
        total = sum(hist.values())
        square = sum(k * k * c for k, c in hist.items())
        if not square:
            return None
        sigma = _math.sqrt(square / total)
        edges, probs = shape_bins(sigma, total)
        observed = [0] * len(probs)
        for k, c in hist.items():
            observed[_bisect.bisect_right(edges, k)] += c
        chi2, worst = 0.0, None
        for i, (o, p) in enumerate(zip(observed, probs)):
            e = total * p
            part = (o - e) ** 2 / e
            chi2 += part
            if worst is None or part > worst["part"]:
                worst = {"part": part, "observed": o, "expected": e,
                         "lo": edges[i - 1] if i else 0,
                         "hi": edges[i] if i < len(edges) else None}
        parts.append({"name": name, "chi2": chi2, "df": len(probs) - 1, "sigma": sigma,
                      "worst": worst})
    return parts


def covariance(acc):
    """(Q, its mean, its standard deviation for a spherical sampler).

    At each of the n/2 points w_j = exp(i pi (2j + 1) / n) of the FFT (the
    other n/2 are their conjugates), W_j is the centred 2x2 scatter matrix of
    (s1(w_j), s2(w_j)) over the N signatures, from exact integer sums:
    r11(w) - |S1(w)|^2 / N and so on, S the sum of the signatures. C_j =
    W_j / ((N - 1) n v), v the pooled centred variance, so that the C_j's
    traces average exactly 2: the scale is the scale test's to judge, and the
    centre the centring test's. A spherical sampler gives I at every point;
    Q = (N - 1) sum_j |C_j - I|_F^2. For spherical Gaussian vectors each W_j
    is a complex Wishart matrix on N - 1 degrees of freedom, so each point
    adds 4 on average with variance 8 + 36 / (N - 1), and the normalisation
    takes one from the total."""
    n, N = 1 << acc["logn"], acc["count"]
    sums = acc["sums"]
    centred = acc["squares"] - sum(t * t for t in sums) / N
    sd = _math.sqrt(n / 2 * (8 + 36 / (N - 1)))
    if centred <= 0:
        return None, 2 * n - 1, sd
    scale = centred / 2                 # (N - 1) n v, v = centred / ((N - 1) 2n)
    r11, r22, r12 = acc["r11"], acc["r22"], acc["r12"]
    m1s, m2s = sums[:n], sums[n:]
    q = 0.0
    for j in range(n // 2):
        w = _cmath.exp(1j * _math.pi * (2 * j + 1) / n)
        p, e11, e22, e12, m1, m2 = 1 + 0j, 0j, 0j, 0j, 0j, 0j
        for k in range(n):
            e11 += r11[k] * p
            e22 += r22[k] * p
            e12 += r12[k] * p
            m1 += m1s[k] * p
            m2 += m2s[k] * p
            p *= w
        d1 = (e11.real - abs(m1) ** 2 / N) / scale
        d2 = (e22.real - abs(m2) ** 2 / N) / scale
        o = (e12 - m1 * m2.conjugate() / N) / scale
        q += (N - 1) * ((d1 - 1) ** 2 + (d2 - 1) ** 2 + 2 * abs(o) ** 2)
    return q, 2 * n - 1, sd


def run(v, tally, signatures=SIGNATURES, alpha=None):
    """Record the stage 'sampler' in `tally`; returns what the report needs.
    alpha: hold the checks to a family-wise false-alarm rate (limits())
    instead of THRESHOLD each."""
    lim = limits(alpha)
    info = {"signatures_asked": signatures, "signatures": 0, "threshold": THRESHOLD,
            "alpha": alpha, "checks": {}}
    if not signatures:
        tally.not_applicable("sampler", len(CHECKS), "not asked (--fndsa-signatures 0)")
        return info
    if not (v.has("keypair") and v.has("sign")):
        tally.not_applicable("sampler", len(CHECKS), "no keypair and signing entry points")
        return info
    try:
        pk, sk = v.keypair()
        F.decode_public_key(pk)
    except (RuntimeError, F.Reject) as exc:
        for name in CHECKS:
            tally.rec("sampler", False, f"{name}: no key to sign with", str(exc))
        return info
    acc = collect(v, pk, sk, signatures)
    info["signatures"] = acc["count"]
    for name, ok, z, detail in analyse(acc, signatures, alpha):
        info["checks"][name] = {"ok": ok, "z": z, "limit": lim.get(name), "detail": detail}
        tally.rec("sampler", ok, f"{name}: {signatures} signatures under one key",
                  "" if ok else detail)
    return info
