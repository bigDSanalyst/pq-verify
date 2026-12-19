"""The sampler stage's log-ratio and integer gates (pq_verify.fndsa_stats).

The log-ratio gate holds the variance of log|x/y|, over neighbouring nonzero
signature coefficients, to its exact value under D_{Z,sigma}, taken from the
second-order Mellin-zeta form; the integer gate is SAGA's pooled chi-square of
the signed coefficients. As for the stage's other checks (test_pqverify.py),
synthetic coefficients drive the statistics: no stand-in can sign. Each
planted sampler below is one that only a new gate sees.
"""
import math
import random

import pytest

from pq_verify import fndsa_stats as St


def _exact_logratio(sigma):
    """2 [F2/F0 - (F1/F0)^2] summed directly, F_j = sum_m (log m)^j
    exp(-m^2 / (2 sigma^2)) over m >= 1 (to 15 sigma, past which the terms are
    below e^-112 of the largest)."""
    terms = [(math.log(m), math.exp(-m * m / (2 * sigma * sigma)))
             for m in range(1, int(15 * sigma) + 2)]
    f0 = math.fsum(w for _l, w in terms)
    f1 = math.fsum(lg * w for lg, w in terms)
    f2 = math.fsum(lg * lg * w for lg, w in terms)
    return 2 * (f2 / f0 - (f1 / f0) ** 2)


def _saga_buckets(sigma, total):
    """SAGA's own merging (UnivariateSamples.chisquare in PQShield/SAGA's
    saga.py), transcribed loop for loop and run on the probabilities alone:
    the reference integer_buckets() must reproduce."""
    top = math.ceil(St.INTEGER_TAU * sigma)
    keys = list(range(-top, top))
    w = [math.exp(-k * k / (2 * sigma * sigma)) for k in keys]
    s = math.fsum(w)
    exp = [x / s for x in w]
    starts = list(keys)
    z = 0
    while True:
        if z >= len(exp) - 1:
            break
        while z < len(exp) - 1 and exp[z] < St.INTEGER_POOL / total:
            exp[z + 1] += exp[z]
            starts[z + 1] = starts[z]
            exp.pop(z)
            starts.pop(z)
        z += 1
    exp[-2] += exp[-1]
    exp.pop(-1)
    starts.pop(-1)
    return starts, exp


def _rows(seed, count, redraw=None, zero=0.0, scale=1.0, flip=0.0, logn=9):
    """`count` signatures of 2n coefficients, each round(N(0, sigma)), whose
    law differs from D_{Z,sigma} by a few parts in 10^6 at these sigmas (its
    log-ratio variance by 2e-7, against a standard error of 5.5e-3 at 1,000
    signatures). redraw(x): the
    probability that a sampler throws x away and draws again; zero: the
    probability that it returns 0 instead of its draw; flip: the probability
    that it makes a negative draw positive."""
    rng = random.Random(seed)
    sigma = St.SIGMA[logn] * scale
    rows = []
    for _ in range(count):
        s = []
        while len(s) < 2 << logn:
            x = round(rng.gauss(0, sigma))
            if redraw and rng.random() < redraw(x):
                continue
            if zero and rng.random() < zero:
                x = 0
            if flip and x < 0 and rng.random() < flip:
                x = -x
            s.append(x)
        rows.append(s)
    return rows


def _checks(rows, alpha=None, logn=9):
    acc = St.accumulator(logn)
    for s in rows:
        St.add(acc, s)
    return {name: (ok, z, detail) for name, ok, z, detail in St.analyse(acc, len(rows), alpha)}


def _small(rho):
    """A sampler that draws again, with probability rho, whenever it draws
    1 <= |x| <= 3: the mass there falls by the factor 1 - rho, renormalised."""
    return lambda x: rho if 1 <= abs(x) <= 3 else 0.0


OLD = ("valid", "centred", "scale", "symmetric", "covariance", "shape")


def test_logratio_reference_is_the_exact_sum_to_second_order():
    """The second-order Mellin-zeta form against the direct sum: within
    5e-13 at both of FN-DSA's sigmas (Table 1 of the log-ratio paper: the
    errors are 1.2e-13 and 1.1e-13), O(sigma^-5 log sigma) between, and an
    asymptotic formula at a base sampler's sigma (1.1e-4 off at sigma 2)."""
    for logn, table in ((9, 2.277494041), (10, 2.279543766)):
        sigma = St.SIGMA[logn]
        ref = St.logratio_reference(sigma)
        assert abs(ref - _exact_logratio(sigma)) < 5e-13, logn
        assert abs(ref - table) < 1e-9, logn
    err50 = abs(St.logratio_reference(50.0) - _exact_logratio(50.0))
    assert 1e-11 < err50 < 1e-10
    err2 = abs(St.logratio_reference(2.0) - _exact_logratio(2.0))
    assert 1e-4 < err2 < 2e-4
    # the continuum's pi^2 / 4 is approached from below, like (log sigma)^2 / sigma
    assert St.logratio_reference(St.SIGMA[9]) < St.logratio_reference(St.SIGMA[10]) < math.pi ** 2 / 4


def test_integer_buckets_are_sagas():
    """SAGA's buckets, transcribed: 1,171 for FN-DSA-512 at 1,000 signatures
    (the log-ratio paper's procedure (i)), 1,253 for FN-DSA-1024; every
    bucket expects at least INTEGER_POOL draws, the probabilities sum to 1,
    and the first bucket starts at SAGA's -ceil(14 sigma)."""
    for logn, total, count in ((9, 1_024_000, 1171), (10, 2_048_000, 1253)):
        starts, probs = St.integer_buckets(St.SIGMA[logn], total)
        assert len(probs) == count == len(starts)
        assert starts[0] == -math.ceil(14 * St.SIGMA[logn])
        assert all(a < b for a, b in zip(starts, starts[1:]))
        assert abs(math.fsum(probs) - 1) < 1e-12
        assert min(probs) * total >= St.INTEGER_POOL
    for total in (102_400, 1_024_000):
        starts, probs = St.integer_buckets(St.SIGMA[9], total)
        ref_starts, ref_probs = _saga_buckets(St.SIGMA[9], total)
        assert starts == ref_starts
        assert max(abs(a - b) for a, b in zip(probs, ref_probs)) < 1e-15
    starts, probs = St.integer_buckets(St.SIGMA[9], 5)      # too few to pool: one bucket
    assert len(probs) == 1 and abs(probs[0] - 1) < 1e-12


def test_family_wise_limits():
    """No alpha: every check at THRESHOLD. alpha: a third to each family,
    the first third shared by its five checks, a two-sided check's share
    halved between its tails; the shares add up to alpha."""
    assert St.limits() == {name: St.THRESHOLD for name in St.CHECKS[1:]}
    from statistics import NormalDist
    tail = NormalDist().cdf
    for alpha in (1e-2, 1e-3, 3e-8):
        lim = St.limits(alpha)
        assert set(lim) == set(St.CHECKS[1:])
        spent = sum((2 if name in St.TWO_SIDED else 1) * (1 - tail(z)) for name, z in lim.items())
        assert abs(spent - alpha) < 1e-6 * alpha, alpha
    lim = St.limits(1e-3)
    want = {"centred": 3.820, "covariance": 3.820, "shape": 3.820, "scale": 3.988,
            "symmetric": 3.988, "logratio": 3.588, "integer": 3.403}
    assert all(abs(lim[k] - v) < 5e-4 for k, v in want.items()), lim
    for bad in (0, 1, -1e-3, 1.5):
        with pytest.raises(ValueError):
            St.limits(bad)


def test_new_gates_pass_an_exact_gaussian():
    """1,000 signatures of FN-DSA-512 from an exact sampler: every check
    passes, at THRESHOLD and at a family-wise alpha of 1e-3, the new gates
    well inside either; the log-ratio is taken over about 509,500 pairs, the
    integer chi-square over SAGA's 1,171 buckets."""
    rows = _rows(2026, 1000)
    for alpha in (None, 1e-3):
        res = _checks(rows, alpha)
        assert set(res) == set(St.CHECKS)
        assert all(ok for ok, _z, _d in res.values()), {k: v[:2] for k, v in res.items()}
    assert abs(res["logratio"][1]) < 4 and abs(res["integer"][1]) < 4
    assert "pairs of nonzero neighbours" in res["logratio"][2]
    assert "1171 buckets, SAGA's" in res["integer"][2]
    pairs = int(res["logratio"][2].split("over the ")[1].split(" pairs")[0].replace(",", ""))
    assert abs(pairs - 1000 * 512 * (1 - 1 / (math.sqrt(2 * math.pi) * St.SIGMA[9])) ** 2) < 2000


def test_logratio_gate_catches_a_small_integer_deficit_the_old_checks_miss():
    """A sampler that draws again 12% of the time when |x| <= 3: the
    log-ratio variance falls by 0.05, about 9 standard errors at 1,000
    signatures, because log|x| has its largest leverage at the smallest
    values. Centring, scale, symmetry, covariance and shape all pass (the
    shape test's first equal-probability bin pools |x| <= 3 with the next
    ten integers), and the integer chi-square, its z near 4, passes its
    limit too. The negative control for the log-ratio gate."""
    res = _checks(_rows(17, 1000, redraw=_small(0.12)))
    assert not res["logratio"][0] and res["logratio"][1] < -St.THRESHOLD, res["logratio"]
    assert all(res[k][0] for k in OLD), {k: res[k][:2] for k in res}


def test_integer_gate_catches_extra_zeros_the_logratio_gate_cannot_see():
    """A sampler that returns 0 instead of its draw 0.12% of the time: the
    integer chi-square fails (its z near 11 at 1,000 signatures), every
    other check passes, and the log-ratio gate, which counts no pair with a
    zero, cannot see it at any size: the nonzero coefficients keep their
    law. The negative control for the integer gate."""
    res = _checks(_rows(18, 1000, zero=0.0012))
    assert not res["integer"][0] and res["integer"][1] > St.THRESHOLD, res["integer"]
    assert "x = 0," in res["integer"][2]            # the bucket furthest off is 0's own
    assert all(res[k][0] for k in OLD + ("logratio",)), {k: res[k][:2] for k in res}
    assert abs(res["logratio"][1]) < 4


def test_logratio_gate_ignores_the_scale_and_the_sign():
    """A sigma 3% low fails the scale test (and SAGA's chi-square, which
    holds the coefficients to the parameter set's sigma), a sign bias the
    symmetry test; the log-ratio, scale-free and of |x|, sees neither."""
    res = _checks(_rows(19, 400, scale=0.97))
    assert not res["scale"][0] and not res["integer"][0]
    assert res["logratio"][0] and abs(res["logratio"][1]) < 4, res["logratio"]
    res = _checks(_rows(20, 400, flip=0.1))
    assert not res["symmetric"][0] and not res["integer"][0]
    assert res["logratio"][0] and abs(res["logratio"][1]) < 4, res["logratio"]


def test_family_wise_alpha_holds_each_check_to_its_own_limit():
    """alpha changes the limits, not the statistics: on the same signatures
    every check's z is the same, and each passes exactly when it lies within
    its limit (|z| for the two-sided checks). The sampler draws again 7.5% of
    the time when |x| <= 3, which puts the log-ratio's z near -5.8 at 1,000
    signatures (77 times the fraction, in standard errors): inside
    THRESHOLD, outside the 3.59 that alpha = 1e-3 gives the gate."""
    rows = _rows(21, 1000, redraw=_small(0.075))
    native, fw = _checks(rows), _checks(rows, 1e-3)
    for res, lim in ((native, St.limits()), (fw, St.limits(1e-3))):
        for name in St.CHECKS[1:]:
            ok, z, _d = res[name]
            assert z == native[name][1]
            within = abs(z) <= lim[name] if name in St.TWO_SIDED else z <= lim[name]
            assert ok == within, (name, z, lim[name])
    assert -9 < native["logratio"][1] < -3, native["logratio"]


def test_logratio_and_integer_need_data():
    """Fewer than two valid signatures: both gates fail as too few, like the
    stage's other checks. Coefficients that are all +-1 give every pair the
    ratio 1: no variance to test, a failure, not a division by zero; the
    integer gate fails them on its own terms."""
    res = _checks(_rows(22, 1))
    assert all(not res[k][0] and "too few" in res[k][2] for k in ("logratio", "integer"))
    res = _checks([[1, -1] * 512, [-1, 1] * 512])
    assert not res["logratio"][0] and res["logratio"][1] is None
    assert "every pair the same ratio" in res["logratio"][2]
    assert not res["integer"][0] and res["integer"][1] > 100
