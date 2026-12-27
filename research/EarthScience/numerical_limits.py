"""Numerical checks for QuantileGrid.md using only the Python standard library.

Run as python3 -IB numerical_limits.py. The tangent checks use exact fractions.
The continuous-band comparisons use floating-point cumulative distributions
and independently integrated densities.
"""

from fractions import Fraction as F
from itertools import product
from math import erfc, exp, fsum, inf, isclose, log, pi, sqrt


def check_pointwise():
    # Rational exponents in half-steps, with t a perfect square.
    # Normalize b=1. Test D_b(t), retaining the sharper factor (1-t)^2.
    count = 0
    for p2, r2, j in product(range(2, 17), range(4, 19), range(17)):
        p, r, s = F(p2, 2), F(r2, 2), F(j, 16)
        defect = s**r2 - 1 - (r/p) * (s**p2 - 1)
        assert abs(defect) <= r*abs(r-p)*(1-s*s)**2/2
        assert (r-p)*defect >= 0
        assert (defect == 0) == (j == 16 or p == r)
        if p == 1 and r == 2:
            assert defect == (1-s*s)**2
        count += 1
    print("Exact tangent checks", count)


def band(S, B, t):
    return exp(-2*S*t/(1+sqrt(1+4*t*S/(pi*B))))


def normalized_tails(S, B, t, power):
    # Normalized lower and upper tails of k^(power-3/2) exp(-A/k-C*k).
    # power=0 uses the Malkmus weight times exp(-t*k).
    # power=1 uses the cube root of the transmitted density.
    a = sqrt(pi*B*S/4)
    c = sqrt(pi*B/(4*S)+t)
    if power == 1:
        a, c = a/sqrt(3), c/sqrt(3)
    m = exp(4*a*c)

    def tails(k):
        if k == inf:
            return 1.0, 0.0
        if k == 0:
            return 0.0, 1.0
        d = sqrt(k)
        y, z = a/d-c*d, a/d+c*d
        correction = (-1 if power else 1)*m*erfc(z)
        return (erfc(y)+correction)/2, (erfc(-y)-correction)/2

    return tails


def masses(S, B, t, cuts):
    tails = normalized_tails(S, B, t, 0)
    points = [tails(k) for k in cuts]
    total = band(S, B, t)
    result = []
    for (l1, u1), (l2, u2) in zip(points, points[1:]):
        value = l2-l1 if l2 <= 0.5 else u1-u2
        assert value >= -1e-14
        result.append(total * max(0.0, value))
    assert isclose(fsum(result), total, rel_tol=2e-13)
    return result


def error(S, B, u, v, cuts):
    g, h, true = [masses(S, B, t, cuts) for t in (0.0, u, v)]
    gaps, predicted = [], []
    for mass, fit, at_v in zip(g, h, true):
        estimate = mass*(fit/mass)**(v/u) if mass > 0 else 0.0
        assert 0 <= estimate <= mass+1e-13
        gap = at_v-estimate
        assert gap*(v-u) >= -1e-12
        predicted.append(estimate)
        gaps.append(gap)
    assert abs((band(S, B, v)-fsum(predicted)) - fsum(gaps)) < 5e-13
    return abs(fsum(gaps))


def quantiles(S, B, v, n):
    # Equal mass for the normalized cube root, via bisection on k/(1+k).
    tails = normalized_tails(S, B, v, 1)
    result = [0.0]
    for j in range(1, n):
        lo, hi = 0.0, 1.0
        for _ in range(53):
            t = (lo+hi)/2
            if tails(t/(1-t))[0] < j/n:
                lo = t
            else:
                hi = t
        result.append(lo/(1-lo))
    result.append(inf)
    assert all(a < b for a, b in zip(result, result[1:]))
    assert max(abs(tails(k)[0] - j/n) for j, k in enumerate(result)) < 3e-13
    return result


def uniform(w, n):
    return [-log(1-j/n)/w for j in range(n)] + [inf]


def raw_integral(S, B, t, exponent, stop=inf):
    # Direct Simpson check in log k, independent of both erfc formulas.
    lo, hi = -40.0, min(log(stop), 20.0)
    n = 4096 if stop == inf else 16384

    def value(i):
        z = lo + (hi-lo)*i/n
        k = exp(z)
        raw = log(sqrt(B*S)/2) - 1.5*z + pi*B/4*(2 - S/k - k/S) - t*k
        weight = 1 if i in (0, n) else 4 if i % 2 else 2
        return weight*exp(z + exponent*raw)

    return fsum(value(i) for i in range(n+1)) * (hi-lo)/(3*n)


def check_direct(S, B, u, v, grid, optimum):
    integral = raw_integral(S, B, v, 1/3)
    assert isclose(v*abs(v-u)/24*integral**3, optimum, rel_tol=1e-12)
    for t in (0.0, u, v):
        assert isclose(raw_integral(S, B, t, 1), band(S, B, t), rel_tol=1e-12)
    for j in (1, 2, 3):
        cut = grid[j*((len(grid)-1)//4)]
        assert abs(raw_integral(S, B, v, 1/3, cut)/integral - j/4) < 2e-11
        assert abs(raw_integral(S, B, v, 1, cut)/band(S, B, v)-normalized_tails(S, B, v, 0)(cut)[0]) < 2e-11


def finite_grid():
    k = quantiles(1, 1, 2, 2)[1]
    q = error(1, 1, 1, 2, [0, k, inf])
    other = error(1, 1, 1, 2, [0, 1.05*k, inf])
    assert other < q
    print(f"Two-bin comparison for S=B=u=1, v=2, cut={k:.11g}, "
          f"quantile error={q:.11g}, error with cut multiplied by 1.05={other:.11g}")


def audit(S, B, u, v, w):
    p, r = u/w, v/w
    assert p >= 1 and r >= 2 and p != r
    a = r*abs(r-p)*band(S, B, v-2*w)/24
    d = 1+4*v*S/(pi*B)
    b = sqrt(3)*v*abs(v-u)*S*S*band(S, B, v)/(2*B*d**1.5)
    assert a >= b > 0
    print(f"S={S:g}, B={B:g}, u={u:g}, v={v:g}, w={w:g}, p={p:g}, r={r:g}")
    print(f"  constants uniform={a:.11g}, quantiles={b:.11g}")
    print("  n    n^2 uniform error    n^2 quantile error    ratios to predicted constants")
    top = 4096
    grid = quantiles(S, B, v, top)
    check_direct(S, B, u, v, grid, b)
    a0 = b0 = inf
    for n in (16, 64, 256, 1024, top):
        ca = error(S, B, u, v, uniform(w, n))
        cb = error(S, B, u, v, grid[::top//n])
        assert ca < a0 and cb < b0
        a0, b0 = ca, cb
        print(f"  {n:4d} {ca*n*n:19.11g} {cb*n*n:21.11g} {ca*n*n/a:12.7f} {cb*n*n/b:12.7f}")
    assert abs(cb*top*top/b - 1) < 0.015
    # At r=2 with a singular transformed density, convergence can be very slow.
    assert abs(ca*top*top/a - 1) < 0.02
    assert error(S, B, u, u, grid[::64]) < 1e-13


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_pointwise()
    finite_grid()
    for example in [
        (1, 1, 1, 2, 1),
        (1, 0.01, 10, 2.5, 1.25),
        (1, 0.01, 10, 2.5, 0.8),
        (1, 0.01, 10, 40, 10),
        (2, 0.4, 1.1, 0.72, 0.25),
        (0.3, 2, 1, 2.3, 0.75),
    ]:
        audit(*example)
    print("Direct log-k integration passed for six parameter sets, both cumulative laws and the constants")
