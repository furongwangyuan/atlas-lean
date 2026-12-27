"""Enclose errors for uniform and optimal-density quantile grids.

S=1, B=1/100 and u=10. Only the initial proposals use binary floating
point. Strict CDF inequalities certify the actual quantiles independently.
"""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import math
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import Box, PI, UNIT, enc, erfc, exp
from grid_example import band, log_ratio, partial


def propose(q, v):
    """Fast seed only. A poor seed can fail the bracket test below."""
    a = math.pi/1200
    b = a + v/3
    factor = math.exp(4*math.sqrt(a*b))

    def approx(k):
        y, z = math.sqrt(a/k), math.sqrt(b*k)
        return (math.erfc(y-z) - factor*math.erfc(y+z))/2

    lo, hi = 0., 1.
    while approx(hi) < float(q):
        hi *= 2
    for _ in range(60):
        mid = (lo+hi)/2
        if approx(mid) < float(q):
            lo = mid
        else:
            hi = mid
    return Q((lo+hi)/2)


@lru_cache(maxsize=None)
def params(v):
    a = PI/1200
    b = a + Q(v, 3)
    c = (a*b).sqrt()
    return a, b, c, exp(4*c)


def cdf(k, v):
    a, b, _, factor = params(v)
    s, t = (a/k).sqrt(), (b*k).sqrt()
    return (erfc(s-t) - factor*erfc(s+t))/2


def pdf(k, v):
    a, b, c, _ = params(v)
    return (b/(PI*k)).sqrt()*exp(2*c-a/k-b*k)


@lru_cache(maxsize=None)
def quantile(q, v):
    assert 0 < q < 1
    k = propose(q, v)
    for _ in range(2):
        step = (cdf(k, v)-q)/pdf(k, v)
        k -= Q(step.lo + step.hi, 2*UNIT)
    delta = Q(1, 10**25)
    lo, hi = k-delta, k+delta
    assert lo > 0 and cdf(lo, v) < enc(q) < cdf(hi, v)
    return Box(enc(lo).lo, enc(hi).hi)


def model(v, z):
    if v == 5:
        return z.sqrt()
    if v == 20:
        return z*z
    assert v == 40
    return z*z*z*z


@lru_cache(maxsize=None)
def integral_below(cut, t):
    # The primitive is increasing even when a direct interval evaluation
    # of the erfc difference would be too wide.
    lo = partial(Q(cut.lo, UNIT), t)
    hi = partial(Q(cut.hi, UNIT), t)
    return Box(lo.lo, hi.hi)


def error(v, cuts):
    g0 = h0 = frozen = prev = enc(0)
    for cut in [*cuts, None]:
        if cut is None:
            g, h = band(0), band(10)
        else:
            assert prev < cut
            prev = cut
            g, h = integral_below(cut, 0), integral_below(cut, 10)
        mass, transmitted = g-g0, h-h0
        assert enc(0) < transmitted < mass
        frozen = frozen + mass*model(v, transmitted/mass)
        g0, h0 = g, h
    gap = band(v)-frozen if v > 10 else frozen-band(v)
    assert enc(0) < gap
    return gap


def compare(n, v):
    w = min(Q(10), Q(v, 2))
    regular = [log_ratio(Q(n, n-i))/w for i in range(1, n)]
    design = [quantile(Q(i, n), v) for i in range(1, n)]
    baseline = error(v, regular)
    adapted = error(v, design)
    assert baseline < Q(v*abs(v-10), 2*n*n)/w**2
    reduction = 100 * (baseline-adapted)/baseline
    return baseline, adapted, reduction


def limits(v):
    w = min(Q(10), Q(v, 2))
    r = (1 + enc(400*v)/PI).sqrt()
    uniform = v*abs(v-10)*band(v-2*w)/(24*w*w)
    optimum = enc(3).sqrt()*(50*v*abs(v-10))*band(v)/(r*r*r)
    assert enc(0) < optimum < uniform
    return uniform, optimum


def main():
    print('S=1, B=1/100, u=10')
    for v in (5, 20, 40):
        unif, opt = limits(v)
        print('v', v, 'limiting uniform and optimal coefficients',
              unif.display(), opt.display())
        print('n | uniform error | quantile error | % reduction | n² quantile error')
        for n in (16, 32, 64, 100):
            base, design, percent = compare(n, v)
            print(n, base.display(), design.display(), percent.display(6),
                  (n*n*design).display(), sep=' | ')


if __name__ == '__main__':
    main()
