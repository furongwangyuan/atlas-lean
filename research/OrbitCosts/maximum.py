"""Exact rational checks for the peak of a dimensionless endpoint value function."""

from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def cubic(r):
    return r**3 - 15*r**2 - 9*r - 1


def root_bracket(steps=168):
    """Bisect the cubic with a strict sign change at rational endpoints."""
    a, b = Q(1), Q(16)
    assert cubic(a) < 0 < cubic(b)
    for _ in range(steps):
        r = (a + b)/2
        if cubic(r) < 0:
            a = r
        else:
            b = r
    assert cubic(a) < 0 < cubic(b)
    return a, b


def sqrt_bracket(q, places=64):
    """Lower and upper rational bounds from integer square roots."""
    assert q >= 0
    unit = 10**places
    j = isqrt(q.numerator * unit**2 // q.denominator)
    lo, hi = Q(j, unit), Q(j + 1, unit)
    assert lo**2 <= q < hi**2
    return lo, lo if lo**2 == q else hi


def cost_bracket(a, b):
    """Enclose both radicals directly on [a,b], without using stationarity."""
    a, b = Q(a), Q(b)
    assert 1 <= a <= b
    # Both (1 - 1/r) and the first square root increase. The other root decreases.
    h_lo = sqrt_bracket(2*a/(1+a))[0]
    h_hi = sqrt_bracket(2*b/(1+b))[1]
    g_lo = sqrt_bracket(1/b)[0]
    g_hi = sqrt_bracket(1/a)[1]
    return (1-1/a)*h_lo + g_lo - 1, (1-1/b)*h_hi + g_hi - 1


def rate_bracket(r):
    """Enclose the derivative numerator before conjugation and divide."""
    r = Q(r)
    h_lo, h_hi = sqrt_bracket(2*r/(1+r))
    g_lo, g_hi = sqrt_bracket(1/r)
    d = 2*r*r*(1+r)
    return ((3*r+1)*h_lo-r*(1+r)*g_hi)/d, ((3*r+1)*h_hi-r*(1+r)*g_lo)/d


def outward(lo, hi, places):
    unit = 10**places
    return Q(lo*unit // 1, unit), Q(-(-hi*unit // 1), unit)


def decimal(q, places):
    n = q * 10**places
    assert n.denominator == 1
    a,b = divmod(abs(n.numerator), 10**places)
    return ("-" if n < 0 else "") + f"{a}.{b:0{places}d}"


def check():
    lo, hi = root_bracket()
    a,b = outward(lo, hi, 18)
    assert (a,b) == (Q("15.581718738763179213"), Q("15.581718738763179214"))
    assert a < lo < hi < b and cubic(a) < 0 < cubic(b)
    cl,ch = cost_bracket(a,b)
    x,y = outward(cl, ch, 17)
    assert (x,y) == (Q("0.53625830557040920"), Q("0.53625830557040921"))
    assert x < cl < ch < y
    # Independent rational check of the stationary squared-value bounds.
    assert (1+x)**2 < a*(a+3)**2/(3*b+1)**2
    assert b*(b+3)**2/(3*a+1)**2 < (1+y)**2
    assert cost_bracket(Q(1),Q(1)) == (0,0)
    assert rate_bracket(Q(1)) == (Q(1,2), Q(1,2))
    print(f"{decimal(a,18)} < peak ratio < {decimal(b,18)}")
    print(f"{decimal(x,17)} < peak cost < {decimal(y,17)}")

    # Central differences are additional sample checks, independent of the sign proof.
    grid = {Q(j,16) for j in range(17, 513)} | {a,b,Q(100),Q(10000)}
    h = Q(1,10**14)
    tolerance = Q(1,10**24)
    for r in sorted(grid):
        low, high = rate_bracket(r)
        assert (low > 0) == (cubic(r) < 0)
        assert (high < 0) == (cubic(r) > 0)
        left = cost_bracket(r-h,r-h)
        right = cost_bracket(r+h,r+h)
        dl = (right[0] - left[1]) / (2*h)
        dh = (right[1] - left[0]) / (2*h)
        assert high - dl < tolerance and dh - low < tolerance
    print(len(grid), "exact rational derivative-sign and central-difference checks passed")


if __name__ == "__main__":
    check()
