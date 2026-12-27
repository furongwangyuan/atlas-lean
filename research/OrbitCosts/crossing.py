"""Compare radical enclosures with the exact sign polynomial at rational ratios."""

from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def sqrt_bounds(q, decimal_places=45):
    """Outward bounds without any floating-point conversions."""
    q = F(q)
    assert q >= 0
    d = 10**decimal_places
    i = isqrt(q.numerator*d*d // q.denominator)
    lo = F(i, d)
    hi = lo if lo*lo == q else F(i+1, d)
    assert 0 <= lo <= hi and lo*lo <= q <= hi*hi
    return lo, hi


def direct(r):
    """Enclose the two original costs and their signed difference."""
    assert isinstance(r, F) and r > 1
    h1, h2 = sqrt_bounds(2*r/(1+r))
    u1, u2 = sqrt_bounds(1/r)
    v1, v2 = sqrt_bounds(2)
    # Both impulses in the original two-impulse sum.
    c1, c2 = h1-1+u1-h2/r, h2-1+u2-h1/r
    b1, b2 = (v1-1)*(1+u1), (v2-1)*(1+u2)
    assert 0 < c1 <= c2 and 0 < b1 <= b2
    return c1-b2, c2-b1


def polynomial(r):
    """Enclose the unshifted sextic using s^2 = r once."""
    s1, s2 = sqrt_bounds(r)
    # s^6 - 2*s^5 - 5*s^4 - s^2 + 2*s + 1
    base = r**3 - 5*r**2 - r + 1
    return base+2*(1-r**2)*s2, base+2*(1-r**2)*s1


def sign(pair):
    lo, hi = pair
    assert lo <= hi and (lo > 0 or hi < 0), "Increase precision."
    return 1 if lo > 0 else -1


def locate(f):
    lo, hi = F(11), F(12)
    assert sign(f(lo)) < 0 < sign(f(hi))
    for _ in range(100):
        mid = (lo+hi)/2
        if sign(f(mid)) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


if __name__ == "__main__":
    left, right = locate(direct)
    assert (left, right) == locate(polynomial)
    assert F("11.9387654726458707") < left < right < F("11.9387654726458708")
    assert right-left == F(1, 2**100)
    tests = {1+F(i,17) for i in range(1, 512)}
    for k in range(1, 29):
        eps = F(1, 10**k)
        tests.update((1+eps, 1/eps, left-eps, right+eps))
    for r in sorted(tests):
        assert r <= left or right <= r
        assert sign(direct(r)) == sign(polynomial(r)) == (-1 if r <= left else 1)
    print("Two 100-step bisections give the same rational bracket.")
    print(left, "< R <", right)
    print(len(tests), "agreements between the original radicals and the sextic.")
