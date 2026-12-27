"""Exact sign tests and rational bisection for the scalar crossover problem."""

from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise SystemExit("Assertions are required.")


def sign(x):
    return (x > 0) - (x < 0)


def radical_sign(a, b, c):
    """Sign of a + sqrt(b) - sqrt(c), using only rational arithmetic."""
    assert b >= 0 and c >= 0
    if a < 0:
        return -radical_sign(-a, c, b)
    # Now a + sqrt(b) and sqrt(c) are nonnegative. Squaring reduces
    # the comparison to 2*a*sqrt(b) versus d.
    d = c - a*a - b
    return 1 if d < 0 else sign(4*a*a*b - d*d)


def squares(r, t):
    """Squares of the two nonnegative contributions before constant subtraction."""
    r,t = Q(r),Q(t)
    return (1-t)**2 * 2 / (1+t), 2/r * (1+r*t)


def difference_sign(r, t):
    """Compare the scalar cost at t against its value at the right endpoint."""
    r,t = Q(r),Q(t)
    if not (r > 1 and 0 <= t <= 1/r):
        raise ValueError("Require R > 1 and 0 <= t <= 1/R.")
    a,b = squares(r,t)
    x,y = squares(r,1/r)
    return radical_sign(a+b-x-y, 4*a*b, 4*x*y)


def threshold(r, steps=120):
    """Enclose the unique interior switch, returning None if it does not exist."""
    r = Q(r)
    if difference_sign(r,0) >= 0 or r**3-15*r*r-9*r-1 >= 0:
        return None
    lo,hi = Q(0),1/r
    # Strictly positive difference immediately to the left of 1/r
    # follows from the negative endpoint derivative.
    test = hi/2
    while True:
        d = difference_sign(r,test)
        if d == 0:
            return test,test
        if d > 0:
            hi = test
            break
        lo,test = test,(test+hi)/2
    for _ in range(steps):
        test = (lo+hi)/2
        d = difference_sign(r,test)
        if d == 0:
            return test,test
        if d < 0:
            lo = test
        else:
            hi = test
    assert difference_sign(r,lo) < 0 < difference_sign(r,hi)
    return lo,hi


def independent_sign(r,t):
    """Independent sample check with integer-square-root enclosures."""
    r,t = Q(r),Q(t)
    unit = 10**60
    def interval(x):
        p = isqrt(x.numerator*unit**2 // x.denominator)
        assert Q(p,unit)**2 <= x < Q(p+1,unit)**2
        return p,p+1
    def pair(z):
        a,b = map(interval,squares(r,z))
        return a[0]+b[0],a[1]+b[1]
    l,h = pair(t)
    u,v = pair(1/r)
    if l > v:
        return 1
    if h < u:
        return -1
    raise ArithmeticError("Increase the enclosure precision to separate the two costs.")


def check():
    for r in (2,9,11,16,30):
        assert threshold(r) is None
    tests = 0
    for r in map(Q,("11.94","12","13","14","15","15.58")):
        lo,hi = threshold(r)
        assert 0 < lo <= hi < 1/r
        assert difference_sign(r,1/r) == 0
        for j in range(128):
            t = Q(j,128)/r
            d = difference_sign(r,t)
            assert d == independent_sign(r,t)
            if t < lo:
                assert d < 0
            elif hi < t:
                assert d > 0
            tests += 1
    lo,hi = threshold(12)
    a,b = Q("0.0012257602081063973707"),Q("0.0012257602081063973708")
    assert a < lo <= hi < b
    assert independent_sign(Q(12),a) == -1 and independent_sign(Q(12),b) == 1
    assert Q("815.8202504752861664") < 1/b < 1/a < Q("815.8202504752861666")
    print("R = 12")
    print("0.0012257602081063973707 < s < 0.0012257602081063973708")
    print("815.8202504752861664 < 1/s < 815.8202504752861666")
    print(tests, "independent rational comparisons across six mixed examples passed")
    print("Five examples without an interior equality passed")


if __name__ == "__main__":
    check()
