"""Rational certificates for inverse-square tails and whole-mode thresholds."""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def columns(m, n):
    """Return P_n, Q_n, P_(n-1), Q_(n-1) at integer cutoff m."""
    assert type(m) is int and type(n) is int and m >= 1 and n >= 0
    a, b, p, q = 0, 1, 2, 2*m
    for k in range(1, n+1):
        s, t = 2*(2*k+1)*m, k**4
        a, b, p, q = p, q, s*p+t*a, s*q+t*b
    return p, q, a, b


def bounds(m, advance=0):
    """Orders 5 and 4, optionally preceded by a finite exact tail prefix."""
    assert advance >= 0
    prefix = sum((F(1, (2*j+1)**2) for j in range(m, m+advance)), F(0))
    p, q, a, b = columns(m+advance, 5)
    lo, hi = prefix + F(p, 4*q), prefix + F(a, 4*b)
    assert hi-lo == F(factorial(5)**4, 2*b*q)
    return lo, hi


def atan_bounds(b, terms):
    """Alternate consecutive partial sums of arctan(1/b), with terms even."""
    assert b >= 2 and terms > 0 and terms % 2 == 0
    s = sum((F((-1)**j, (2*j+1)*b**(2*j+1)) for j in range(terms)), F(0))
    return s, s + F(1, (2*terms+1)*b**(2*terms+1))


@lru_cache(maxsize=32)
def pi_bounds(terms=96):
    a, b = atan_bounds(2, terms)
    c, d = atan_bounds(3, terms)
    return 4*(a+c), 4*(b+d)


def relative(m, advance=0):
    """The relative energy loss also equals the relative midpoint error."""
    if m == 0:
        return F(1), F(1)
    p, q = pi_bounds(96+2*advance)
    lo, hi = bounds(m, advance)
    return 8*lo/(q*q), 8*hi/(p*p)


def passes(m, tolerance):
    for advance in (0, 1, 2, 4, 8, 16, 32):
        lo, hi = relative(m, advance)
        if hi <= tolerance:
            return True
        if lo > tolerance:
            return False
    raise ArithmeticError("Threshold unresolved at the configured precision.")


def least_modes(tolerance):
    """Certify the first passing count and the failure at its predecessor."""
    t = F(tolerance)
    if not 0 < t < 1:
        raise ValueError("Require a relative tolerance strictly between zero and one.")
    p, q = pi_bounds()
    k = 2//(q*q*t)
    if k != 2//(p*p*t):
        raise ArithmeticError("Increase the initial pi precision.")
    m = k if k and passes(k, t) else k+1
    assert passes(m, t) and not passes(m-1, t)
    return m


def polynomial_checks():
    count = 0
    for n in range(33):
        sign = (-1)**n
        for m in range(1, 2*n+5):
            p, q, a, b = columns(m, n)
            r, s, _, _ = columns(m+1, n)
            assert p*b-q*a == 2*sign*factorial(n)**4
            assert (2*m+1)**2*(p*s-q*r) - 4*q*s == 4*sign*factorial(n+1)**4
            count += 1
    print("Polynomial checks at distinct positive integers", count, "for orders 0 through 32")


def expansion_checks():
    c = (F(1, 4), F(-1, 48), F(7, 960), F(-31, 5376), F(127, 15360))
    for m in range(1, 25):
        S = sum(a/m**(2*j+1) for j, a in enumerate(c))
        lo, hi = bounds(m)
        p, q, a, b = columns(m, 5)
        assert (S-hi)*107520*m**9*4*b == 43418760*m+178812000*m**3
        assert (lo-S+F(2555, 135168*m**11))*4730880*m**11*4*q == (
            18108562500+436921884000*m**2+649248160320*m**4)
        assert q > 665280*m**6 and b > 30240*m**5
    width = F(factorial(5)**4, 2*30240*665280)
    print("Uniform bound on m^11 times the width", width)


def direct_checks():
    """Compare rational approximants with pi^2/8 minus a running exact prefix."""
    a, b = pi_bounds()
    partial = F(0)
    for m in range(1, 257):
        partial += F(1, (2*m-1)**2)
        lo, hi = bounds(m)
        assert lo < a*a/8-partial < b*b/8-partial < hi
    print("Verified 256 enclosures by subtraction from the complete sum")


def threshold_checks():
    tests = [F(19, 100), F(1, 10), F(1, 20), F(1, 50), F(1, 100),
             F(1, 200), F(1, 1000), F(1, 10000), F(1, 10**6), F(1, 10**9),
             F(1, 10**12), F(1, 10**18), F(1, 10**24)]
    for tolerance in tests:
        m = least_modes(tolerance)
        print("Tolerance", tolerance, "first passing count", m, "last retained odd mode", 2*m-1)
    for m in range(1, 33):
        a, b = relative(m, 3)
        assert least_modes(a) == m+1
        assert least_modes(b) == m
    print("Verified both sides of 32 narrow cutoffs by adaptive tail advancement")


if __name__ == "__main__":
    polynomial_checks()
    expansion_checks()
    direct_checks()
    threshold_checks()
