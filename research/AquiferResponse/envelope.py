"""Exact rational enclosures for the one-reading Theis profile.

Only the standard library is used. The sign tests integrate polynomial
bounds on the original kernel and avoid an approximate Euler constant.
"""

from fractions import Fraction as F
from functools import lru_cache

ZERO = F(0)
ONE = F(1)


def atanh_log(y, terms=58):
    """Bound log(y) by 2*atanh(z) with 0 <= z <= 1/3."""
    assert 1 <= y <= 2
    z = (y-1) / (y+1)
    w = z*z
    power, total = z, ZERO
    for k in range(terms):
        total += 2*power / (2*k+1)
        power *= w
    return total, total + 2*power / ((2*terms+1)*(1-w))


LOG_TWO = atanh_log(F(2))


def log_bounds(y):
    """Reduce the rational logarithm argument into [1, 2]."""
    assert isinstance(y, F) and y >= 1
    m = 0
    while y > 2:
        m += 1
        y /= 2
    low, high = atanh_log(y)
    return m*LOG_TWO[0] + low, m*LOG_TWO[1] + high


@lru_cache(maxsize=8)
def partials(x, n):
    """Adjacent exponential sums and their non-log kernel primitives."""
    assert n % 2 == 1 and x >= 0
    term, exp_sum, primitive = ONE, ONE, ZERO
    for k in range(1, n+1):
        term *= -x/k
        exp_sum += term
        primitive += term/k
    added = term*(-x)/(n+1)
    return exp_sum, exp_sum+added, primitive, primitive+added/(n+1)


def integral_bounds(a, b, n):
    """Integrate the odd and even Taylor bounds after division by x."""
    assert 0 < a <= b
    lo, hi = log_bounds(b/a)
    _, _, a_lo, a_hi = partials(a, n)
    _, _, b_lo, b_hi = partials(b, n)
    return lo+b_lo-a_lo, hi+b_hi-a_hi


# W(100) lies strictly between zero and (3/8)^100 / 100 since e > 8/3.
BASE_LO, BASE_HI = integral_bounds(ONE, F(100), 445)
BASE_HI += F(3, 8)**100 / 100


def well_bounds(u):
    assert isinstance(u, F) and 0 < u <= 1
    lo, hi = integral_bounds(u, ONE, 43)
    return BASE_LO+lo, BASE_HI+hi


def rate(u):
    """Bounds for profile'(u) = W(u) - exp(-u)."""
    w_lo, w_hi = well_bounds(u)
    e_lo, e_hi, _, _ = partials(u, 43)
    return w_lo-e_hi, w_hi-e_lo


def quarter(u):
    """Bounds for profile(u) minus the level 1/4."""
    lo, hi = well_bounds(u)
    return u*lo-F(1, 4), u*hi-F(1, 4)


def certified_sign(interval):
    lo, hi = interval
    assert lo <= hi
    if lo > 0:
        return 1
    if hi < 0:
        return -1
    raise ArithmeticError("Inconclusive sign. Increase the enclosure precision.")


def bisect(fn, a, b, iterations):
    left = certified_sign(fn(a))
    assert certified_sign(fn(b)) == -left
    for _ in range(iterations):
        m = (a+b)/2
        if certified_sign(fn(m)) == left:
            a = m
        else:
            b = m
    return a, b


def outward(a, b, places):
    """Round outward to decimal endpoints with integer arithmetic."""
    scale = 10**places
    lo = (a*scale) // 1
    hi = -((-b*scale) // 1)
    assert 0 < lo < hi < scale and hi-lo == 1
    return F(lo, scale), F(hi, scale), f"(0.{lo:0{places}d}, 0.{hi:0{places}d})"


def main():
    if not __debug__:
        raise RuntimeError("The checks require assertions to be enabled.")
    x, y = bisect(rate, F(1, 4), F(1, 2), 128)
    lo, hi, text = outward(x, y, 36)
    assert certified_sign(rate(lo)) == 1 and certified_sign(rate(hi)) == -1
    print("Stationary argument in", text)
    # At stationarity the value is u*exp(-u), strictly rising on (0, 1).
    lower = x * partials(x, 43)[0]
    upper = y * partials(y, 43)[1]
    _, _, text = outward(lower, upper, 36)
    print("Maximum of u W(u) in", text)
    # Both roots use the same dimensionless storativity level.
    for a, b, left in [(F(1, 8), F(1, 4), -1), (F(1, 2), ONE, 1)]:
        x, y = bisect(quarter, a, b, 90)
        l, r, text = outward(x, y, 24)
        assert certified_sign(quarter(l)) == left
        assert certified_sign(quarter(r)) == -left
        print("Root of u W(u) = 1/4 in", text)


if __name__ == "__main__":
    main()
