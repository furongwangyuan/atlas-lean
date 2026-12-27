"""Check the endpoint expansion by direct, exact radical comparisons."""

from fractions import Fraction as F
from itertools import product


def sign(x):
    return (x > 0) - (x < 0)


def one_root(c, d, r):
    """Sign of c + d sqrt(r), including zero and either coefficient sign."""
    assert r >= 0
    if not d or not r:
        return sign(c)
    if c * d >= 0:
        return sign(d)
    return sign(c) * sign(c*c - d*d*r)


def two_roots(u, v, h, w, r):
    """Sign of u + v sqrt(h) - w sqrt(r)."""
    assert r > 0
    left, right = one_root(u, v, h), sign(w)
    if left != right:
        return sign(left - right)
    if not left:
        return 0
    return left * one_root(u*u + v*v*h - w*w*r, 2*u*v, h)


def compare(R, t, c, d):
    """Sign of (1-t)/sqrt(1+t) + sqrt(t+1/R) - (c+d sqrt(R))."""
    R, t, c, d = map(F, (R, t, c, d))
    assert R > 1 and t >= 0
    e, b, a = 1 / (1+t), t + 1/R, 1-t
    # The positive square root dominates the signed first term for t > 1.
    assert a >= 0 or b > a*a*e
    if one_root(c, d, R) <= 0:
        return 1
    return two_roots(a*a*e + b - c*c - d*d*R, 2*a, e*b, 2*c*d, R)


def check_pair(R, t):
    R, t = F(R), F(t)
    # Divide by sqrt(2) and move the limiting constant to the other side.
    # Each proposed bound now has the form c + d sqrt(R).
    c1, d1 = 1 - 3*t/2, 1/R + t/2
    c2, d2 = c1 + 7*t**2/8, d1 - R*t**2/8
    strict = int(t > 0)
    assert compare(R, t, c1, d2) == strict
    assert compare(R, t, c2, d1) == -strict
    assert compare(R, t, c2 - 11*t**3/16, d2) == strict
    assert compare(R, t, c2, d2 + R**2*t**3/16) == -strict
    if R >= 9 and 0 < t <= 1/R:
        assert compare(R, t, c1 - 13*t**2/16, d1) < 0
    if R == 9 and t:
        assert compare(R, t, 1, 1/R) < 0
    if R >= F("11.9387654726458708") and 0 < t <= 1/R:
        assert compare(R, t, 1, 1/R) > 0
        assert compare(R, t, c1, d1) < 0
        return 1
    return 0


def main():
    if not __debug__:
        raise RuntimeError("The checks require assertions to be enabled.")
    for u, v, w, h, r in product(range(-3, 4), range(-3, 4), range(-3, 4),
                                  range(5), range(1, 6)):
        actual = two_roots(u, v, h*h, w, r*r)
        assert actual == sign(u + v*h - w*r)
    lo, hi = F("11.9387654726458707"), F("11.9387654726458708")
    assert compare(lo, 1/lo, 1, 1/lo) < 0 < compare(hi, 1/hi, 1, 1/hi)
    ratios = {F(n, 4) for n in range(5, 85)}
    ratios.update([1+F(1, 10**18), 9-F(1, 10**18), 9+F(1, 10**18),
                   lo, hi, F(100), F(10**6), F(10**24)])
    count = above = 0
    for R in sorted(ratios):
        ts = {F(n, 12)/R for n in range(13)}
        ts.update(F(1, 10**n)/R for n in (2, 4, 8, 16, 32, 64))
        ts.update([F(1, 2), F(1), F(2), F(10**6), 1/R + F(1, 10**9)])
        for t in sorted(ts):
            above += check_pair(R, t)
            count += 1
    print("Passed 8,575 signed radical comparisons and both crossover endpoints.")
    print(f"Checked both remainder enclosures at {count:,} pairs over {len(ratios)} ratios.")
    print(f"Verified strict normalized gap bounds at {above:,} finite pairs above crossover.")


if __name__ == "__main__":
    main()
