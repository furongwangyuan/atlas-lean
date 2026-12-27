"""Check a dimensionless scalar identity by rational arithmetic. No external data."""

from fractions import Fraction as Q
from itertools import product
from math import isqrt


if not __debug__:
    raise SystemExit("Assertions must be enabled.")

ONE = Q(1)


def root(x):
    """An outward dyadic enclosure for sqrt(x)."""
    assert x >= 0
    scale = 2**260
    n = isqrt((x.numerator*scale**2)//x.denominator)
    a = Q(n, scale)
    b = a if a*a == x else Q(n+1, scale)
    assert a*a <= x <= b*b
    return a, b


def squared(x, y):
    """Use the given squared values directly, with both positive arguments."""
    x, y = Q(x), Q(y)
    assert x > 0 and y > 0
    result = 2/x-2/(x+y)
    assert result > 0 and result*x*(x+y) == 2*y
    return result


def distance(a, b):
    """Enclose |sqrt(a)-sqrt(b)| without choosing the larger radical."""
    lo, hi = root(a)
    left, right = root(b)
    assert lo+left > 0
    gap = abs(a-b)
    return gap/(hi+right), gap/(lo+left)


def check_overlap(a, b):
    assert max(a[0], b[0]) <= min(a[1], b[1])
    assert 0 <= a[1]-a[0] < Q(1, 10**65)
    assert 0 <= b[1]-b[0] < Q(1, 10**65)


def check(r, b):
    r, b = Q(r), Q(b)
    assert ONE < r <= b
    p, q = squared(ONE, b), squared(b, ONE)
    u, v = squared(b, r), squared(r, b)
    end = ONE/r
    assert squared(r, r) == end
    assert p == b*b*q and r*r*v == b*b*u
    assert p > 1 and u > q and end <= v
    assert (end == v) == (r == b)

    # Compute the unsigned sum directly. The same expression works in either order.
    pieces = [distance(p, ONE), distance(u, q), distance(end, v)]
    assert pieces[0][0] > 0 and pieces[1][0] > 0
    assert (pieces[2] == (0, 0)) == (r == b)
    point = (sum(lo for lo, _ in pieces), sum(hi for _, hi in pieces))

    # Independently evaluate the two grouped radicals at t = 1/b.
    t = ONE/b
    assert 0 < t <= end and ONE/t == b
    a, A = root(2*(1-t)**2/(1+t))
    c, C = root(2*(1+r*t)/r)
    d, D = root(end)
    scalar = a+c-1-D, A+C-1-d
    check_overlap(point, scalar)

    if r == b:
        z, Z = root(2*r/(1+r))
        assert p == 2*r/(1+r) and q == p/r**2
        check_overlap(point, (z-1+d-Z/r, Z-1+D-z/r))
    else:
        # Omitting the third difference must give a strictly smaller value.
        assert pieces[0][1]+pieces[1][1] < scalar[0]


def main():
    ratios = [ONE+Q(i, 11) for i in range(1, 33)]
    ratios += [ONE+Q(1, 2**100), Q(9), Q(1250, 111), Q(64)]
    multipliers = [ONE+Q(i, 17) for i in range(17)]
    multipliers += [ONE+Q(1, 2**100), Q(2), Q(37), Q(2**60)]
    assert len(set(ratios)) == len(ratios)
    assert len(set(multipliers)) == len(multipliers)
    for r, m in product(ratios, multipliers):
        check(r, r*m)
    cases = len(ratios)*len(multipliers)
    print(f"Checked {cases} synthetic pairs with exact squared-speed signs.")
    print(f"The final difference vanishes exactly at the {len(ratios)} boundary pairs.")
    print("The direct absolute sums and reciprocal expression have overlapping enclosures.")
    print("Every enclosure has width below 10^-65.")


if __name__ == "__main__":
    main()
