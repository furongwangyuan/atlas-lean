"""Rational checks of one extended scalar cost on synthetic parameter grids."""

from fractions import Fraction as Q
from math import isqrt


if not __debug__:
    raise SystemExit("Assertions must be enabled.")

SCALE = 10**80


def root(x):
    """Enclose the nonnegative square root exactly or to width 10^-80."""
    q = Q(x)
    assert q >= 0
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    if a*a == q.numerator and b*b == q.denominator:
        return Q(a, b), Q(a, b)
    k = isqrt((q.numerator*SCALE*SCALE)//q.denominator)
    lo = Q(k, SCALE)
    hi = lo if lo*lo == q else Q(k+1, SCALE)
    assert lo**2 <= q <= hi**2
    return lo, hi


def value(r, t):
    """Independent form of the scalar cost, combining the two positive roots."""
    r, t = Q(r), Q(t)
    assert r > 1 and 0 <= t <= 1/r
    a, b = root(2/(1+t))
    c, d = root(2*(t+1/r))
    e, f = root(1/r)
    return (1-t)*a+c-1-f, (1-t)*b+d-1-e


def direct(r, t):
    r, t = Q(r), Q(t)
    a, b = root(2/(1+t))
    c, d = root(2/r)
    e, f = root(1+r*t)
    g, h = root(r)
    return (1-t)*a+c*e-1-1/g, (1-t)*b+d*f-1-1/h


def limit(r):
    a, b = root(2)
    c, d = root(r)
    return (a-1)*(1+1/d), (b-1)*(1+1/c)


def reference(r):
    r = Q(r)
    a, b = root(2*r/(1+r))
    c, d = root(1/r)
    return a-1+c-b/r, b-1+d-a/r


def overlap(u, v):
    assert max(u[0], v[0]) <= min(u[1], v[1])
    assert 0 <= u[1]-u[0] < Q(1, 10**75)
    assert 0 <= v[1]-v[0] < Q(1, 10**75)


def below(u, v):
    return u[1] < v[0]


def score(r, t):
    return r-9-6*(r+1)*t-(3*r+1)*t*t


def transition(r):
    return r**3-15*r*r-9*r-1


def root_bracket(r):
    """Rationalized positive stationary root for r > 9."""
    r = Q(r)
    lo, hi = root(r*(3*r-2))
    a = (r-9)/(3*(r+1)+2*hi)
    b = (r-9)/(3*(r+1)+2*lo)
    assert 0 < a <= b
    assert score(r, a) >= 0 >= score(r, b)
    if transition(r) < 0:
        assert b < 1/r
    else:
        assert 1/r < a
    return a, b


def derivative(r, t):
    """Check the sign algebra by the two squared derivative terms."""
    r, t = Q(r), Q(t)
    left = 2/(t+1/r)
    right = 2*(3+t)**2/(1+t)**3
    q = score(r, t)
    assert (left-right)*(1+r*t)*(1+t)**3 == 2*q
    a, b = root(left)
    c, d = root(right)
    if q > 0:
        assert a > d
    elif q < 0:
        assert b < c
    else:
        assert left == right
    return q


def sample(r):
    r = Q(r)
    zero = Q()
    end = 1/r
    assert score(r, zero) == r-9
    assert score(r, end)*r*r == transition(r)
    left = limit(r)
    right = reference(r)
    overlap(value(r, zero), left)
    overlap(value(r, end), right)
    assert below(left, right) or below(right, left)
    lower = left if below(left, right) else right
    grid = {Q(i, 64)*end for i in range(65)}
    # Resolve near-stationary endpoints and a rational interior stationary point.
    for i in [12, 36, 72]:
        delta = end/2**i
        grid.update([delta, end-delta])
    if r > 9:
        a, b = root_bracket(r)
        if b < end:
            mid = (a+b)/2
            radius = min(mid, end-mid)/8
            grid.update([mid-radius, mid+radius])
            if a == b:
                grid.add(a)
            peak = value(r, mid)
            assert below(value(r, mid-radius), peak)
            assert below(value(r, mid+radius), peak)
    rows = []
    for t in sorted(grid):
        box = value(r, t)
        overlap(box, direct(r, t))
        q = derivative(r, t)
        if 0 < t < end:
            assert below(lower, box)
        if rows:
            prev, z, prior = rows[-1]
            assert z > q
            if q >= 0:
                assert below(prior, box)
            if z <= 0:
                assert below(box, prior)
            assert score(r, prev)-q == (t-prev)*(6*(r+1)+(3*r+1)*(t+prev))
        rows.append((t, q, box))

    # Every interior sample must strictly exceed the lower cost of its neighbors.
    for (_, _, p), (_, _, v), (_, _, w) in zip(rows, rows[1:], rows[2:]):
        assert below(p, v) or below(w, v)
    return len(rows)


def main():
    ratios = [Q(v) for v in (
        '1.000001', '1.25', '2', '5', '8.99', '9', '9.01', '10', '11', '12',
        '14', '15', '15.5', '15.581718738763179213', '15.581718738763179214',
        '16', '25', '100')]
    exact = Q(1250, 111)
    ratios.append(exact)
    assert root_bracket(exact) == (Q(1, 33), Q(1, 33))
    assert transition(ratios[13]) < 0 < transition(ratios[14])
    cases = sum(sample(r) for r in ratios)
    regimes = [sum(r <= 9 for r in ratios),
               sum(r > 9 and transition(r) < 0 for r in ratios),
               sum(transition(r) > 0 for r in ratios)]
    assert sum(regimes) == len(ratios)
    print(f"Checked {cases} rational samples at {len(ratios)} ratios.")
    print("Decreasing, interior maximum, increasing:", *regimes)
    print("At R = 1250/111, the interior maximum occurs at t = 1/33.")
    print("Both endpoint formulas, the derivative signs and the strict interior bounds agree.")


if __name__ == "__main__":
    main()
