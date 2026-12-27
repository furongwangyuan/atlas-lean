"""Exact checks for three radius samples from a rising thermal. Standard library only."""

from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import total_ordering
from itertools import combinations, combinations_with_replacement, product
from math import asin, isclose, isqrt, pi

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def sign(x):
    return (x > 0) - (x < 0)


def sign_one(a, b, r):
    """Sign of a + b sqrt(r) for r > 0."""
    if a*b >= 0:
        return sign(a + b)
    return sign(a) * sign(a*a - b*b*r)


def parts(x):
    return (x.a, x.b, x.r) if isinstance(x, Surd) else (F(x), F(0), F(0))


@total_ordering
@dataclass(frozen=True, eq=False)
class Surd:
    """a + b sqrt(r), with b nonzero and r a positive nonsquare rational.

    Compare across fields by squaring terms of known sign. Each endpoint
    witness uses arithmetic in at most one quadratic field.
    """
    a: F
    b: F
    r: F
    __hash__ = None

    def compare(self, other):
        c, d, s = parts(other)
        a, b, r = self.a - c, self.b, self.r
        left = sign_one(a, b, r)
        if not left:
            return -sign(d)
        if left != sign(d):
            return left
        return left * sign_one(a*a + b*b*r - d*d*s, 2*a*b, r)

    def __eq__(self, other):
        if not isinstance(other, (Surd, F, int)):
            return NotImplemented
        return self.compare(other) == 0

    def __lt__(self, other):
        return self.compare(other) < 0

    def combine(self, other, times):
        c, d, s = parts(other)
        assert not d or s == self.r
        a, b = self.a, self.b
        x, y = (a*c + b*d*self.r, a*d + b*c) if times else (a+c, b+d)
        return Surd(x, y, self.r) if y else x

    def __add__(self, other):
        return self.combine(other, False)

    def __mul__(self, other):
        return self.combine(other, True)

    __radd__ = __add__
    __rmul__ = __mul__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __rtruediv__(self, other):
        den = self.a*self.a - self.b*self.b*self.r
        return other * Surd(self.a/den, -self.b/den, self.r)

    def __truediv__(self, other):
        return self * (F(1)/other)


def root(x):
    x = F(x)
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    if F(a*a, b*b) == x:
        return F(a, b)
    return Surd(F(0), F(1), x)


def larger_root(c, b):
    """Larger root of x^2 - c*x - b = 0."""
    half = F(c)/2
    return half + root(half*half + b)


def inverse(data):
    """Return (initial fourth power, first increment, z) or None for rational data."""
    p, q, r = map(F, data)
    d, e = q-p, r-p
    if not (p > 0 and d > 0 and 3*d <= 2*e and 3*e <= 8*d and d*d <= p*r):
        return None
    u = larger_root(-e, d*d)
    return p-u, u, d/u


def decimal_value(x):
    """Approximate a rational or quadratic value in the current decimal context."""
    def rational(q):
        return Decimal(q.numerator)/Decimal(q.denominator)

    # projections.py loads this file separately, giving its own Surd class.
    if not hasattr(x, "r"):
        return rational(F(x))
    a, b, r = x.a, x.b, x.r
    square = b*b*r
    radical = rational(square).sqrt()
    if b < 0:
        radical = -radical
    if a*b < 0:
        # Form the small numerator exactly before rounding the conjugate.
        return rational(a*a-square)/(rational(a)-radical)
    return rational(a)+radical


def phase(z):
    """Approximate the angle in radians from an exact inverse or interval endpoint."""
    if not 2 <= z <= 3:
        raise ValueError("Use an ascent coordinate between two and three.")
    with localcontext() as ctx:
        ctx.prec = 28
        chord = float(decimal_value(3-z).sqrt())
    # The cubic correction is below one ulp here. Halving can erase a subnormal.
    return chord if chord < 2.0**-26 else 2*asin(chord/2)


def interval(box):
    """Return exact feasible z endpoints for three rational intervals, or None."""
    (l1, h1), (l2, h2), (l3, h3) = ((F(a), F(b)) for a, b in box)
    if any(not 0 <= a <= b for a, b in ((l1, h1), (l2, h2), (l3, h3))):
        raise ValueError("Use ordered, nonnegative endpoints.")
    if h1 == 0 or h2 <= l1 or h3 <= max(l1, l2):
        return None
    lo = max(F(2), l2/h1 - 1, root(l3/h1), larger_root(l3/h2, l3/h2),
             larger_root((l3-l1)/(h2-l1), 1))
    hi = F(3)
    if l2 > h1:
        hi = min(hi, larger_root((h3-h1)/(l2-h1), 1))
    return (lo, hi) if lo <= hi else None


def witness(box, z):
    """Construct I and u by interpolating two extremizing pairs (p,q)."""
    (l1, h1), (l2, h2), (l3, h3) = ((F(a), F(b)) for a, b in box)
    s = z - F(1)/z
    p1 = max(l1, min(h1, h2/(z+1)))
    q1 = min(h2, (z+1)*p1)
    p0, q0 = (h1, l2) if l2 > h1 else (max(l1, l2),)*2
    m = p0 + s*(q0-p0)
    M = p1 + s*(q1-p1)
    assert M == min(z*z*h1, z*z*h2/(z+1), l1+s*(h2-l1)) >= l3
    assert m <= min(h3, M)
    weight = F(1) if M == m else (min(h3, M)-m)/(M-m)
    p, q = p0 + weight*(p1-p0), q0 + weight*(q1-q0)
    u = (q-p)/z
    return p-u, u


def eliminate(box, z):
    """Independent fixed-z test by eliminating I from all six observation bounds."""
    a = (F(1), z+1, z*z)
    lows, highs = zip(*box)
    lower = F(0)
    upper = min(F(h)/c for c, h in zip(a, highs))
    for i, j in combinations(range(3), 2):
        lower = max(lower, (lows[j]-highs[i])/(a[j]-a[i]))
        upper = min(upper, (highs[j]-lows[i])/(a[j]-a[i]))
    return upper > 0 and lower <= upper


def samples(I, u, z):
    return I+u, I+(z+1)*u, I+z*z*u


def check_witness(box, z):
    I, u = witness(box, z)
    assert I >= 0 and u > 0 and 2 <= z <= 3
    assert all(a <= y <= b for (a, b), y in zip(box, samples(I, u, z)))


def series(h, terms=20):
    """Enclose F(h) = angle^2/h and F'(h) by positive series with geometric tails."""
    assert 0 <= h <= 1
    value, deriv, c, power = F(0), F(0), F(1), F(1)
    for n in range(terms):
        value += c*power
        c *= F((n+1)**2, (n+2)*(4*n+6))
        if n+1 < terms:
            deriv += (n+1)*c*power
            power *= h
    return (value, value + F(4, 3)*c*power*h), (deriv, deriv + 2*terms*c*power)


def check_boxes():
    tests = valid = ends = irrational = 0
    bins = list(combinations_with_replacement(range(5), 2))
    grid = [F(i, 4) for i in range(8, 13)]
    for box in product(bins, repeat=3):
        limits = interval(box)
        if limits:
            valid += 1
            for z in limits:
                ends += 1
                irrational += isinstance(z, Surd)
                assert eliminate(box, z)
                check_witness(box, z)
        for z in grid:
            tests += 1
            predicted = limits is not None and limits[0] <= z <= limits[1]
            assert predicted == eliminate(box, z)
            if predicted:
                check_witness(box, z)
    print("Boxes", len(bins)**3, "feasible", valid, "endpoints", ends,
          "irrational endpoints", irrational, "grid tests", tests)


def check_points():
    n = 0
    for I, u, z in product((F(0), F(1, 10), F(2), F(17)), (F(1, 3), F(8)),
                            (F(j, 16) for j in range(32, 49))):
        data = samples(I, u, z)
        assert inverse(data) == (I, u, z)
        box = tuple((v, v) for v in data)
        assert interval(box) == (z, z)
        check_witness(box, z)
        n += 1
    assert inverse((0, 1, 2)) is None
    assert inverse((1, 2, 4)) is None
    assert inverse((1, 1, 1)) is None
    I, u, z = inverse((1, 3, 5))
    assert (I, u, z) == (3-2*root(2), 2*root(2)-2, 1+root(2))
    box = ((1, 1), (3, 3), (5, 5))
    assert interval(box) == (z, z)
    for endpoint in interval(box):
        check_witness(box, endpoint)
    assert interval(((0, 1), (0, 1), (1, 1))) == (2, 3)
    assert interval(((0, 1), (1, 2), (0, 1))) is None
    print("Rational round trips", n, "and irrational singleton verified")


def check_precision():
    for c in (-1, 0, 1):
        p = 10**10+c
        q, r = 3*p+10**5, 4*p+400001
        assert p*r-(q-p)**2 == c
        result = inverse((p, q, r))
        if c < 0:
            assert result is None
            continue
        initial, u, _ = result
        assert initial*(r+u) == c
        assert abs(decimal_value(initial)*decimal_value(r+u)-c) < Decimal("1e-24")

    p, q, r = 2-F(1, 2**52), 5, 10
    _, u, z = inverse((p, q, r))
    d, e = q-p, r-p
    assert (3-z)*(3*d+u) == 8*d-3*e
    assert isclose(phase(z), 1.0536712127723509e-8, rel_tol=2e-15)
    assert phase(3) == 0 and isclose(phase(2), pi/3, rel_tol=2e-15)
    assert phase(3-F(1, 2**2148)) == 2.0**-1074

    # The width survives at ordinary precision if subtraction precedes conversion.
    _, u, z = inverse((1, 3, F(19, 3)-F(1, 2**130)))
    (lo, hi), _ = series(3-z)
    width = decimal_value(u*(hi-lo))
    assert Decimal("1.81e-804") < width < Decimal("1.83e-804")
    print("Launch signs, phase boundaries and a narrow amplitude enclosure verified.")


def check_example():
    box = ((F(7, 4), F(9, 4)), (F(17, 4), F(19, 4)), (F(7), F(15, 2)))
    lo, hi = interval(box)
    assert lo == (7+root(113))/8 and hi == (21+root(697))/16
    for z, data, floors in (
        (lo, (F(7, 4), F(19, 4), F(7)), (2203768, 924937, 1361304, 388695, 1462652)),
        (hi, (F(9, 4), F(17, 4), F(15, 2)), (2962547, 193830, 675094, 1574905, 677212)),
    ):
        I, u = witness(box, z)
        assert (I, u, z) == inverse(data)
        assert samples(I, u, z) == data
        h = 3-z
        (f, g), _ = series(h)
        for j, (v, w) in enumerate(((z, z), (h*f, h*g), (u, u), (I, I), (u*f, u*g))):
            a, b = F(floors[j], 10**6), F(floors[j]+1, 10**6)
            if j == 1:
                a, b = a*a, b*b
            assert a < v <= w < b
        print("Corner floors in millionths for z, angle, u, I, K times step squared", floors)


def check_sharpness():
    (f, g), (b, c) = series(F(1))
    klo, khi = (8*f+6*b)/5, (8*g+6*c)/5
    assert F(1889688, 10**6) < klo < khi < F(1889689, 10**6)
    for power in range(4, 21):
        t = F(1, 2**power)
        z = 2+t
        u = 3/(z*z-1)
        delta = (2-z*u)/2
        I = 1+delta-u
        assert inverse((1+delta, 3-delta, 4+delta)) == (I, u, z)
        assert (1-u)/delta == 2*(z+2)/(2*z+1)
        assert F(8, 5)-t < (1-u)/delta < F(8, 5)
        assert F(13, 5)-t < I/delta < F(13, 5)
        (a, v), _ = series(3-z)
        assert khi-2*t < (f-u*v)/delta <= (g-u*a)/delta < klo
        z = 3-t
        u = 8/(z*z-1)
        delta = (z*u-3)/2
        I = 2-delta-u
        assert inverse((2-delta, 5+delta, 10-delta)) == (I, u, z)
        assert 3*t/delta == 6*(z*z-1)/(3*z+1)
        (a, v), _ = series(t)
        assert F(24, 5)-3*t < 3*t*a/delta <= 3*t*v/delta < F(24, 5)
    print("Endpoint perturbations verified at 17 scales for each family")


if __name__ == "__main__":
    check_points()
    check_precision()
    check_example()
    check_sharpness()
    check_boxes()
