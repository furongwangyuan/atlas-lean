"""Exact checks for the frozen fit, with rational bounds for a continuous band.

Run without -O.  This uses integer endpoints, fractions and integer square roots.
See enclosures.md for the analytic primitives and truncation bounds.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial, isqrt, prod


if not __debug__:
    raise SystemExit("Run without -O to retain all checks.")
UNIT = 10**50


def ceil_div(n, d):
    return -((-n) // d)


class Box:
    """Enclose a real value between lo/UNIT and hi/UNIT."""

    def __init__(self, lo, hi):
        assert type(lo) is type(hi) is int and lo <= hi
        self.lo, self.hi = lo, hi

    def ends(self):
        return self.lo, self.hi

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        b = enc(other)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-enc(other))

    def __rsub__(self, other):
        return enc(other) + (-self)

    def __mul__(self, other):
        terms = [x*y for x in self.ends() for y in enc(other).ends()]
        return Box(min(terms) // UNIT, ceil_div(max(terms), UNIT))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = enc(other)
        assert b.lo > 0
        pairs = list(product(self.ends(), b.ends()))
        return Box(min((x*UNIT)//y for x, y in pairs),
                   max(ceil_div(x*UNIT, y) for x, y in pairs))

    def sqrt(self):
        assert self.lo >= 0
        hi = isqrt(self.hi*UNIT)
        return Box(isqrt(self.lo*UNIT), hi + int(hi**2 < self.hi*UNIT))

    def widen(self, radius):
        r = enc(radius)
        assert r.lo >= 0
        return Box(self.lo-r.hi, self.hi+r.hi)

    def __lt__(self, other):
        return self.hi < enc(other).lo

    def display(self, digits=13):
        def scaled(k):
            h, l = divmod(abs(k), 10**digits)
            return ("-" if k < 0 else "") + f"{h}.{l:0{digits}d}"
        low = (self.lo*10**digits)//UNIT
        high = ceil_div(self.hi*10**digits, UNIT)
        assert high - low <= 2
        return f"[{scaled(low)}, {scaled(high)}]"


def enc(x):
    if isinstance(x, Box):
        return x
    assert isinstance(x, (int, Q))
    q = Q(x)
    return Box(q.numerator*UNIT//q.denominator, ceil_div(q.numerator*UNIT, q.denominator))


def atan_inv(d):
    # Alternating bounds from consecutive partial sums.
    q = sum(Q((-1)**i, d**(2*i+1)*(2*i+1)) for i in range(40))
    return Box(enc(q).lo, enc(q + Q(1, 81*d**81)).hi)


PI = 16*atan_inv(5) - 4*atan_inv(239)
assert enc(Q(314159265358979323846, 10**20)) < PI < Q(314159265358979323847, 10**20)


def exp(x):
    if max(map(abs, x.ends())) > 2*UNIT:
        half = exp(x/2)
        return half*half
    # For |x| ≤ 2, exp at any intermediate value is below 9.
    n = 80
    y = enc(1)
    for k in range(n, 0, -1):
        y = 1+x*y/k
    return y.widen(Q(9*2**(n+1), factorial(n+1)))


def erfc(x):
    # Integrated Taylor series of exp(-s²), valid for either sign of x.
    radius = max(3, ceil_div(max(map(abs, x.ends())), UNIT))
    assert radius <= 8
    n = {3: 100, 4: 135, 5: 180, 6: 230, 7: 285, 8: 350}[radius]
    y = enc(0)
    for k in range(n, -1, -1):
        y = enc(Q(1, 2*k+1)) - x*x*y/(k+1)
    remainder = Q(radius**(2*n+3), factorial(n+1)*(2*n+3))
    return 1 - 2*(x*y).widen(remainder)/PI.sqrt()


def moments(t):
    """Cumulative zeroth and first transmitted moments, S=1, B=1/100."""
    a = PI.sqrt()/20
    c = (a*a + t).sqrt()
    r = enc(Q(1, 10)).sqrt()
    y = a/r - c*r
    z = a/r + c*r
    full = exp(2*a*(a-c))
    p, q = full*erfc(y), exp(2*a*(a+c))*erfc(z)
    lower, first = (p+q)/2, a*(p-q)/(2*c)
    return (lower, full-lower), (first, a*full/c-first), full


def fitted(z, v):
    # z = E exp(-10 K). No logarithm is required at these evaluation amounts.
    if v == Q(5, 2):
        return z.sqrt().sqrt()
    if v == 10:
        return z
    assert v == 40
    return z*z*z*z


def continuous():
    g, first, mass = moments(0)
    h, tilted, ref = moments(10)
    assert mass.lo <= UNIT <= mass.hi
    assert enc(0) < g[0] and enc(0) < g[1]
    print("Continuous Malkmus bins (0, 1/10] and (1/10, infinity), S=1, B=1/100, fit=10")
    for i in range(2):
        assert enc(0) < h[i] < g[i]
        mu, m = first[i]/g[i], tilted[i]/h[i]
        assert g[i]*exp(-10*mu) < h[i] < g[i]*exp(-10*m)
        print(f"bin {i}: mass {g[i].display()}, fit contribution {h[i].display()}")
    arithmetic = sum(g[i]*exp(-10*first[i]/g[i]) for i in range(2))
    transmitted = sum(g[i]*exp(-10*tilted[i]/h[i]) for i in range(2))
    assert arithmetic < ref < transmitted
    print("at fit: arithmetic", arithmetic.display(), "logarithmic", ref.display(),
          "tilted", transmitted.display())
    for v in (Q(5, 2), 10, 40):
        actual, _, total = moments(v)
        model = [g[i]*fitted(h[i]/g[i], v) for i in range(2)]
        single = fitted(ref, v)
        gap = sum(model)-total
        print("v =", v, "true", total.display(), "frozen", sum(model).display())
        if v == 10:
            # Here the symbolic equality follows by cancelling positive g[i].
            assert gap.lo <= 0 <= gap.hi
            print("  zero contained at fit")
            continue
        for i in range(2):
            assert (actual[i] < model[i]) if v < 10 else (model[i] < actual[i])
            print(f"  bin {i}, frozen minus true", (model[i]-actual[i]).display())
        assert (total < sum(model) < single) if v < 10 else (single < sum(model) < total)
        print("  net frozen minus true", gap.display(), "single frozen", single.display())


def atoms():
    # With K = -log(q), integer-amount transmissions are rational.
    q = (Q(1, 9), Q(1, 3), Q(2, 3), Q(8, 9))
    counts = {"below": 0, "above": 0, "fit": 0, "constant": 0, "zero": 0}
    mean_cases = 0
    for w in product(range(3), repeat=len(q)):
        W = sum(w)
        if not W:
            continue
        constant = sum(weight > 0 for weight in w) == 1
        h = [sum(p*z**t for p, z in zip(w, q))/W for t in range(7)]
        for u in range(1, 7):
            arithmetic_power = prod(z**(u*p) for p, z in zip(w, q))
            assert (arithmetic_power == h[u]**W) if constant else (arithmetic_power < h[u]**W)
            mean_cases += 1
            for v in range(7):
                # Both sides raised to the positive u-th power preserve strict order.
                diff = h[u]**v - h[v]**u
                if v == 0 or v == u or constant:
                    assert diff == 0
                    counts["zero" if not v else "fit" if v == u else "constant"] += 1
                else:
                    assert diff*(u-v) > 0
                    counts["below" if v < u else "above"] += 1
    print("Exact discrete checks", counts, "total", sum(counts.values()),
          "arithmetic checks", mean_cases)
    q1, q2, fit = Q(1, 8), Q(7, 8), Q(5, 8)
    assert fit**2 == (q1**2+q2**2)/2
    print("Two equal atoms, transmissions at amount 1 equal 1/8 and 7/8, fit=2")
    for v in range(5):
        exact = (q1**v+q2**v)/2
        print(f"  v={v}: true={exact}, frozen={fit**v}, gap={fit**v-exact}")


if __name__ == "__main__":
    atoms()
    continuous()
