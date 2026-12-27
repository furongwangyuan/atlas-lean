"""Reproduce the placement table and the adversarial example with rational arithmetic.

Run with python3 -IB design.py. All enclosures use exact fractions internally.
Uniqueness and the sign change used in bisection are proved in Design.lean.
The exact finite checks are regressions, not substitutes for the universal proofs.
"""

from fractions import Fraction as F
from itertools import product


def numerator(a, c, x):
    return (x + a) * (x + c)


def denominator(a, c, x):
    return (x - a) * (c - x) * ((a + c) * x + a * c)


def equation(a, c, x):
    return (2 * (x*x - a*c) * ((a+c)*x + a*c)
            - numerator(a, c, x) * (x - a) * (c - x))


def gains(a, c, q):
    s, p = a + c, a * c
    return q, ((s*s-p)*q-1)/s, (p+p*p*q)/s


def at_depth(a, c, x):
    assert 0 < a < x < c
    return gains(a, c, numerator(a, c, x) / denominator(a, c, x))


def enclose(a, c, steps=128):
    """Bracket the unique optimal depth and each amplification factor."""
    assert 0 < a < c
    lo, hi = a, (a + c) / 2
    assert equation(a, c, lo) < 0 < equation(a, c, hi)
    for _ in range(steps):
        mid = (lo + hi) / 2
        value = equation(a, c, mid)
        if value == 0:
            lo = hi = mid
            break
        if value < 0:
            lo = mid
        else:
            hi = mid
    assert a < lo <= hi < (a + c) / 2 and a*c < lo*lo
    assert equation(a, c, lo) <= 0 <= equation(a, c, hi)
    # Bound each positive factor independently. Only c-x is decreasing.
    qlo = numerator(a, c, lo) / ((hi - a) * (c - lo) * ((a+c)*hi + a*c))
    qhi = numerator(a, c, hi) / ((lo - a) * (c - hi) * ((a+c)*lo + a*c))
    bounds = tuple(zip(gains(a, c, qlo), gains(a, c, qhi)))
    assert all(0 < low <= high < m for (low, high), m
               in zip(bounds, at_depth(a, c, (a+c)/2)))
    return (lo, hi), bounds


def outward(interval, digits):
    lo, hi = interval
    scale = 10**digits
    lower, upper = lo * scale // 1, -((-hi) * scale // 1)
    assert F(lower, scale) <= lo <= hi <= F(upper, scale)
    assert upper - lower <= 2
    def show(n):
        assert n >= 0
        return f"{n // scale}.{n % scale:0{digits}d}"
    return f"[{show(lower)}, {show(upper)}]"


def wind(theta, x):
    A, B, U = theta
    return A*x*x + B*x - U/x


def witness(a, c, b, eps):
    """An exact feasible pair at any trial design, evaluated at the triple."""
    q, e, u = at_depth(a, c, b)
    t = 4*eps*u/a**3
    left = (3*eps*q+t, eps*e, eps*u)
    right = (eps*q+t, 3*eps*e, 3*eps*u)
    for A, B, U in (left, right):
        assert min(A, B, U) > 0 and A*a**3 > U
    center = tuple((l+r)/2 for l, r in zip(left, right))
    for x, sign in zip((a, b, c), (1, -1, 1)):
        assert wind(left, x) - wind(center, x) == eps*sign
        assert wind(right, x) - wind(center, x) == -eps*sign
        assert 0 < wind(center, x)
    return left, right


def polynomial_checks():
    count = 0
    for a, c, r, t in product(map(F, (1, 2, 10)), map(F, (3, 10, 200)),
                              range(1, 8), range(10)):
        if a >= c:
            continue
        b, x = a+(c-a)*r/8, a+(c-a)*t/9
        n, d = numerator(a, c, b), denominator(a, c, b)
        q, e, u = at_depth(a, c, b)
        cross = numerator(a, c, x)*d - n*denominator(a, c, x)
        residue = (x-b)**2 * ((a+c)*b*b*x*n + a*c*(d+a*c*n))
        assert b*b*cross == residue + b*(a+c)*x*(x-b)*equation(a, c, b)
        perturbation = (x*x+a*c-q*denominator(a, c, x)) / ((a+c)*x)
        assert wind((q, -e, -u), x) == perturbation
        witness(a, c, b, F(5, 7))
        count += 1
    return count


def integer_grid():
    """Find a minimizer among all 199 possible third points and check its dual."""
    a, c = F(200), F(400)
    grid = [F(k) for k in range(200, 401)]
    trial = {x: at_depth(a, c, x) for x in grid[1:-1]}
    b = min(trial, key=trial.get)
    assert b == 294 and len(trial) == 199
    opt = trial[b]
    assert all(all(v < z for v, z in zip(opt, g)) for x, g in trial.items() if x != b)
    left, right = witness(a, c, b, F(10000))
    q, e, u = opt
    contacts = []
    for x in grid:
        value = wind((q, -e, -u), x)
        assert wind(left, x) - wind(right, x) == 20000*value
        assert abs(value) <= 1
        if abs(value) == 1:
            contacts.append((x, value))
    assert contacts == [(a, 1), (b, -1), (c, 1)]
    print("Integer solution:", b, "m. Exact gains:", *(str(t) for t in opt))
    print("Contact count:", len(contacts), "of", len(grid))


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("Exact identity checks:", polynomial_checks())
    integer_grid()
    for ratio in (F(11, 10), F(3, 2), F(2), F(3), F(5), F(10), F(100)):
        a, c = F(200), F(200)*ratio
        cut, bounds = enclose(a, c)
        base, unit = enclose(F(1), ratio)
        assert cut == tuple(a*x for x in base)
        assert all(outer == tuple(f*x for x in inner)
                   for outer, inner, f in zip(bounds, unit, (1/a**2, 1/a, a)))
        mid = at_depth(a, c, (a+c)/2)[0]
        qlo, qhi = bounds[0]
        saving = (100*(mid-qhi)/mid, 100*(mid-qlo)/mid)
        print(f"{a} to {c} m: b in {outward(cut, 6)} m, "
              f"A error reduction {outward(saving, 5)} %")
        if ratio == 2:
            for name, interval in zip("ABU", bounds):
                print(f"{name} uncertainty at 10000 m^3/s:",
                      outward(tuple(10000*y for y in interval), 7))
            for depth in (250, 294, 295, 300):
                raw = at_depth(a, c, F(depth))[0]
                gap = (100*(raw/qhi-1), 100*(raw/qlo-1))
                print(f"{depth} m: excess A error {outward(gap, 6)} %")


if __name__ == "__main__":
    main()
