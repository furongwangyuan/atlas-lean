"""Independent coefficient, root and sign checks for the two static balances."""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product


def balanced(a, b, w, u, d):
    return d > 0 and a*d*d >= 0 and a*d*d + b*d == w + Q(u, d)


def polynomial(a, b, w, u, d):
    return ((a*d + b)*d - w)*d - u


def nv(lx, ly, ls, rho, tau, f1, f3, db, ke, kv):
    assert min(lx, ly, ls, rho, tau, f1, f3, db) > 0 and min(ke, kv) >= 0
    return Q(db, f3), Q(ke*lx, ls), Q(lx*tau, rho*f1), kv*lx*ly


def lg(gn, g, drho, length, stress, density, f, veddy, kv, area):
    assert min(g, length, density, f, area) > 0 and min(gn, stress, veddy, kv) >= 0
    gamma_e = Q(length*stress, 2*density*f)
    return gn*g*drho, length*veddy, 2*gamma_e, kv*area


def examples():
    # Artificial fixed-unit calibrations. The domain lengths need not coincide.
    first = nv(6, 6, 3, 2, 4, 2, 3, 3, Q(1, 2), Q(1, 2))
    second = lg(2, 2, Q(1, 4), 12, 3, 2, 3, Q(1, 12), Q(3, 4), 24)
    assert first == second == (1, 1, 6, 18)
    assert balanced(*first, 3) and not balanced(*first, 2)
    assert balanced(1, 1, 6, 0, 2) and not balanced(1, 1, 6, 0, 3)
    # Northern sinking 9, residual 3, mixing 6. The unmixed depth has sinking 4.
    assert (3*3, 6 - 3, Q(18, 3)) == (9, 3, 6)
    # The admitted pycnocline balance permits a zero or reversed residual channel flux.
    assert balanced(1, 1, 1, 1, 1) and 1 - 1*1 == 0
    assert balanced(1, 1, 1, 10, 2) and 1 - 1*2 == -1
    assert balanced(1, 0, 4, 0, 2)
    assert balanced(1, 1, 5, 2, 2)
    assert balanced(Q(1, 2), 2, 6, 0, 2)
    assert polynomial(Q(1, 2), 2, 6, 0, 3) != polynomial(1, 1, 6, 0, 3)
    # Incorrect half-wind and return-flow sign fail at the intended depth.
    assert not balanced(1, 1, 3, 0, 2)
    assert not balanced(1, -1, 6, 0, 2)
    assert balanced(1, -1, 6, 0, 3)
    assert not balanced(1, 1, -6, 0, 2)
    # The separate transport constraint and strict depth condition have content.
    for d in (1, 2):
        assert polynomial(-1, 3, 2, 0, d) == 0 and not balanced(-1, 3, 2, 0, d)
    assert polynomial(1, 1, 6, 0, 0) == 0 and not balanced(1, 1, 6, 0, 0)
    assert balanced(0, 2, 6, 0, 3) and balanced(1, 0, 0, 8, 2)
    assert all(balanced(0, 0, 0, 0, d) for d in (Q(1, 3), 2, 13))
    print("Independent calibrations give (A,B,W,U)=(1,1,6,18).")
    print("Depths 2 and 3, shared roots, sign errors and degenerate examples passed.")


def grid():
    cases = mixed = scales = 0
    sides = {-1: 0, 0: 0, 1: 0}
    for a, b, h in product(
        map(Q, ("1/10", "1/2", "1", "3", "4")),
        map(Q, ("0", "1/3", "1", "2", "5")),
        map(Q, ("1/5", "1/2", "1", "2", "3", "10")),
    ):
        w = a*h*h+b*h
        assert balanced(a, b, w, 0, h)
        slope = 1/(h*(2*a*h+b))
        prev = Q(0)
        for gap in map(Q, ("0", "1", "1/2", "1/10", "1/100", "1/1000", "1/10000")):
            d = h+gap
            u = d*(a*d*d + b*d - w)
            assert u >= 0 and (u == 0) == (gap == 0)
            assert u == d*(a*(d+h)+b)*gap
            assert balanced(a, b, w, u, d)
            assert polynomial(a, b, w, u, d) == 0
            assert a*u - b*w == (a*d+b)*(a*d*d-w)
            if b > 0:
                z = w/b
                assert u-a*z**3 == (d-z)*(a*(d*d+d*z+z*z)+b*d)
                assert (u < a*z**3) == (w-b*d > 0)
            sides[int(a*u > b*w)-int(a*u < b*w)] += 1
            if u:
                mixed += 1
                assert prev < gap/u < slope
                prev = gap/u
            for scale in (Q(1, 7), Q(1), Q(10, 3)):
                for trial in (d, d + Q(1, 10)):
                    x = tuple(scale*c for c in (a, b, w, u))
                    assert balanced(*x, trial) == balanced(a, b, w, u, trial)
                    assert polynomial(*x, trial) == scale*polynomial(a, b, w, u, trial)
                    scales += 1
            cases += 1
    assert all(sides.values())
    print(f"{cases} exact depth pairs including {mixed} positive shifts.")
    print(f"{scales} scaled comparisons at roots and nonroots.")
    print(f"Cases below, at and above the wind-only depth: {tuple(sides.values())}.")


def illustrative_scale():
    # Printed illustrative SI values, not observations. The text gives km for lengths.
    a, b, w, u = nv(5*10**6, 10**7, 10**6, 1000, Q(1, 5), Q(1, 10000), Q(1, 10000),
                    Q(1, 100), 1000, Q(1, 100000))
    assert (a, b, w, u) == (100, 5000, 10**7, 5*10**8)
    r2 = w/a
    assert a*u == b*w and r2 == 100000 and u == b*r2
    # Rational brackets from the uncleared residual are independent of the formula.
    def bracket(m):
        left, right = Q(1), Q(1000)
        def residual(d):
            return a*d*d + b*d - w - m/d
        assert residual(left) < 0 < residual(right)
        for _ in range(110):
            mid = (left+right)/2
            if residual(mid) < 0:
                left = mid
            else:
                right = mid
        assert residual(left) < 0 <= residual(right)
        return left, right
    # Move the mixing coefficient 1% either side of the cancelling value.
    lower = bracket(u*Q(99, 100))
    upper = bracket(u*Q(101, 100))
    assert lower[1]**2 < r2 < upper[0]**2
    with localcontext() as ctx:
        ctx.prec = 55
        wind = Decimal(100000).sqrt()
        alpha = Decimal(5000)/(2*Decimal(100)*wind)
        h = wind/((1 + alpha**2).sqrt() + alpha)
        assert Q(h) > bracket(0)[0] and Q(h) < bracket(0)[1]
        assert Q(wind) > bracket(u)[0] and Q(wind) < bracket(u)[1]
        assert wind-h < Decimal(int(u))/(h*(200*h+5000))
        print(f"Rounded SI parameters: A={a}, B={b}, W={w}, U={u}, A U = B W.")
        print(f"Wind-only and fully balanced depth = {wind:.10f} m.")
        print(f"Unmixed eddy depth = {h:.10f} m. Difference = {wind-h:.10f} m.")
        print(f"Matched mixing and return = {5000*wind/10**6:.10f} Sv each.")
        def dec(x):
            return Decimal(x.numerator)/Decimal(x.denominator)
        print(f"Mixing at 99% and 101% gives {dec(lower[1]):.10f} m and {dec(upper[0]):.10f} m.")
        print(f"Alpha = {alpha:.10f}. Half actual unmixed return/wind = {5000*h/(2*10**7):.10f}.")
        print(f"Finite upper bound on the depth change = {Decimal(int(u))/(h*(200*h+5000)):.10f} m.")


if __name__ == "__main__":
    examples()
    grid()
    illustrative_scale()
