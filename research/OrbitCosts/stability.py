"""Exact rational checks of the normalized endpoint stability inequalities.

Each endpoint is represented by x squared and y. The sign of x cancels
from every tested formula. No floating-point square roots are needed.
"""

from fractions import Fraction as F
from itertools import product


def sign(value):
    return (value > 0) - (value < 0)


def compare(a, b, c, d):
    """Return the sign of sqrt(a)+sqrt(b)-sqrt(c)-sqrt(d) exactly."""
    assert min(a, b, c, d) >= 0
    h = (a + b) - (c + d)
    if h < 0:
        return -compare(c, d, a, b)
    # Both sides of h + 2 sqrt(ab) >= 2 sqrt(cd) are nonnegative.
    rhs = 4 * c * d - h**2 - 4 * a * b
    if rhs < 0:
        return 1
    return sign(16 * h**2 * a * b - rhs**2)


def parameters(t):
    """Rational points on 2/H² - B² = 1 from B = 1 + t(1/H - 1)."""
    t = F(t)
    u = 2 * (t - 2) / (t**2 - 2)
    H, B = 1 / (1 - u), 1 - t * u
    a = B**2
    R = 1 / a
    assert 1 < H and 0 < B < 1 and a * H < B
    assert H**2 == 2 * R / (1 + R)
    return R, H, B


def check_point(R, H, B, y, excess):
    R, H, B, y, excess = map(F, (R, H, B, y, excess))
    a, r, lam = 1 / R, 1 / H, H**2 / 4
    x2 = max(F(0), 2 * (1 - a) - (1 - a**2) * y**2) + excess
    w = x2 + (1 - a**2) * y**2 - 2 * (1 - a)
    assert min(w, x2) == excess
    p2, q2 = x2 + (y - 1)**2, w + (B - y / R)**2
    p0, q0, delta = H - 1, B - H / R, y - H
    optimum = p0 + q0
    weight = (1 - lam) * x2 + lam * w
    assert p2 - (H - r * y)**2 == weight
    assert q2 - (q0 + delta)**2 == x2 + 2 * (1 + a) * (H - B) * delta
    target = optimum + (r + a) * abs(delta)
    status = compare(p2, q2, target**2, 0)
    assert status == int(x2 != 0 or abs(y) != H)
    if delta >= 0:
        right = optimum + 2 * delta
        assert compare(p2, q2, right**2, 0) == int(x2 != 0 or delta != 0)
        if x2 == 0:
            upper = right + (1 + a) * (H - B)
            assert compare(p2, q2, upper**2, 0) < 0
    # Use the exact gap as the budget. L <= gap * (2v + gap) is
    # equivalent to cost >= (optimum - v) + sqrt(v^2 + L).
    L1 = weight + (r * delta)**2
    L2 = w + (a * delta)**2
    assert compare(p2, q2, q0**2, p0**2 + L1) >= 0
    assert compare(p2, q2, p0**2, q0**2 + L2) >= 0
    if not delta:
        assert w == x2
        upper = optimum + (1 / (2 * p0) + 1 / (2 * q0)) * x2
        assert compare(p2, q2, upper**2, 0) <= 0
    return status == 0


def main():
    if not __debug__:
        raise RuntimeError("The checks require assertions to be enabled.")
    for a, b, c, d in product(range(7), repeat=4):
        assert compare(a*a, b*b, c*c, d*d) == sign(a+b-c-d)
    slopes = [2 + F(1, 10**n) for n in (12, 6, 3)]
    slopes += [F("2.25"), F("2.5"), F(8, 3), F(3), F("3.25"), F("3.4"),
               F("3.41421356237")]
    excesses = [F(0), F(1, 10**24), F(1, 10**8), F(1, 9), F(1), F(10**12)]
    count = equalities = 0
    for t in slopes:
        R, H, B = parameters(t)
        offsets = [F(1, 10**12), F(1, 1000), F(1, 4)]
        ys = {F(k, 4)*H for k in range(-12, 13)}
        ys.update(s * H + u * d for s, u, d in product((-1, 1), (-1, 1), offsets))
        ys.update({F(-10**12), F(10**12), F(1), B * R})
        for y, e in product(sorted(ys), excesses):
            equalities += check_point(R, H, B, y, e)
            count += 1
    assert equalities == 2 * len(slopes)
    print(f"Exact comparisons verified on {7**4} nonnegative integer-root examples.")
    print(f"{len(slopes)} ratios, {count} feasible pairs (x²,y), "
          f"{equalities} sharp equalities.")
    print("Passed the signed bound, right bound, two radial estimates and axis tests.")


if __name__ == "__main__":
    main()
