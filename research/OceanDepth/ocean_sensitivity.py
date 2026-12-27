#!/usr/bin/env python3
"""Check the examples and finite inequalities in Sensitivity.md using fractions."""

from fractions import Fraction as F
from itertools import product


def sign(x):
    return (x > 0) - (x < 0)


def check_balance(law):
    A, B, W, U, d = law
    assert d > 0 and min(A, B, W, U) >= 0
    a, b, w, u = A * d**2, B * d, W, U / d
    assert a + b == w + u > 0
    margin = A * W**3 - B**3 * U
    assert margin == (W - b) * (A * (W**2 + W * b + b**2) + B**3 * d)
    assert sign(W - b) == sign(margin)
    gap = A * U - B * W
    assert gap == (A * d + B) * (a - W)
    for z in (F(1, 2), F(2)):
        trial = z * d
        residual = (A * trial**2 + B * trial) / z - z * (W + U / trial)
        assert residual == (z - 1) * (a - W)
        assert sign(residual) == sign(z - 1) * sign(gap)
    J = 2 * a + b + u
    depth = (-a / J, -b / J, w / J, u / J)
    # Differentiate the cleared cubic instead of the flux residual used in the text.
    slope = 3 * a + 2 * b - W
    assert slope > 0
    forces = (A * d**3, B * d**2, -W * d, -U)
    assert all(slope * d * x + y == 0 for x, y in zip(depth, forces))
    assert sum(depth) == 0
    assert sum(map(abs, depth)) == 2 * (a + b) / J
    assert F(2, 3) <= sum(map(abs, depth)) <= 2
    assert all(abs(x) <= y for x, y in zip(depth, (F(1, 2), 1, 1, F(1, 2))))
    if W > b:
        assert w > b and u < a and depth[3] < F(1, 3)
    if A:
        north = (1 + 2 * depth[0], *(2 * x for x in depth[1:]))
        assert 0 <= north[0] <= 1 and sum(north) == 1
        assert all(abs(x) <= y for x, y in zip(north, (1, 2, 2, 1)))
        assert sum(map(abs, north)) == 1 + 4 * b / J < 5
    return law


def check_pair(old, new):
    A, B, W, U, d = old
    a, b, w, u, e = new
    shift = w - W + (u - U) / d - (a - A) * d**2 - (b - B) * d
    assert shift == (e - d) * (a * (d + e) + b + u / (d * e))
    assert sign(shift) == sign(e - d)
    P, Q = a * d**2 + b * d, w + u / d
    assert d * Q - e * P == (e - d) * (a * d * e + u / e)
    assert e**3 * P - d**3 * Q == (e - d) * d * (w * d + b * e**2)
    r = e / d
    assert min(r, r**3) <= Q / P <= max(r, r**3)
    assert (Q / P == r) == (r == 1 or a == u == 0)
    assert (Q / P == r**3) == (r == 1 or b == w == 0)
    # Test one-sided depth bounds even if the active terms change.
    limits = ((A, a), (B, b), (w, W), (u, U))
    if all(y or not x for x, y in limits):
        factor = max([F(1)] + [x / y for x, y in limits if y])
        assert r <= factor**2

    # Choose the smallest one-sided factor for the southern sign test, if finite.
    limits = ((A, a), (b, B), (W, w), (u, U))
    if all(y or not x for x, y in limits):
        factor = max([F(1)] + [x / y for x, y in limits if y])
        assert A * W**3 <= factor**4 * a * w**3
        assert b**3 * u <= factor**4 * B**3 * U
        if A * W**3 > factor**8 * B**3 * U:
            assert w > b * e
    if any(bool(x) != bool(y) for x, y in zip(old[:4], new[:4])):
        return 0

    # Compare r with each candidate by raising to its positive integer power.
    factors = [y / x if x else None for x, y in zip(old[:4], new[:4])]
    powers = (2, 1, 0, -1)
    pairs = [(powers[i] - powers[j], factors[j] / factors[i])
             for i in (0, 1) for j in (2, 3) if factors[i] and factors[j]]
    signs = {sign(r**gap - target) for gap, target in pairs}
    assert signs == {0} or {-1, 1} <= signs
    gap = min(g for g, _ in pairs)
    K = max(max(x, 1 / x) for x in factors if x)
    assert max(r, 1 / r)**gap <= K**2
    if A * U >= B * W:
        assert max(r, 1 / r) <= K
        if K > 1 and A * U > B * W:
            assert max(r, 1 / r) < K
    if A:
        ratio = (a / A) * r**2
        assert K**-5 <= ratio <= K**5
        if K > 1:
            assert K**-5 < ratio < K**5
    return 1


def balanced_grid():
    shares = [F(0), F(1, 6), F(1, 2), F(5, 6), F(1)]
    for x, y, d, flow in product(shares, shares, (F(1, 2), F(1), F(3)), (1, 2)):
        yield check_balance((x * flow / d**2, (1 - x) * flow / d,
                             (1 - y) * flow, y * flow * d, d))


def sharp_examples():
    # Single active removal/supply pairs BW, AW, BU and AU.
    for old, K, r in [((0, 1, 1, 0), 2, 4), ((1, 0, 1, 0), 2, 2),
                      ((0, 1, 0, 1), 2, 2), ((1, 0, 0, 1), 8, 4)]:
        A, B, W, U = map(F, old)
        first = check_balance((A, B, W, U, F(1)))
        last = check_balance((A / K, B / K, W * K, U * K, F(r)))
        assert check_pair(first, last) and check_pair(last, first)

    # Worst single-coordinate responses at a fourfold increase.
    for i, old, r in [(0, (1, 0, 1, 0), F(1, 2)), (1, (0, 1, 1, 0), F(1, 4)),
                      (2, (0, 1, 1, 0), F(4)), (3, (0, 1, 0, 1), F(2))]:
        base = list(map(F, old))
        first = check_balance((*base, F(1)))
        base[i] *= 4
        last = check_balance((*base, r))
        assert check_pair(first, last)

    # Fit rational depths approaching the sharper mixing limit for c = 8.
    c, d = F(8), F(1)
    beta = 1 / (2 * c)
    for j in (1, 2, 3, 8):
        e = 2 - F(1, 10**j)
        W = (c - e**3) / (c * (1 - beta) + beta * e**2 - e)
        B = beta * W
        U = 1 + B - W
        first = check_balance((F(1), B, W, U, d))
        last = check_balance((F(1), B, W, c * U, e))
        assert check_pair(first, last) and 0 < W < 1 and W > B * e
        assert c * U / e**3 - U / d**3 == (e - d) * (W * e + d * (W - B * e)) / (d * e)**2
        assert 1 < (e / d)**3 < c

    # Positive northern and southern transports throughout each uncertainty box.
    for K in (F(3, 2), F(2), F(5)):
        for j in (1, 2, 3, 8):
            r = K**2 - F(1, 10**j)
            eta = K**-8
            c = (1 - r / K**2) / (r**2 - r / K**2 + eta * (1 - 1 / r))
            B, W, U = 1 - c, 1 - eta * c, eta * c
            first = check_balance((c, B, W, U, F(1)))
            last = check_balance((K * c, B / K, K * W, K * U, r))
            for A, B, W, U, d in (first, last):
                assert min(A, B, W, U, W - B * d) > 0
                assert A * W**3 > K**8 * B**3 * U
            assert check_pair(first, last) and check_pair(last, first)
            if K == 2 and j == 2:
                assert K * r**2 == F(159201, 5000)
                print(f"K = {K}, depth ratio = {r}, northern ratio = {K * r**2}")


def sign_examples():
    # Vary A alone, keeping all other coefficients fixed.
    d, e, W = F(2), F(1), F(3)
    for B, U in product(map(F, (0, 1)), repeat=2):
        A, a = ((W + U / x - B * x) / x**2 for x in (d, e))
        first = check_balance((A, B, W, U, d))
        last = check_balance((a, B, W, U, e))
        assert check_pair(first, last) and A < a
        gain = a * e**2 - A * d**2
        assert gain == (d - e) * (B + U / (d * e)) >= 0
        assert (gain == 0) == (B == U == 0)

    # B = W = U = 1 at baseline. Choose A so the worst corner has depth e.
    K = F(2)
    for e in (F(1, 5), F(1, 4), F(1, 3)):
        A = K * (1 / K + K / e - K * e) / e**2
        check_balance((A / K, K, 1 / K, K, e))
        assert A > 1
        assert sign(1 / K - K * e) == sign(A - K**8)
        print(f"Baseline A = {A}, worst-corner southern residual = {1 / K - K * e}")


def rounded_inputs():
    # At compensation, squared depths suffice to check both flux equalities.
    A, B, W, U = map(F, (100, 5000, 10**7, 5 * 10**8))
    assert A * U == B * W
    assert A * W**3 / (B**3 * U) == 1600 == 40**2
    for z in (F(1, 2), F(1), F(2)):
        depth_squared = 100000 * z**2
        assert (A / z) * depth_squared == z * W
        assert (B / z) * depth_squared == z * U
    print("Rounded SI inputs, K = 2, exact squared depth endpoints = 25000 and 400000 m².")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are active.")
    grid = list(balanced_grid())
    same = sum(check_pair(old, new) for old, new in product(grid, repeat=2))
    assert (len(grid), same) == (150, 4356)
    print(f"{len(grid)} exact balances, {len(grid)**2} ordered pairs, {same} with shared support.")
    sharp_examples()
    sign_examples()
    rounded_inputs()
    print("All rational checks passed.")


if __name__ == "__main__":
    main()
