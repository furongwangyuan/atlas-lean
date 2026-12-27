#!/usr/bin/env python3
"""Exact regression cases for Advection.md, using only the standard library."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import factorial, floor


def moments(c):
    assert c and sum(c.values()) == 1 and min(c.values()) > 0
    mu = sum(m * w for m, w in c.items())
    variance = sum(w * (m - mu)**2 for m, w in c.items())
    return mu, variance


def physical_example():
    h = 100
    steps = (50, 100, 150)
    for sign in (1, -1):
        a = Q(sign, 2)
        mass = {0: Q(1)}
        wave = list(map(Q, (2, 1, 0, 1)))
        accumulated = Q(0)
        rates = []
        for dt in steps:
            p = abs(a) * dt / h
            c = {0: 1 - p, -sign: p}
            mu, v = moments(c)
            assert mu == -a * dt / h and v == p * (1 - p)
            rates.append(h**2 * v / (2 * dt))
            accumulated += h**2 * v
            # Each index j reads j + m, so mass from j moves to j - m.
            new = Counter()
            for j, amount in mass.items():
                for m, w in c.items():
                    new[j - m] += w * amount
            mass = new
            old = wave
            wave = [sum(w * old[(j + m) % 4] for m, w in c.items()) for j in range(4)]
            lost = sum(x**2 - y**2 for x, y in zip(old, wave))
            assert lost == sum(w * z * (old[(j + m) % 4] - old[(j + r) % 4])**2
                               for j in range(4) for m, w in c.items() for r, z in c.items()) / 2
        assert mass == {sign * j: Q(n, 32) for j, n in enumerate((3, 13, 13, 3))}
        mean, variance = moments(mass)
        assert h * mean == a * sum(steps) == sign * 150
        assert h**2 * variance == accumulated == 6250
        assert rates == [Q(75, 4), Q(25, 2), Q(25, 4)]
        assert sum(dt * r for dt, r in zip(steps, rates)) / sum(steps) == Q(125, 12)
        assert sum(rates) / len(rates) == Q(25, 2)
        assert sum(wave) == 4 and sum((x - 1)**2 for x in wave) / 2 == Q(25, 128)
        assert (wave[0] - 1, 1 - wave[1]) == (-Q(5, 16), -sign * Q(5, 16))
    print("Signed pulses: displacement +/-150 m, added variance 6250 m^2.")
    print("Effective diffusivity 125/12 m^2/s. Four-cell energy ratio 25/128.")


def loss(c, cosine):
    """One minus the squared gain, using only rational cos(theta)."""
    width = max(c) - min(c)
    cosines = [Q(1), cosine]
    for _ in range(2, width + 1):
        cosines.append(2 * cosine * cosines[-1] - cosines[-2])
    return sum(p * q * (1 - cosines[abs(i - j)])
               for i, p in c.items() for j, q in c.items())


def grid_domains():
    """Distinguish offsets on the line from indices on a three-cell grid."""
    def update(c, u, j):
        return sum(w * u(j + m) for m, w in c.items())

    signed = {0: Q(3, 2), 3: Q(-1, 2)}

    def step(j):
        return int(j >= 3)

    assert update(signed, step, 0) - update(signed, step, -1) == -Q(1, 2)
    spread = {0: Q(1, 2), 3: Q(1, 2)}
    for c in (signed, spread):
        # Testing the three unit pulses checks the entire periodic operator.
        for r in range(3):
            def pulse(j, active=r):
                return int(j % 3 == active)

            assert all(update(c, pulse, j) == pulse(j) for j in range(3))

    # The two nonconstant three-cell modes have cosine -1/2.
    assert moments(spread) == (Q(3, 2), Q(9, 4))
    assert loss(spread, -Q(1, 2)) == 0
    assert loss(spread, Q(0)) == Q(1, 2)  # pi/2 is incompatible with period three.

    near = {-1: Q(1, 2), 0: Q(1, 2)}
    mu, variance = moments(near)
    line = update(near, lambda j: j**2, 0)
    wrapped = update(near, lambda j: (j % 3)**2, 0)
    assert line - mu**2 == variance == Q(1, 4)
    assert wrapped - mu**2 == Q(7, 4)
    print("Three-cell aliasing, mode loss and the quadratic seam passed.")


def half_turn():
    # Each law places six equal atoms on seven possible offsets.
    # For cos(theta) >= 7/8 > cos(pi/6), all diameters through six qualify.
    tests = [(-Q(1), 1), (Q(0), 2), (Q(1, 2), 3), (Q(7, 8), 6), (Q(31, 32), 6)]
    count = 0
    for atoms in combinations_with_replacement(range(-3, 4), 6):
        c = {m: Q(n, 6) for m, n in Counter(atoms).items()}
        mu, v = moments(c)
        # A cubic tests both the curvature term and the signed Taylor remainder.
        h, x = Q(3, 7), Q(-2, 5)
        y = x + h * mu
        remainder = sum(w * (x + h * m)**3 for m, w in c.items()) - y**3 - 3 * y * h**2 * v
        assert remainder == h**3 * sum(w * (m - mu)**3 for m, w in c.items())
        assert abs(remainder) <= h**3 * sum(w * abs(m - mu)**3 for m, w in c.items())
        k = floor(mu)
        t = mu - k
        M = sum(w for m, w in c.items() if m not in (k, k + 1))
        L = sum((k - m) * w for m, w in c.items() if m < k)
        R = sum((m - k - 1) * w for m, w in c.items() if m > k + 1)
        best = t * (1 - t)
        assert v >= best + 2 * M
        deviation = sum(w * abs(m - mu) for m, w in c.items())
        assert deviation == 2 * (best + (1 - t) * L + t * R)
        for cosine, max_diameter in tests:
            if max(c) - min(c) > max_diameter:
                continue
            scaled = loss(c, cosine) / (2 * (1 - cosine))
            assert scaled >= deviation / 2 >= best + min(t, 1 - t) * M
            assert (scaled == best) == (M == 0)
            count += 1
    print(f"Half-turn bound and equality criterion: {count} exact comparisons.")


def threshold():
    for n in range(2, 66):
        p = Q(1, n)
        for sign in (-1, 1):
            near = {0: 1 - p, sign: p}
            wide = {0: 1 - p / 2, 2 * sign: p / 2}
            assert moments(near)[0] == moments(wide)[0] == sign * p
            # Sharp mass penalty at diameter times phase equal to pi.
            assert loss(wide, Q(0)) == 2 * (p * (1 - p) + p * (p / 2))
            # Just beyond the threshold, cos(theta) = -p.
            assert loss(wide, -p) / loss(near, -p) == 1 - p / 2 < 1
    print("Sharp mass penalty and threshold reversal: 128 signed cases.")


def relative(c, L, r):
    """Return a sufficient equality certificate at theta = r*pi/L and mean -1/2.

    Write the relative response as powers of z = exp(i*pi/(2L)). Reducing
    by z^(2L) = -1 certifies all the equalities below without trigonometry.
    """
    assert moments(c)[0] == -Q(1, 2)
    coeff = [Q(0)] * (2 * L)
    for m, w in c.items():
        q, j = divmod((2 * m + 1) * r, 2 * L)
        coeff[j] += -w if q % 2 else w
    return coeff


def finite_waves():
    near = {-1: Q(1, 2), 0: Q(1, 2)}
    for L in range(5, 32, 2):
        wide = {(-1 - L) // 2: Q(1, 2), (-1 + L) // 2: Q(1, 2)}
        mixed = {m: Q(1, 4) for m in (*wide, *near)}
        assert moments(wide)[1] == L**2 * moments(near)[1]
        assert moments(mixed)[1] == Q(L**2 + 1, 8)
        for r, gain in ((1, 0), (2, -1), (4, 1)):
            target = [Q(gain)] + [Q(0)] * (2 * L - 1)
            assert relative(wide, L, r) == target
            adjacent = [Q(0)] * (2 * L)
            adjacent[r], adjacent[-r] = Q(1, 2), -Q(1, 2)
            assert relative(near, L, r) == adjacent
            assert relative(mixed, L, r) == [(x + y) / 2 for x, y in zip(target, adjacent)]
    print("Half-step relative gains 0, -1, +1 for all odd diameters 5 through 31.")


def short_steps():
    # Enclose exp(-3) by cubing alternating-series bounds for exp(-1).
    def partial(n):
        return sum(Q((-1)**k, factorial(k)) for k in range(n + 1))
    lo, hi = partial(13)**3, partial(12)**3
    assert Q(49787, 10**6) < lo < hi < Q(49788, 10**6)
    p = Q(3, 200)
    per_step = (1 - p)**2 + p**2
    assert per_step == Q(19409, 20000)
    assert Q(49809, 10**6) < per_step**100 < Q(49810, 10**6)
    print("Four-cell energy: (0.049809, 0.049810) at 100 steps.")
    print("Short-step limit exp(-3) lies in (0.049787, 0.049788).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    grid_domains()
    physical_example()
    half_turn()
    threshold()
    finite_waves()
    short_steps()
    print("All rational checks passed.")
