#!/usr/bin/env python3
"""Exact three-variable certificates for the independent boxes in Intervals.md."""

from fractions import Fraction as Q
from itertools import chain, combinations


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def neg(row):
    return tuple(-x for x in row)


def solve(rows, rhs):
    """Three by three rational elimination. Return None for dependent rows."""
    m = [list(map(Q, (*r, b))) for r, b in zip(rows, rhs)]
    for j in range(3):
        i = next((k for k in range(j, 3) if m[k][j]), None)
        if i is None:
            return None
        m[j], m[i] = m[i], m[j]
        m[j] = [x / m[j][j] for x in m[j]]
        for k in range(3):
            if k != j:
                m[k] = [x - m[k][j] * y for x, y in zip(m[k], m[j])]
    return tuple(r[-1] for r in m)


def boxes(depths, winds, depth_errors, wind_error):
    assert len(depths) == len(winds) == len(depth_errors)
    result = []
    for d, w, r in zip(depths, winds, depth_errors):
        lo, hi, low, high = map(Q, (d - r, d + r, w - wind_error, w + wind_error))
        assert 0 < lo <= hi and 0 < low <= high
        result.append((lo, hi, low, high))
    return result


def wind(x, d):
    A, B, U = x
    return A * d**2 + B * d - U / Q(d)


def fits(data, x):
    return min(x) >= 0 and all(wind(x, l) <= H and wind(x, h) >= L
                               for l, h, L, H in data)


def scope_checks():
    # A common endpoint allows all three coefficients to grow without bound.
    overlap = [(1, 2, 4, 4), (2, 3, 4, 4)]
    for t in (0, 1, 1000):
        x = (1 + t, 1 + t, 4 + 12 * t)
        assert fits(overlap, x) and wind(x, 2) == 4
    # Independent stress conversions can mask a shared-calibration contradiction.
    x = (1, 1, Q(1, 2))
    assert fits([(1, 1, 1, 6), (2, 2, 1, 6)], x)
    assert (wind(x, 1), wind(x, 2)) == (Q(3, 2), Q(23, 4))


def unit(j):
    return tuple(Q(k == j) for k in range(3))


def constraints(data):
    # Each entry is a normal and a right side, with sense <=.
    rows = {name: (neg(unit(j)), Q(0)) for j, name in enumerate("ABU")}
    for i, (l, h, L, H) in enumerate(data, 1):
        rows[f"H{i}"] = ((l**3, l**2, -Q(1)), l * H)
        rows[f"L{i}"] = ((-h**3, -h**2, Q(1)), -h * L)
    return rows


def basis(rows, names):
    matrix, rhs = zip(*(rows[name] for name in names))
    return matrix, rhs, solve(matrix, rhs)


def dual(matrix, cost):
    weights = solve(zip(*matrix), cost)
    if weights is None or min(weights) < 0:
        return None
    assert tuple(dot(weights, col) for col in zip(*matrix)) == cost
    return weights


def csv(items):
    return ", ".join(map(str, items))


def certify(data, verbose=False):
    """Find and verify a matching feasible point and dual bound for each extreme."""
    assert len(data) == 3
    rows = constraints(data)
    results = {}
    priority = [("H1", "L2", "H3"), ("L1", "H2", "L3")]
    for names in chain(priority, combinations(rows, 3)):
        if len(results) == 6:
            break
        matrix, rhs, x = basis(rows, names)
        if x is None or not fits(data, x):
            continue
        assert all(dot(row, x) <= b for row, b in rows.values())
        assert all(dot(row, x) == b for row, b in zip(matrix, rhs))
        for j, coeff in enumerate("ABU"):
            for label, cost in (("min", neg(unit(j))), ("max", unit(j))):
                key = label + " " + coeff
                if key in results:
                    continue
                weights = dual(matrix, cost)
                if weights is None:
                    continue
                assert dot(weights, rhs) == dot(cost, x)
                results[key] = x[j]
                if verbose:
                    print(f"{key}: ({csv(names)})  x = ({csv(x)})  weights = ({csv(weights)})")
    if len(results) != 6:
        raise ValueError("Missing a primal/dual pair. No conclusion for this input.")
    return results


def rounding(x, digits, up):
    """Outward rounding without conversion to binary floating point."""
    assert x >= 0
    scale = 10**digits
    n = (-1 if up else 1) * x * scale
    m = (-1 if up else 1) * (n.numerator // n.denominator)
    if not digits:
        return str(m)
    return f"{m // scale}.{m % scale:0{digits}}"


def si_cases():
    depths = (200, 250, 400)
    winds = (2500000, 5500000, 16750000)
    base, alt = (100, 5000, 500000000), (91, 8050, 550000000)
    for r in (Q(1, 2), Q(1)):
        data = boxes(depths, winds, (r,) * 3, 10000)
        assert fits(data, base)
        print(f"SI boxes, depth radius {r} m, wind radius 10000 m^3/s")
        bounds = certify(data, verbose=True)
        assert bounds["min A"] * data[0][0]**3 > bounds["max U"]
        for name, digits in zip("ABU", (3, 2, 0)):
            left = rounding(bounds["min " + name], digits, False)
            right = rounding(bounds["max " + name], digits, True)
            print(f"{name}: [{left}, {right}] outward")
        upper = basis(constraints(data), ("H1", "L2", "H3"))[2]
        lower = basis(constraints(data), ("L1", "H2", "L3"))[2]
        assert lower == (bounds["min A"], bounds["max B"], bounds["max U"])
        if r == Q(1, 2):
            assert upper == (bounds["max A"], bounds["min B"], bounds["min U"])
        else:
            assert upper[1] < 0 == bounds["min B"]
            print("Discarded upper-A corner:", csv(upper))
    data = boxes(depths, winds, (1, 1, 4), 10000)
    assert wind(alt, 400) == 16405000
    assert not fits(boxes(depths, winds, (0, 0, 0), 10000), alt)
    for x, ds in ((base, depths), (alt, (200, 250, 404))):
        assert fits(data, x)
        for d, (l, h, L, H) in zip(ds, data):
            assert l <= d <= h and L <= wind(x, d) <= H
            assert wind(x, d) > x[1] * d
    print("Alternative wind at 404 m:", wind(alt, 404))


def infeasible():
    r = Q(1, 100)
    data = boxes((1, 2, 3), (1, 6, 15), (r,) * 3, r)
    rows = constraints(data)
    names = ("L1", "H2", "L3")
    matrix, rhs, x = basis(rows, names)
    weights = dual(matrix, unit(1))
    assert weights is not None
    bound = dot(weights, rhs)
    assert bound == x[1] == -Q(3452399, 5205417)
    # Add the row -B <= 0 with weight 1 to obtain 0 <= bound < 0.
    assert tuple(dot(weights, col) + z for col, z in zip(zip(*matrix), rows["B"][0])) == (0, 0, 0)
    print(f"Infeasible: ({csv(names)}, B)  weights = ({csv(weights)}, 1)  RHS = {bound}")


def grid():
    """Compare the widths of the three projected intervals at fixed synthetic data."""
    base = (100, 5000, 500000000)
    for name, r, expected in (("exact", Q(0), (294, 294, 294)),
                              ("full", Q(1, 2), (286, 286, 286)),
                              ("clipped", Q(1, 2), (286, 287, 287))):
        widths = []
        for m in range(201, 400):
            ds = (200, m, 400)
            data = boxes(ds, [wind(base, d) for d in ds], (r,) * 3, 10000)
            if name == "clipped":
                data = [(max(Q(200), l), min(Q(400), h), L, H) for l, h, L, H in data]
            assert fits(data, base)
            bounds = certify(data)
            widths.append(tuple(bounds["max " + c] - bounds["min " + c] for c in "ABU"))
        assert len(widths) == 199
        for j, c in enumerate("ABU"):
            ranked = sorted((row[j], m) for m, row in enumerate(widths, 201))
            (first, best), (second, runner) = ranked[:2]
            assert first < second and best == expected[j]
            print(f"{name} {c}: best {best}, next {runner}, width gap {second - first}")


def scaling():
    """A pair of indistinguishable states with every depth box clipped to [200,400]."""
    s = Q(800, 801)
    x = (100, 5000, 500000000)
    y = (x[0] / s**2, x[1] / s, x[2] * s)
    a, c = Q(200), Q(400)
    last = Q(0)
    for z in range(200, 401):
        lo, hi = max(a, z - Q(1, 2)), min(c, z + Q(1, 2))
        d = a / s + (c - a / s) * (z - a) / (c - a)
        assert lo <= s * d <= d <= hi and last < d
        assert d - z == (a / s - a) * (c - z) / (c - a)
        assert z - s * d == (1 - s) * c * (z - a) / (c - a)
        assert wind(x, d) == wind(y, s * d) > x[1] * d == y[1] * s * d
        last = d
    print("Strict order, scaling and positive residuals checked in 201 clipped boxes.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    scope_checks()
    si_cases()
    infeasible()
    grid()
    scaling()
    print("All exact certificates passed.")
