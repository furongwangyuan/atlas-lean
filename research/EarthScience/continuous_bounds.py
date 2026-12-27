"""Certified bounds for all shared interval grids at fit 10, amounts 5,20,40.

See ContinuousBounds.md. Uses only the Python standard library.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import Box, UNIT, ceil_div, enc
from grid_example import band, log_ratio, partial


ZERO = enc(0)


def measures(m):
    """Enclose masses and first moments for centroid and endpoint laws."""
    assert 32 <= m <= 16384
    indices = [i for i in range(m) if 2048*(m-i) >= m] + [m]
    return from_mesh(indices, m)


def from_mesh(indices, m):
    assert indices[0] == 0 and indices[-1] == m
    assert all(i < j for i, j in zip(indices, indices[1:]))
    xs = [Q(i, m) for i in indices]
    ys = [x**4 for x in xs]
    tail = [(enc(1), band(10))]
    for x in xs[1:-1]:
        k = log_ratio(1/x)*Q(2, 5)
        tail.append((partial(k, 0), partial(k, 10)))
    tail.append((ZERO, ZERO))
    centroids = []
    weights = [ZERO]*len(ys)
    for i, (a, b) in enumerate(zip(ys, ys[1:])):
        g = tail[i][0]-tail[i+1][0]
        h = tail[i][1]-tail[i+1][1]
        assert ZERO < g and a*g < h < b*g
        centroids.append((g, h))
        weights[i] = weights[i] + (b*g - h)/(b-a)
        weights[i+1] = weights[i+1] + (h - a*g)/(b-a)
    endpoints = [(g, y*g) for g, y in zip(weights, ys)]
    for atoms in (centroids, endpoints):
        assert all(ZERO < g for g, _ in atoms)
        mass = sum(g for g, _ in atoms)
        moment = sum(h for _, h in atoms)
        assert mass.lo <= UNIT <= mass.hi
        assert moment.lo <= band(10).hi and band(10).lo <= moment.hi
    return indices, centroids, endpoints


def prefix(atoms, total_moment=None):
    """Rows are the four scaled bounds on cumulative mass and moment."""
    g, h = ZERO, ZERO
    result = [(0, 0, 0, 0)]
    for mass, part in atoms:
        g, h = g+mass, h+part
        result.append((g.lo, g.hi, h.lo, h.hi))
    # A small cut near zero can amplify interval width in the forward
    # weights. Intersect each prefix with the exact total minus its suffix.
    g, h = enc(1), band(10) if total_moment is None else enc(total_moment)
    for i in range(len(atoms), -1, -1):
        a, b, s, t = result[i]
        a, b = max(a, g.lo), min(b, g.hi)
        s, t = max(s, h.lo), min(t, h.hi)
        assert a <= b and s <= t
        result[i] = a, b, s, t
        if i:
            g, h = g-atoms[i-1][0], h-atoms[i-1][1]
    for i in range(len(atoms)):
        assert result[i][1] < result[i+1][0] and result[i][3] <= result[i+1][2], i
    return result


def cost(before, after):
    """Interval for -m F(h/m) in units of 10^(-50)."""
    a = after[0]-before[1]
    b = after[1]-before[0]
    s = after[2]-before[3]
    t = after[3]-before[2]
    assert 0 < a <= b and 0 <= s <= t, (a, b, s, t)
    hi = isqrt(b*t)
    upper = hi + int(hi*hi < b*t) - s*s//b - s**4//b**3
    lower = isqrt(a*s) - ceil_div(t*t, a) - ceil_div(t**4, a**3)
    return lower, upper


def optimize(atoms, n, exhaustive=False, total_moment=None):
    """Enclose the ordered segmentation optimum using Monge row searches."""
    data = prefix(atoms, total_moment)
    size = len(atoms)
    assert 1 <= n <= size
    prior = {0: (0, 0)}
    back = [{}]
    probes = 0

    for step in range(1, n+1):
        current = {}
        back.append({})

        def search(left, right, first, last):
            nonlocal probes
            if left > right:
                return
            j = (left + right)//2
            trials = []
            for i in range(first, min(last+1, j)):
                a, b = prior[i]
                lo, hi = cost(data[i], data[j])
                trials.append((a+lo, b+hi, i))
            probes += len(trials)
            low = min(x[0] for x in trials)
            _, high, selected = min(trials, key=lambda x: x[1])
            current[j] = low, high
            back[step][j] = selected
            # Every potential exact minimizer has lower endpoint <= high.
            # Never assume that the rounded lower bounds are themselves Monge.
            if exhaustive:
                lmax, rmin = last, first
            else:
                lmax = next(i for lo, _, i in reversed(trials) if lo <= high)
                rmin = next(i for lo, _, i in trials if lo <= high)
            search(left, j-1, first, lmax)
            search(j+1, right, rmin, last)

        search(step, size-n+step, min(prior), max(prior))
        prior = current
    j = size
    cuts = []
    incumbent = ZERO
    for step in range(n, 0, -1):
        i = back[step][j]
        incumbent = incumbent + Box(*cost(data[i], data[j]))
        cuts.append(i)
        j = i
    result = Box(*prior[size])
    assert j == 0 and incumbent.hi == result.hi and incumbent.lo >= result.lo
    return result, cuts[-2::-1], probes


def solve(m, n, cross_check=False):
    indices, centers, ends = measures(m)
    return bound(indices, centers, ends, m, n, cross_check)


def bound(indices, centers, ends, m, n, cross_check=False):
    exact = band(20)+band(40)-band(5)
    values = []
    for atoms, name in ((ends, 'endpoint'), (centers, 'centroid')):
        interval, cuts, probes = optimize(atoms, n)
        if cross_check:
            ref, other, _ = optimize(atoms, n, True)
            assert ref.ends() == interval.ends() and other == cuts
        values.append(exact+interval)
        print(name, 'atoms', len(atoms), 'evaluated transitions', probes,
              'objective', values[-1].display(13), flush=True)
    lo, hi = values[0].lo, values[1].hi
    assert lo < hi
    print('Continuous infimum between', enc(Q(lo, UNIT)).display(13),
          'and', enc(Q(hi, UNIT)).display(13))
    if lo > 0:
        print('Upper excess in percent at most', enc(Q(100*(hi-lo), lo)).display(6))
    print('Feasible cuts as numerators of exp(-5k/2), denominator', m)
    print(','.join(str(indices[i]) for i in cuts))
    return Box(lo, hi)


if __name__ == '__main__':
    if len(sys.argv) == 1:
        solve(64, 8, True)
        solve(1024, 64)
    elif len(sys.argv) == 3:
        m, n = map(int, sys.argv[1:])
        solve(m, n, m <= 96)
    else:
        raise SystemExit('Usage: python3 continuous_bounds.py [mesh_size bins]')
