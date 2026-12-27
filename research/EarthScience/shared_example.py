"""Certify the best shared grid on a finite union of five sets of cuts.

Minimize the sum of the three absolute transmission errors at v=5,20,40
using S=1, B=1/100 and u=10. Only the candidate set restricts the cuts.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import UNIT, enc
from grid_example import band, log_ratio
from quantile_example import error, integral_below, model, quantile

AMOUNTS = (5, 20, 40)


def candidates(n):
    """Merge any identical uniform cuts using their rational exp(-10k)."""
    cuts, groups = {}, {}
    for w in (Q(5, 2), Q(10)):
        name = 'uniform ' + str(w)
        groups[name] = []
        for i in range(1, n):
            y = Q(n-i, n)**int(10/w)
            key = ('uniform', y)
            cuts[key] = log_ratio(1/y)/10
            groups[name].append(key)
    for v in AMOUNTS:
        name = 'quantile ' + str(v)
        groups[name] = []
        for i in range(1, n):
            key = (v, i)
            cuts[key] = quantile(Q(i, n), v)
            groups[name].append(key)
    keys = sorted(cuts, key=lambda k: cuts[k].lo)
    points = [cuts[k] for k in keys]
    assert all(a < b for a, b in zip([enc(0), *points], points))
    index = {k: i for i, k in enumerate(keys, 1)}
    return points, {s: [index[k] for k in ks] for s, ks in groups.items()}


def costs(points):
    """Signed frozen terms, with the common exact transmissions omitted."""
    cumulative = [(enc(0), enc(0))]
    for x in points:
        cumulative.append((integral_below(x, 0), integral_below(x, 10)))
    cumulative.append((band(0), band(10)))
    rows = []
    for j, (g, h) in enumerate(cumulative):
        row = []
        for i in range(j):
            mass, part = g-cumulative[i][0], h-cumulative[i][1]
            assert enc(0) < part < mass
            z = part/mass
            row.append(mass*(model(5, z) - model(20, z) - model(40, z)))
        rows.append(row)
    return rows


def solve(n, rows):
    """Keep the two smallest sums of lower endpoints from distinct paths."""
    end = len(rows)-1
    assert 2 <= n < end  # A runner-up requires at least two feasible paths.
    prior = {0: (0, None)}
    parent = [{}]
    for step in range(1, n+1):
        current = {}
        parent.append({})
        for j in range(step, end-(n-step)+1):
            best = second = None
            for i, (first_cost, next_cost) in prior.items():
                if i >= j:
                    break
                edge = rows[j][i].lo
                first = first_cost+edge
                if best is None or first < best:
                    second = best
                    best = first
                    parent[step][j] = i
                elif second is None or first < second:
                    second = first
                if next_cost is not None:
                    other = next_cost+edge
                    if second is None or other < second:
                        second = other
            current[j] = (best, second)
        prior = current
    path = [end]
    for step in range(n, 0, -1):
        path.append(parent[step][path[-1]])
    path.reverse()
    assert path[0] == 0 and len(path) == n+1
    total = sum(rows[j][i] for i, j in zip(path, path[1:]))
    first, second = prior[end]
    assert total.lo == first and total.hi < second
    return path[1:-1], total, Q(second-total.hi, UNIT)


def validate_solver():
    """Compare to exhaustive search for a small signed example."""
    rows = [[enc(Q((11*i-7*j)**2 + 3*i - 2*j, 17)-20) for i in range(j)]
            for j in range(8)]
    for n in (2, 3, 4):
        candidates = []
        for interior in combinations(range(1, 7), n-1):
            path = (0, *interior, 7)
            cost = sum(rows[j][i] for i, j in zip(path, path[1:]))
            candidates.append((cost.lo, cost.hi, list(interior)))
        candidates.sort()
        interior, cost, margin = solve(n, rows)
        assert candidates[0] == (cost.lo, cost.hi, interior)
        assert margin == Q(candidates[1][0]-cost.hi, UNIT)


def compare(n):
    points, groups = candidates(n)
    chosen, score, margin = solve(n, costs(points))
    objective = score - band(5) + band(20) + band(40)
    print('n', n, 'interior candidates', len(points))
    print('Chosen one-based ranks', ','.join(map(str, chosen)))
    print('Certified lower bound on lead over every other partition of the candidates',
          enc(margin).display(16))
    print('Design | abs error at 5 | at 20 | at 40 | sum')
    sums = {}
    for name, ranks in [*groups.items(), ('shared', chosen)]:
        assert len(ranks) == n-1 and ranks == sorted(set(ranks))
        values = [error(v, [points[j-1] for j in ranks]) for v in AMOUNTS]
        total = sum(values)
        sums[name] = total
        print(name, *(x.display(11) for x in values), total.display(11), sep=' | ')
    assert all(objective < val for key, val in sums.items() if key != 'shared')
    assert all(sums['quantile 5'] < sums[key] for key in groups if key != 'quantile 5')
    assert objective.lo <= sums['shared'].hi and sums['shared'].lo <= objective.hi
    for name in groups:
        gain = 100*(sums[name]-objective)/sums[name]
        print('Reduction against', name, 'in percent', gain.display(6))


if __name__ == '__main__':
    validate_solver()
    compare(16)
    compare(64)
