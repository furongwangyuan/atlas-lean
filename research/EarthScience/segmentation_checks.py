"""Stress the interval segmentation routines on small exact rational laws.

Run python3 -IB segmentation_checks.py. The oracle enumerates every partition.
It works directly on rational atom masses and moments, independently of the
rounded prefix sums and interval costs used by continuous_bounds.py.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor, isqrt
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import UNIT, enc
from continuous_bounds import cost, optimize, prefix

SCALE = 10**80
RATIO = SCALE // UNIT
assert RATIO*UNIT == SCALE


def oracle_edge(g, h):
    """Outward integer bounds at 80 decimal places for one exact segment."""
    radicand = g*h*SCALE**2
    root = isqrt(floor(radicand))
    upper = root + int(root**2 < radicand)
    correction = (h**2/g + h**4/g**3)*SCALE
    return root-ceil(correction), upper-floor(correction)


def samples():
    rng = Random(20261227)
    for size in range(1, 10):
        # Every cut gives the same exact score at a constant site.
        for y in (Q(0), Q(1, 2), Q(1)):
            yield [(Q(1, size), y/size)]*size
        if size == 1:
            continue
        for _ in range(24):
            weights = [rng.randrange(1, 19) for _ in range(size)]
            sites = sorted([0, 32] + [rng.randrange(33) for _ in range(size-2)])
            yield [(Q(m, sum(weights)), Q(m*y, 32*sum(weights)))
                   for m, y in zip(weights, sites)]
    # Distinct sites whose scores are nearly equal at the working precision.
    yield [(Q(1, 7), (Q(1, 2) + Q(i, 10**28))/7) for i in range(-3, 4)]


def check_prefix(law, atoms, moment):
    data = prefix(atoms, moment)
    total = [enc(1), enc(moment)]
    tightened = 0
    for i, row in enumerate(data):
        for col in range(2):
            exact = sum(x[col] for x in law[:i])*UNIT
            forward = sum((x[col] for x in atoms[:i]), enc(0))
            reverse = total[col]-sum((x[col] for x in atoms[i:]), enc(0))
            a, b = row[2*col:2*col+2]
            assert a == max(forward.lo, reverse.lo) and b == min(forward.hi, reverse.hi)
            assert a <= exact <= b
            tightened += int(0 < i < len(law) and (a > forward.lo or b < forward.hi))
    edges = {}
    for j in range(1, len(data)):
        for i in range(j):
            g, h = (sum(x[col] for x in law[i:j]) for col in range(2))
            lo, hi = edges[i, j] = oracle_edge(g, h)
            a, b = cost(data[i], data[j])
            assert a*RATIO <= lo <= hi <= b*RATIO
    return edges, tightened


def check(law, atoms, bins=None):
    size = len(law)
    moment = sum(h for _, h in law)
    edges, tightened = check_prefix(law, atoms, moment)
    results = []

    def value(cuts):
        path = (0, *cuts, size)
        return tuple(sum(edges[i, j][k] for i, j in zip(path, path[1:])) for k in (0, 1))

    counts = bins if bins is not None else range(1, size+1)
    for n in counts:
        all_scores = [value(c) for c in combinations(range(1, size), n-1)]
        lower, upper = map(min, zip(*all_scores))
        full, a, nf = optimize(atoms, n, exhaustive=True, total_moment=moment)
        pruned, b, np = optimize(atoms, n, total_moment=moment)
        assert np <= nf and full.lo <= pruned.lo and full.hi <= pruned.hi
        for interval, cuts in ((full, a), (pruned, b)):
            assert len(cuts) == n-1 and cuts == sorted(set(cuts))
            assert all(0 < i < size for i in cuts)
            assert interval.lo*RATIO <= lower <= upper <= interval.hi*RATIO
            assert value(cuts)[1] <= interval.hi*RATIO
        results.append((full, pruned, nf, np, len(all_scores)))
    return results, tightened


def main():
    total = laws = paths = fewer = improved = 0
    for law in samples():
        laws += 1
        size = len(law)
        for wide in (False, True):
            dg = min(g for g, _ in law)/(8*size) if wide else Q(0)
            dh = min((h for _, h in law if h), default=Q(0))/(8*size) if wide else Q(0)
            atoms = [(enc(g).widen(dg), enc(h).widen(dh if h else 0)) for g, h in law]
            runs, narrowed = check(law, atoms)
            improved += narrowed
            for _, _, nf, np, count in runs:
                total += 1
                paths += count
                fewer += int(np < nf)
    assert improved and fewer
    print('Laws', laws, 'segmentation checks', total, 'partitions enumerated', paths)
    print('Interior bounds tightened', improved, 'runs with fewer transitions', fewer)

    # Both enclosures are valid even when the rounded lower bounds differ.
    law = [(Q(m, 24), Q(m*y, 240))
           for m, y in zip((5, 4, 1, 2, 4, 4, 4), (0, 2, 3, 5, 7, 8, 10))]
    atoms = [(enc(g).widen(Q(49, 2400) if i in (0, 3) else 0), enc(h))
             for i, (g, h) in enumerate(law)]
    runs, _ = check(law, atoms, bins=[3])
    full, pruned = runs[0][:2]
    assert full.lo < pruned.lo
    print('Wide-box case passed with different valid lower endpoints')


if __name__ == '__main__':
    main()
