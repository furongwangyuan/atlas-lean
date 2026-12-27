"""Certify the first three shared-grid partitions by reverse shortest paths.

Run python3 -IB runner_up.py. See RunnerUp.md for the objective and proof.
"""

from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import UNIT, enc
from shared_example import band, candidates, costs, solve


def four_paths(rows, n):
    """Return four distinct paths ordered by the sums of lower endpoints."""
    end = len(rows)-1
    assert 2 <= n < end and comb(end-1, n-1) >= 4
    # best[s][i] gives the minimum price and first move from i to end in s edges.
    best = [{end: (0, None)}]
    for s in range(1, n+1):
        layer = {}
        for i in range(n-s, end-s+1):
            layer[i] = min((rows[j][i].lo + price, j)
                           for j, (price, _) in best[s-1].items() if j > i)
        best.append(layer)

    def finish(path):
        while path[-1] != end:
            s = n+1-len(path)
            path = (*path, best[s][path[-1]][1])
        assert len(path) == n+1
        return path

    ranked = [(best[n][0][0], finish((0,)))]
    while len(ranked) < 4:
        # Every remaining path first leaves the tree of excluded prefixes
        # at a unique edge. The entire suffix after that edge is unrestricted.
        blocked = {}
        for _, path in ranked:
            for depth in range(n):
                blocked.setdefault(path[:depth+1], set()).add(path[depth+1])
        least = None
        for prefix, forbidden in blocked.items():
            base = sum(rows[j][i].lo for i, j in zip(prefix, prefix[1:]))
            i = prefix[-1]
            for j, (tail, _) in best[n-len(prefix)].items():
                if j > i and j not in forbidden:
                    value = base + rows[j][i].lo + tail
                    if least is None or value < least[0]:
                        least = value, (*prefix, j)
        assert least is not None
        ranked.append((least[0], finish(least[1])))
    assert len({path for _, path in ranked}) == 4
    return ranked


def test_small():
    """Compare to exhaustive search, including negative edges and ties."""
    for m in (1, 3, 11, 53):
        rows = [[enc((7*i + 13*j + i*j) % m - m//2) for i in range(j)]
                for j in range(8)]
        for n in range(2, 7):
            exact = []
            for cuts in combinations(range(1, 7), n-1):
                path = (0, *cuts, 7)
                value = sum(rows[j][i].lo for i, j in zip(path, path[1:]))
                exact.append((value, path))
            ranked = four_paths(rows, n)
            assert [v for v, _ in ranked] == sorted(v for v, _ in exact)[:4]
            assert all(entry in exact for entry in ranked)


def certify(n):
    points, _ = candidates(n)
    assert len(points) == 5*(n-1)-1
    rows = costs(points)
    ranked = four_paths(rows, n)
    chosen, score, lead = solve(n, rows)
    assert chosen == list(ranked[0][1][1:-1])
    assert lead == Fraction(ranked[1][0]-score.hi, UNIT)
    constant = -band(5) + band(20) + band(40)
    print('Bins', n, 'interior cuts available', len(points))
    print('Best interior ranks', ','.join(map(str, chosen)))
    previous = None
    for rank in range(1, 4):
        lower, path = ranked[rank-1]
        value = sum(rows[j][i] for i, j in zip(path, path[1:]))
        # The next lower endpoint bounds every path still unchosen.
        assert value.lo == lower and value.hi < ranked[rank][0]
        print('Rank', rank, 'sum of absolute errors', (value+constant).display(19))
        if previous is not None:
            changes = [(i, a, b) for i, (a, b) in enumerate(zip(ranked[0][1], path))
                       if a != b]
            gap = value-previous
            assert enc(0) < gap
            if n == 64 and rank == 2:
                assert gap < Fraction(1, 10**9)
            print('  From best (position, old rank, new rank)', changes)
            print('  Gap above preceding partition', gap.display(19))
        previous = value


if __name__ == '__main__':
    test_small()
    certify(16)
    certify(64)
