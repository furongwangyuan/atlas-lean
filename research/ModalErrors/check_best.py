"""Exhaustively check the optimal supports on the first twelve odd modes."""

from fractions import Fraction as F
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def weight(j):
    return F(1, (2*j+1)**2)


def total(indices):
    return sum(map(weight, indices), F())


def check(n):
    count, thresholds = 0, 0
    for m in range(n//2+1):
        prefix = tuple(range(m))
        losses = []
        for s in combinations(range(n), m):
            k = len(set(s).difference(prefix))
            loss = total(prefix) - total(s)
            assert loss >= 0 and (loss == 0) == (s == prefix)
            losses.append((loss, s, k))
            count += 1
        previous = None
        for k in range(m+1):
            penalty = sum((weight(m-k+j)-weight(m+j) for j in range(k)), F())
            alternative = tuple(range(m-k)) + tuple(range(m, m+k))
            candidates = [e for e in losses if e[2] >= k]
            best = min(e[0] for e in candidates)
            assert best == penalty
            assert [e[1] for e in candidates if e[0] == best] == [alternative]
            if k:
                assert penalty > previous
                assert penalty - previous == weight(m-k) - weight(m+k-1)
                assert penalty >= k*(weight(m-1)-weight(m))
            previous = penalty
            thresholds += 1
    assert count == sum(comb(n, m) for m in range(n//2+1))
    print(count, "supports and", thresholds, "thresholds verified")
    print("Penalty for m=4 and k=2:", total((2,3))-total((4,5)))


if __name__ == "__main__":
    check(12)
