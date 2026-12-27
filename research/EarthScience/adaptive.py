"""Compare uniform and two-stage transmission grids for a Malkmus band."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import Box, PI, UNIT, enc
from grid_example import band, cumulative, evaluate


def root_floor(z):
    assert z >= 0
    lo, hi = 0, 1 << ((z.bit_length()+2) // 3)
    while lo + 1 < hi:
        mid = (lo+hi) // 2
        if mid**3 <= z:
            lo = mid
        else:
            hi = mid
    assert lo**3 <= z < (lo+1)**3
    return lo


def cube_root(x):
    lo, hi = x.lo * UNIT**2, x.hi * UNIT**2
    h = root_floor(hi)
    return Box(root_floor(lo), h + int(h**3 < hi))


def asymptotic_optimum():
    # S=1, B=1/100, u=10.
    r = (1 + enc(8000)/PI).sqrt()
    return enc(3).sqrt() * 10000 * band(20) / (r*r*r)


@lru_cache(maxsize=None)
def blocks(j):
    """Exact enclosures of (mass * length^2)^(1/3) for j equal blocks."""
    weights = []
    total = enc(0)
    for i in range(j):
        m = cumulative(Q(i, j), 0) - cumulative(Q(i+1, j), 0)
        assert enc(0) < m
        total = total + m
        weights.append(cube_root(m / (j*j)))
    assert total.lo <= UNIT <= total.hi
    return weights


def allocate(n, j):
    """Use largest remainders and a deterministic tie break at this finite n."""
    assert 1 <= j <= n
    w = [v.lo + v.hi for v in blocks(j)]
    assert all(x > 0 for x in w)
    counts, rem = map(list, zip(*(divmod(n*x, sum(w)) for x in w)))
    order = sorted(range(j), key=lambda i: (-rem[i], i))
    for i in order[:n - sum(counts)]:
        counts[i] += 1
    assert min(counts) > 0 and sum(counts) == n
    return counts


def error(counts):
    j = len(counts)
    cuts = [Q(0)]
    for i, r in enumerate(counts):
        cuts.extend(Q(i*r + k, j*r) for k in range(1, r+1))
    assert len(cuts) == sum(counts)+1 and cuts[-1] == 1
    frozen = enc(0)
    cap = enc(0)
    for a, b in zip(cuts, cuts[1:]):
        assert a < b
        g = cumulative(a, 0) - cumulative(b, 0)
        h = cumulative(a, 10) - cumulative(b, 10)
        assert enc(0) < g and a*g < h < b*g
        frozen = frozen + h*h/g
        cap = cap + (b-a)**2 * g / 4
    gap = band(20) - frozen
    assert enc(0) < gap < cap
    return gap


def main():
    opt = asymptotic_optimum()
    print('S=1, B=1/100, u=10, v=20')
    print('Limiting coefficient of optimal partitions', opt.display())
    last = enc(Q(1, 12))
    for j in (1, 2, 4, 8, 16, 32):
        w = sum(blocks(j))
        approx = w*w*w / 12
        if j > 1:
            assert opt < approx < last
        else:
            assert approx.lo <= last.lo <= last.hi <= approx.hi
        print('Fixed blocks', j, 'ideal limiting coefficient', approx.display())
        last = approx
    print('n | j | counts from low to high | error | n² error | percent reduction')
    for n in (16, 32, 64, 100):
        uniform = evaluate(n)[1]
        for j in (2, 4, 8, 16, 32):
            if 3*j > n:
                continue
            counts = allocate(n, j)
            gap = error(counts)
            reduction = 100 * (uniform-gap) / uniform
            print(n, j, ','.join(map(str, counts)), gap.display(),
                  (n*n*gap).display(), reduction.display(6), sep=' | ')


if __name__ == '__main__':
    main()
