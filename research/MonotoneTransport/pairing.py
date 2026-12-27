"""Exact certificates for paired interpolation. Standard library only."""

from fractions import Fraction as F
from itertools import combinations
from math import prod

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def q(x):
    return x * (x-1)


def weights(s, z):
    z = F(z)
    return tuple(prod((z-y)/(x-y) for y in s if y != x) for x in s)


def certificate(nodes, m):
    """Select an alternating polynomial bounded by one at every available node."""
    for basis in combinations(nodes, m+1):
        def value(z):
            return sum((-1)**i * c for i, c in enumerate(weights(basis, z)))
        if all(abs(value(x)) <= 1 for x in nodes):
            return basis, value
    raise AssertionError("No alternating subset found")


def norm(c):
    return sum(map(abs, c))


def lift(basis, radii, t):
    t = F(t)
    result = {}
    for z, weight in zip(basis, weights(basis, q(t))):
        r = radii[z]
        result[-r] = weight*(1+r-t)/(1+2*r)
        result[r+1] = weight*(t+r)/(1+2*r)
    return result


def test(radii, m, targets):
    """Verify optimality by comparing the lifted norm with its polynomial dual."""
    by_gap = {q(-r): r for r in radii}
    assert len(by_gap) == len(radii) and min(radii) >= 0
    nodes = tuple(sorted(by_gap))
    basis, dual = certificate(nodes, m)
    physical = tuple(x for r in radii for x in (-r, 1+r))
    assert all(abs(dual(q(x))) <= 1 for x in physical)
    for t in targets:
        assert 0 <= t <= 1
        c = lift(basis, by_gap, t)
        for j in range(2*m+2):
            assert sum(w*x**j for x, w in c.items()) == t**j
        assert norm(c.values()) == norm(weights(basis, q(t))) == dual(q(t))
        negative = sum(max(-w, 0) for w in c.values())
        assert norm(c.values()) == 1 + 2*negative
        D, top = -q(t), max(nodes)
        if m == 1 and 0 in nodes:
            assert negative == D / top
        if m == 2 and 0 in nodes:
            cap = max(z * (top-z) for z in nodes)
            assert negative == D * (top+D) / cap
        # Compare with all possible basic formulas on the uncompressed stencil.
        if len(radii) <= 4:
            for degree in (2*m, 2*m+1):
                best = min(norm(weights(u, t)) for u in combinations(physical, degree+1))
                assert norm(c.values()) == best
    return basis


def main():
    targets = tuple(F(t, 8) for t in range(9))
    grids = [tuple(range(R+1)) for R in range(9)]
    grids.extend([(0, 1, 4), (0, 2, 5, 11), (1, 3, 6, 7),
                  (F(1, 5), F(3, 2), F(5, 2), F(18, 5))])
    count = 0
    for grid in grids:
        for m in range(len(grid)):
            basis = test(grid, m, targets)
            count += len(targets)
            if grid == tuple(range(5)):
                c = lift(basis, {q(-r): r for r in grid}, F(1, 2))
                negative = sum(max(-w, 0) for w in c.values())
                print(f"Degrees {2*m}/{2*m+1}, q values {basis}, negative mass {negative}")
    print("Exact paired cases:", count)
    print("All primal and dual values agree.")


if __name__ == "__main__":
    main()
