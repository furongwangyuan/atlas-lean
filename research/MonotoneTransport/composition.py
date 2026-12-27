"""Exact checks for Composition.md. Uses no files, external packages or randomness."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import floor


def frac(x):
    return x - floor(x)


def phi(x):
    """Periodic extension of the adjacent interpolation cost."""
    t = frac(x)
    return t*(1-t)


def adjacent(mu):
    k, t = floor(mu), frac(mu)
    return {k: 1-t, k+1: t} if t else {k: F(1)}


def law(rows):
    """Expand a sequence of fixed or history-dependent rows into a path law."""
    paths = {(): F(1)}
    for row in rows:
        new = {}
        for past, p in paths.items():
            kernel = row(past) if callable(row) else row
            assert min(kernel.values()) >= 0 and sum(kernel.values()) == 1
            for x, weight in kernel.items():
                assert isinstance(x, int) and isinstance(weight, F)
                if weight:
                    new[past+(x,)] = p*weight
        paths = new
    return paths


def push(P, f):
    out = defaultdict(F)
    for path, p in P.items():
        out[f(path)] += p
    return dict(out)


def expectation(P, f):
    return sum(p*f(path) for path, p in P.items())


def tv(P, Q):
    return sum(abs(P.get(x, 0)-Q.get(x, 0)) for x in P.keys() | Q.keys()) / F(2)


def conditional(P, means):
    """Check the conditional means from joint probabilities, including each prefix."""
    for i, m in enumerate(means):
        totals = defaultdict(F)
        for path, p in P.items():
            totals[path[:i]] += p*(path[i]-m)
        if any(totals.values()):
            return False
    return True


def rounded(means):
    """A single uniform phase integrated by splitting at its rounding thresholds."""
    partial = [F(0)]
    for m in means:
        partial.append(partial[-1]+m)
    cuts = sorted({F(0), F(1)} | {frac(-b) for b in partial})
    paths = defaultdict(F)
    for a, b in zip(cuts, cuts[1:]):
        left = [floor(a+s) for s in partial]
        right = [floor((a+b)/2+s) for s in partial]
        assert left == right
        paths[tuple(z-y for y, z in zip(left, left[1:]))] += b-a
    out = dict(paths)
    for i in range(len(partial)):
        assert push(out, lambda path: sum(path[:i])) == adjacent(partial[i])
    for i, m in enumerate(means):
        assert push(out, lambda path: path[i]) == adjacent(m)
    return out


def report(P, means):
    """Compute the terminal defect independently from the marginal defects."""
    assert sum(P.values()) == 1 and min(P.values()) > 0
    assert all(len(path) == len(means) for path in P)
    for i, m in enumerate(means):
        assert expectation(P, lambda path: path[i]) == m
    total, base = sum(means), sum(map(phi, means))
    terminal = push(P, sum)
    V = expectation(terminal, lambda s: (s-total)**2)
    assert V >= phi(total)
    assert (V == phi(total)) == (terminal == adjacent(total))
    # A non-unit mesh, nonzero origin and negative quadratic coefficient check signs.
    x, h = F(-9, 7), F(5, 13)

    def q(z):
        return 3 + 2*z - 7*z*z

    assert expectation(terminal, lambda s: q(x+h*s))-q(x+h*total) == -7*h*h*V

    def distances(path):
        return [max(k-y, y-k-1, 0) for y, k in zip(path, map(floor, means))]

    gap = expectation(P, lambda w: sum(d*(d+1) for d in distances(w)))
    cross = expectation(P, lambda w: sum((w[i]-m)*(w[j]-means[j])
                                          for i, m in enumerate(means) for j in range(i)))
    assert V == base + gap + 2*cross
    if not conditional(P, means):
        return V, gap, cross

    assert cross == 0
    ideal = law(map(adjacent, means))
    assert (gap == 0) == (P == ideal)
    mass = expectation(P, lambda w: sum(d > 0 for d in distances(w)))
    assert gap >= 2*mass
    far = max(max(distances(w)) for w in P)
    assert (gap == 2*mass) == (far <= 1)
    for r in range(1, far+1):
        assert r*(r+1)*expectation(P, lambda w: max(distances(w)) >= r) <= gap
    optimal = push(ideal, sum)
    assert tv(terminal, optimal) <= tv(P, ideal) <= min(1, gap)
    # Check the convex hinge basis on the union of the two finite supports.
    for z in terminal.keys() | optimal.keys():
        assert (expectation(terminal, lambda s: max(s-z, 0)) >=
                expectation(optimal, lambda s: max(s-z, 0)))
    means_dist = sorted((min(frac(m), 1-frac(m)) for m in means), reverse=True)+[F(0)]
    assert V-phi(total) >= gap+2*means_dist[0]*means_dist[1]
    return V, gap, cross


def signed_triples():
    values = tuple(map(F, ("-3/2", "-1", "-1/3", "0", "1/2", "1", "5/4")))
    count = strict = 0
    for means in product(values, repeat=3):
        product_law = law(map(adjacent, means))
        common = rounded(means)
        V, gap, _ = report(product_law, means)
        direct, _, _ = report(common, means)
        assert V == sum(map(phi, means)) and gap == 0
        assert direct == phi(sum(means))
        loss = sum(frac(m) != 0 for m in means) >= 2
        assert (V > direct) == loss == (not conditional(common, means))
        strict += loss
        count += 1
    print("Signed triples:", count, "with strict advantage for direct remapping:", strict)


def composition_checks():
    half = F(1, 2)
    for direction in (-1, 1):
        for n in range(1, 7):
            means = (direction*half,)*n
            V, _, _ = report(law(map(adjacent, means)), means)
            assert V == F(n, 4) and phi(sum(means)) == F(n%2, 4)
    row = adjacent(-half)
    for m in (-half, half):
        means = (-half, m)
        P = law([row, adjacent(m)])
        middle = int(sum(means))
        assert push(P, sum) == {middle-1: F(1, 4), middle: half, middle+1: F(1, 4)}
        assert push(rounded(means), sum) == {middle: F(1)}
        print("Two adjacent steps with means", *means, "give variance", report(P, means)[0],
              "and direct variance", phi(sum(means)))

    # A genuine nonproduct row with a deterministic conditional first moment.
    means = (-half, half)
    P = law([row, lambda past: adjacent(half) if past[0] == -1 else {-1: half, 2: half}])
    assert conditional(P, means)
    assert report(P, means) == (F(3, 2), 1, 0)
    print("History-dependent rows: variance 3/2, excess 1, zero cross term.")

    # Rows with a common mean may still violate spatial monotonicity.
    def step(j):
        return int(j >= 2)

    assert (step(-2) + step(2)) * half > step(1)

    # A mean-zero defect attains the sharp path total-variation bound.
    for p in (F(1, 20), F(1, 8), F(1, 2)):
        means = (F(0), -half)
        P = law([{-1: p, 0: 1-2*p, 1: p}, row])
        _, gap, _ = report(P, means)
        assert tv(P, law(map(adjacent, means))) == gap == 2*p
    for r in range(1, 9):
        P = law([{-r: half, r+1: half}])
        assert report(P, (half,))[1] == r*(r+1)
    for m, r in product((F(-7, 3), F(0), F(3, 5)), range(1, 6)):
        k, t = floor(m), frac(m)
        p = (1-t)/(2*(r+1))
        P = law([{k-r: p, k: 1-t-(r+1)*p, k+1: t+r*p}, row])
        _, gap, _ = report(P, (m, -half))
        assert gap == r*(r+1)*p
        if r == 1:
            assert tv(P, law([adjacent(m), row])) == gap
    for x, y in product((F(1, 7), F(1, 3), half), repeat=2):
        assert phi(x)+phi(y)-phi(x+y) == 2*x*y

    # Missing nearest neighbours in the permitted stencil.
    mu = F(1, 2)
    P = {-2: F(1, 6), 1: F(5, 6)}
    assert expectation(P, lambda m: m) == mu
    assert expectation(P, lambda m: (m-mu)**2) == (mu+2)*(1-mu) > phi(mu)


def adaptive_checks():
    """Vary the support at multiple stages and check genuinely conditional laws."""
    means = (F(-2, 3), F(1, 4), F(5, 3))

    def kernel(m, seed):
        k, t = floor(m), frac(m)

        def row(past):
            mode = (seed + sum(past)) % 3
            if not mode:
                return adjacent(m)
            r = 1 + (len(past) % 2)
            p = F(1, 48)
            if mode == 1:
                return {k-r: p, k: 1-t-(r+1)*p, k+1: t+r*p}
            return {k: 1-t+r*p, k+1: t-(r+1)*p, k+1+r: p}
        return row

    count = 0
    for seeds in product(range(3), repeat=3):
        P = law(kernel(m, seed) for m, seed in zip(means, seeds))
        assert conditional(P, means)
        marginals = [push(P, lambda w: w[i]) for i in range(3)]
        assert P != law(marginals)
        _, gap, _ = report(P, means)
        assert 0 < gap < 1
        count += 1
    print("Nonproduct trees with history-dependent support:", count)


def dependence_checks():
    half = F(1, 2)
    means = (-half, -half)
    for P, want in [({(-1, 0): half, (0, -1): half}, 0), ({(-1, -1): half, (0, 0): half}, 1)]:
        assert not conditional(P, means)
        assert report(P, means)[0] == want
    P = {(7, -7): half, (-7, 7): half}
    assert report(P, (F(0), F(0))) == (0, 98, -49)
    P = {(i, j, i^j): F(1, 4) for i, j in product(range(2), repeat=2)}
    assert not conditional(P, (half,)*3)
    assert report(P, (half,)*3) == (F(3, 4), 0, 0)
    assert expectation(P, lambda w: max(sum(w)-2, 0)) == 0
    assert expectation(law([adjacent(half)]*3), lambda w: max(sum(w)-2, 0)) == F(1, 8)
    print("Marginal half-step means permit variances 0 and 1. XOR has variance 3/4.")


def schedules():
    n = 4
    levels = tuple(F(j, 4) for j in range(5))
    costs = defaultdict(list)
    for steps in product(levels, repeat=n):
        C = sum(steps)
        V = sum(map(phi, steps))
        assert V == C-sum(x*x for x in steps)
        assert phi(C) <= V <= C*(1-C/n)
        assert (V == phi(C)) == (sum(frac(x) != 0 for x in steps) <= 1)
        assert (V == C*(1-C/n)) == (len(set(steps)) == 1)
        costs[C].append(V)
    for C, values in costs.items():
        assert min(values) == phi(C)
        if C/n in levels:
            assert max(values) == C*(1-C/n)
    print("Quarter-grid schedules:", sum(map(len, costs.values())), "across", len(costs), "net means.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    signed_triples()
    composition_checks()
    adaptive_checks()
    dependence_checks()
    schedules()
    print("All checks passed using exact arithmetic.")
