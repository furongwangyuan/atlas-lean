"""Independent exact-rational tests of signed evaluation. No external dependencies."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import lcm, prod


def solve(nodes, mu):
    """Solve all monomial moments through degree len(nodes)-1 by elimination."""
    n = len(nodes)
    mat = [[F(i)**j for i in nodes] + [F(mu)**j] for j in range(n)]
    for j in range(n):
        pivot = mat[j][j]
        assert pivot  # Distinct nodes give nonzero leading Vandermonde minors.
        mat[j] = [x / pivot for x in mat[j]]
        for k in range(n):
            if k != j:
                mat[k] = [x-mat[k][j]*y for x, y in zip(mat[k], mat[j])]
    weights = dict(zip(nodes, (row[-1] for row in mat)))
    assert sum(weights.values()) == 1
    assert all(moment(weights, mu, j) == 0 for j in range(1, n))
    return weights


def moment(w, mu, j):
    return sum(c*(i-mu)**j for i, c in w.items())


def negative(w):
    return sum(max(0, -c) for c in w.values())


def mix(a, b, t):
    return {i: (1-t)*a.get(i, 0) + t*b.get(i, 0) for i in a.keys() | b.keys()}


def arbitrary_nodes():
    grid = tuple(map(F, ("-5/2", "-1", "0", "1/2", "1", "2", "3")))
    targets = tuple(map(F, ("-4", "-3/2", "-1/4", "1/4", "3/4", "3/2", "5/2", "4")))
    cases = triples = inside_ties = outside_ties = 0
    for n in range(3, 8):
        for S, mu in product(combinations(grid, n), targets):
            inside = S[0] < mu < S[-1]
            if inside:
                L, R = max(i for i in S if i < mu), min(i for i in S if i > mu)
            else:
                L, R = S[0], S[-1]
            # Select by distance to the midpoint, independently of the polynomial.
            mid = (L+R)/2
            dist = (max if inside else min)(abs(i-mid) for i in S)
            J = tuple(i for i in S if abs(i-mid) == dist)
            assert 1 <= len(J) <= 2 and not {L, R}.intersection(J)
            p = lambda i: (i-L)*(i-R)
            cert = {i: p(i)/p(J[0]) for i in S}
            assert all(0 <= v <= 1 for v in cert.values())
            bound = -p(mu)/p(J[0])
            assert bound > 0
            winners = []
            for T in combinations(S, 3):
                w = solve(T, mu)
                cost = negative(w)
                slack = sum(max(c, 0)*cert[i] + max(-c, 0)*(1-cert[i])
                            for i, c in w.items())
                assert cost-bound == slack >= 0
                if cost == bound:
                    winners.append(w)
                triples += 1
            assert {frozenset(w) for w in winners} == {frozenset((L, R, i)) for i in J}
            for w in winners:
                j = next(i for i in w if i in J)
                assert w[L] > 0 and w[R] > 0 and w[j] == -bound
                assert moment(w, mu, 3) == p(mu)*(j-mu)
            closest = min(max(mu, J[0]), J[-1])
            best = abs(p(mu)*(closest-mu))
            if len(J) == 2:
                u, v = J
                left = next(w for w in winners if u in w)
                right = next(w for w in winners if v in w)
                assert u+v == L+R
                for t in (F(0), F(1, 5), F(1, 2), F(1), (closest-u)/(v-u)):
                    w = mix(left, right, t)
                    D = moment(w, mu, 3)
                    assert negative(w) == bound
                    assert D == p(mu)*((1-t)*u + t*v - mu)
                    assert (abs(D) == best) == ((1-t)*u+t*v == closest)
                    if inside:
                        tails = [sum(c for i, c in w.items() if i >= j) for j in S]+[0]
                        assert (min(tails), max(tails)) == (w[v], 1-w[u])
                cubic = solve((L, R, u, v), mu)
                if inside:
                    inside_ties += 1
                    assert best == 0 and w == cubic
                    assert moment(w, mu, 4) == -p(mu)*(mu-u)*(mu-v) < 0
                else:
                    outside_ties += 1
                    assert best > 0 and negative(cubic) > bound
            else:
                assert best > 0
            cases += 1
    assert inside_ties and outside_ties
    print("Real-node rational cases", cases, "three-node solves", triples)
    print("Tied interpolation cases", inside_ties, "tied extrapolation cases", outside_ties)


def examples():
    S = (-1, 0, 1, 2)
    mu = F(1, 4)
    w = solve(S, mu)
    assert tuple(128*c for c in w.values()) == (-7, 105, 35, -5)
    assert negative(w) == F(3, 32) and moment(w, mu, 4) == -F(105, 256)
    print("Cubic tie at 1/4, weights times 128", *(128*c for c in w.values()))
    for j, D in ((0, -12), (1, -8)):
        w = solve((-1, j, 2), F(3))
        assert negative(w) == 2 and moment(w, F(3), 3) == D
    assert solve((-1, 0, 1), 0) == {-1: 0, 0: 1, 1: 0}
    # The polynomial vanishing at all nodes precludes higher-degree exactness.
    for nodes in ((), (1,), (-1, 1), (-1, 0, 1)):
        assert prod(F(-1, 2)-i for i in nodes) != 0


def frontier():
    probes = 0
    for R in (1, 2, 3, 4, 8, 16, 32):
        for mu in map(F, ("-1/8", "-1/4", "-1/2", "-3/4", "-7/8")):
            P = -mu*(mu+1)
            N2 = P/(R*(R+1))
            quad = solve((-1, 0, R), mu)
            assert negative(quad) == N2 and moment(quad, mu, 3) == -P*(R-mu)
            augmented = solve((-R-1, -1, 0, R), mu)
            assert negative(augmented) == N2
            if mu == -F(1, 2):
                assert N2 == F(1, 4*R*(R+1))
                assert moment(quad, mu, 3) == -F(2*R+1, 8)
                assert augmented[-R-1] == augmented[R] == -N2/2
                assert moment(augmented, mu, 4) == -F((2*R+1)**2, 16)
            if R == 1:
                assert len(quad) == 3 and moment(quad, mu, 3) != 0
                continue
            C = R*R*(R*R-1)
            N3 = P*(R*R-mu)/C
            cubic = solve((-R, -1, 0, R), mu)
            assert negative(cubic) == N3 > N2
            assert [x > 0 for x in cubic.values()] == [False, True, True, False]
            if mu == -F(1, 2):
                assert N3-N2 == F(2*R+1, 8*C)
                print("R", R, "half-grid masses", N2, N3, "extra", N3-N2)
            for x in range(-R, R+1):
                n = (R*R-x)*x*(x+1)
                assert 0 <= n <= C and C-n == (R*R-x*x)*(R*R-1-x)
                assert (n == 0) == (x in (-1, 0))
                assert (n == C) == (abs(x) == R)
            for j in range(13):
                b = N2 + F(j, 10)*(N3-N2)
                w = mix(quad, cubic, min(F(1), F(j, 10)))
                assert negative(w) == min(b, N3)
                assert moment(w, mu, 3) == -C*max(0, N3-b)
                probes += 1
    print("Exact budget witnesses", probes)


# Independent search. Split c into nonnegative variables p,n with sum(n) = b.
# Any rule below budget can pad both signs equally at one node. The feasible
# set is bounded, and its four equations let a vertex use at most four columns.
PERMS = [(s, (-1)**sum(s[i] > s[j] for i in range(4) for j in range(i+1, 4)))
         for s in permutations(range(4))]


def det(columns):
    return sum(sign*prod(columns[i][s[i]] for i in range(4)) for s, sign in PERMS)


def signed_vertices(R, mu):
    C = R*R*(R*R-1)
    P = -mu*(mu+1)
    a, b = P/(R*(R+1)), P*(R*R-mu)/C
    caps = (a/2, a, (a+b)/2, b, b+a)
    D = lcm(mu.denominator**3, *(x.denominator for x in caps))
    scale = tuple(int(D*x) for x in caps)
    rhs = (D, int(D*mu), int(D*mu*mu), 0)
    values = [set() for _ in caps]
    columns = [(s, s*i, s*i*i, int(s < 0), s*(i-mu)**3)
               for i in range(-R, R+1) for s in (1, -1)]
    for active in combinations(columns, 4):
        denominator = det(active)
        if not denominator:
            continue
        # Cramer's numerator of each variable is affine in the scaled cap.
        def numerators(z):
            return [det(active[:i]+(z,)+active[i+1:]) for i in range(4)]
        u = numerators(rhs)
        v = numerators((0, 0, 0, 1))
        for r, cap in enumerate(scale):
            numer = [x+cap*y for x, y in zip(u, v)]
            if all(x*denominator >= 0 for x in numer):
                values[r].add(sum(x*col[4] for x, col in zip(numer, active))/(D*denominator))
    assert not values[0]
    for cap, scores in zip(caps[1:], values[1:]):
        # Convexity fills the interval of signed defects between both extrema.
        lo, hi = min(scores), max(scores)
        assert max(0, lo, -hi) == C*max(0, b-cap)
        if cap <= b:
            assert hi == C*(cap-b)
    return len(caps)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    examples()
    arbitrary_nodes()
    frontier()
    count = sum(signed_vertices(R, m) for R in (2, 3)
                for m in (F(-1, 4), F(-1, 2), F(-4, 5)))
    print("Independent signed-polytope budget checks", count)
    print("All exact checks passed.")
