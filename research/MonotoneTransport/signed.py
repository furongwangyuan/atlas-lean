"""Exact regression checks for minimal undershoot in quadratic transport.

Enumerate all three-node formulas on small integer stencils, compare with
a polynomial lower certificate, then test the affine-exact continuum on
a rational grid of negative-mass budgets. Run with python3 -IB signed.py.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def mass(coefficients):
    return sum(max(-weight, 0) for weight in coefficients.values())


def defect(coefficients, mu):
    return sum(c * (i - mu)**2 for i, c in coefficients.items())


def lagrange(nodes, mu):
    mu = F(mu)
    return {i: prod((mu - j) / (i - j) for j in nodes if j != i)
            for i in nodes}


def optimum(stencil, mu):
    """Return a minimizing formula, a supporting polynomial, and its bound."""
    if mu in stencil:
        return {mu: F(1)}, lambda x: F(0), F(0)
    if len(stencil) < 3:
        raise ValueError("A quadratic vanishing at all available nodes obstructs recovery.")
    if min(stencil) < mu < max(stencil):
        lo = max(i for i in stencil if i < mu)
        hi = min(i for i in stencil if i > mu)
        sign = 1
    else:
        lo, hi, sign = min(stencil), max(stencil), -1
    def product_gap(x):
        return sign*(x-lo)*(x-hi)
    far = max(stencil, key=product_gap)
    top = product_gap(far)
    assert top > 0 and product_gap(mu) < 0
    def support(x):
        return F(product_gap(x), top)
    return lagrange((lo, hi, far), mu), support, -support(mu)


def affine_check(c, mu):
    assert sum(c.values()) == 1
    assert sum(i*w for i, w in c.items()) == mu
    assert sum(abs(w) for w in c.values()) == 1 + 2*mass(c)


def envelope(c):
    """Enumerate all binary inputs on the nonzero support."""
    values = [sum(w*x for w, x in zip(c.values(), bits))
              for bits in product((0, 1), repeat=len(c))]
    assert min(values) == -mass(c)
    assert max(values) == 1 + mass(c)


def general_stencils():
    checked, extrapolated = 0, 0
    for n in range(3, 8):
        for stencil in combinations(range(-3, 4), n):
            triples = list(combinations(stencil, 3))
            for m in range(-12, 13):
                mu = F(m, 3)
                chosen, support, bound = optimum(stencil, mu)
                affine_check(chosen, mu)
                envelope(chosen)
                assert all(0 <= support(i) <= 1 for i in stencil)
                assert support(mu) == -bound
                assert all(i in stencil for i in chosen)
                assert defect(chosen, mu) == 0 and mass(chosen) == bound
                for nodes in triples:
                    c = lagrange(nodes, mu)
                    affine_check(c, mu)
                    assert defect(c, mu) == 0
                    assert sum(w*support(i) for i, w in c.items()) == -bound
                    assert mass(c) >= bound
                extrapolated += int(not min(stencil) <= mu <= max(stencil))
                checked += 1
    print("Quadratic cases:", checked, "including extrapolations:", extrapolated)


def budget_cases():
    checks = 0
    for k, j0, n in product(range(-2, 3), (-8, -3, -1, 2, 4, 9), range(9)):
        t = F(n, 8)
        mu, j = k+t, k+j0
        Q = j0*(j0-1)
        base = t*(1-t)
        for level in range(11):
            budget = base*level/(8*Q)
            e = min(budget, base/Q)
            c = {k: 1-t-e*(j0-1), k+1: t+e*j0, j: -e}
            affine_check(c, mu)
            assert mass(c) == e
            assert defect(c, mu) == max(0, base-Q*budget)
            envelope(c)
            checks += 1
    print("Affine-exact budget cases:", checks)


def wider_stencil():
    # The smallest undershoot can have a growing cubic error.
    mu = F(-1, 2)
    for R in (1, 2, 4, 8, 16, 32):
        c, _, best = optimum(tuple(range(-R, R+1)), mu)
        assert c == lagrange((-1, 0, R), mu)
        assert best == F(1, 4*R*(R+1))
        cubic = sum(w*(i-mu)**3 for i, w in c.items())
        assert cubic == -F(2*R+1, 8)
        print("R =", R, "minimum undershoot", best, "cubic defect", cubic)


if __name__ == "__main__":
    general_stencils()
    budget_cases()
    wider_stencil()
