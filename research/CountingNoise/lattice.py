"""Finite count laws using only exact rational arithmetic."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import floor


def lower(m, n):
    return (m-n)*(n+1-m)


def minimum(m):
    m = F(m)
    if m <= 0:
        raise ValueError("The criterion assumes a positive mean.")
    return lower(m, floor(m))


def moments(law):
    """Return the mean and centered variance of a finite atomic law."""
    assert all(isinstance(k, int) and k >= 0 and p >= 0 for k, p in law)
    assert sum(p for _, p in law) == 1
    m = sum(k*p for k, p in law)
    return m, sum((k-m)**2 * p for k, p in law)


def construct(m, v):
    """Return a law on at most three counts, or None if infeasible."""
    m, v = F(m), F(v)
    if v < minimum(m):
        return None
    q = m + v/m
    k = floor(q)
    assert k >= 1
    a = m*(k+1-q)/k
    b = m*(q-k)/(k+1)
    c = 1-a-b
    assert c == (v-lower(m, k))/(k*(k+1))
    return [(n, p) for n, p in ((0, c), (k, a), (k+1, b)) if p]


def verify(law):
    m, v = moments(law)
    assert m > 0
    for n in {0, 1, floor(m), floor(m)+1, floor(m+v/m), max(k for k, _ in law)}:
        residual = sum(p*(k-n)*(k-n-1) for k, p in law)
        assert residual == v-lower(m, n) >= 0
        assert (residual == 0) == all(not p or k in (n, n+1) for k, p in law)
        assert v-m+m*m >= 2*n*m-n*(n+1)
    rebuilt = construct(m, v)
    assert rebuilt is not None and len(rebuilt) <= 3
    assert moments(rebuilt) == (m, v)


def main():
    if not __debug__:
        raise RuntimeError("The checks require assertions to be enabled.")
    laws = 0
    for mass in range(1, 10):
        for sample in combinations_with_replacement(range(6), mass):
            if sample[-1] == 0:
                continue
            law = [(k, F(count, mass)) for k, count in Counter(sample).items()]
            verify(law)
            laws += 1
    means = {F(n, d) for d in range(1, 13) for n in range(1, 8*d+1)}
    means.update({F(1, 10**18), F(10**25)+F(5, 7)})
    increments = (F(0), F(1, 10**18), F(1, 7), F(1), F(10**30))
    for m in sorted(means):
        n = floor(m)
        low = minimum(m)
        assert moments([(n, n+1-m), (n+1, m-n)]) == (m, low)
        assert construct(m, low-F(1, 10**18)) is None
        for inc in increments:
            v = low+inc
            law = construct(m, v)
            assert law is not None and moments(law) == (m, v)
            verify(law)
    m, v = F(3, 2), F(1, 2)
    assert construct(m, v) == [(0, F(1, 8)), (1, F(1, 4)), (2, F(5, 8))]
    # Any two-point law would need integer j = m + v/(m-i).
    assert [m+v/(m-i) for i in (0, 1)] == [F(11, 6), F(5, 2)]
    print(f"Checked {laws:,} positive-mean frequency tables on counts 0 through 5.")
    print(f"Reconstructed {len(means)*len(increments):,} prescribed moment pairs.")
    print(f"Rejected {len(means)} pairs just below their exact variance floors.")
    for m, v in [(F(3, 2), F(1, 5)), (F(3, 2), F(1, 4)), (F(3, 2), F(1, 2)),
                 (F(3, 2), F(15)), (F(3), F(0))]:
        law = construct(m, v)
        result = "infeasible" if law is None else ", ".join(f"p({k})={p}" for k, p in law)
        print(f"mean {m}, variance {v} -> {result}")


if __name__ == "__main__":
    main()
