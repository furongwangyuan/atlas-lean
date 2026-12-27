"""Exact finite checks for the local thinning identities. Python standard library only."""

from fractions import Fraction as Q
from itertools import product
from math import comb


if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def enumerate_outcomes(law, p):
    """Sum over independent binary outcomes conditional on the original count."""
    dest = [Q(0)]*len(law)
    for n, mass in enumerate(law):
        for outcome in product((0, 1), repeat=n):
            weight = mass
            for retained in outcome:
                weight *= p if retained else 1-p
            dest[sum(outcome)] += weight
    return tuple(dest)


def affine(coeffs, p):
    """Expand f(1-p+pz). Signed coefficients and p outside [0,1] are allowed."""
    return tuple(sum(coeffs[n]*comb(n, k)*p**k*(1-p)**(n-k)
                     for n in range(k, len(coeffs))) for k in range(len(coeffs)))


def moments(law):
    assert sum(law) == 1 and min(law) >= 0
    mean = sum(n*mass for n, mass in enumerate(law))
    variance = sum((n-mean)**2*mass for n, mass in enumerate(law))
    return mean, variance


def main():
    original = (Q(2, 3), Q(0), Q(0), Q(1, 3))
    observed = enumerate_outcomes(original, Q(1, 2))
    assert observed == (Q(17, 24), Q(3, 24), Q(3, 24), Q(1, 24))
    assert moments(original) == (1, 2)
    assert moments(observed) == (Q(1, 2), Q(3, 4))
    assert affine(observed, Q(2)) == original
    assert affine((Q(0), Q(1)), Q(2)) == (-1, 2)

    rates = tuple(Q(k, 4) for k in range(5))
    count = 0
    for masses in product(range(5), repeat=5):
        if sum(masses) != 4:
            continue
        law = tuple(Q(j, 4) for j in masses)
        mean, var = moments(law)
        count += 1
        for p in rates:
            out = enumerate_outcomes(law, p)
            assert out == affine(law, p)
            m, v = moments(out)
            assert m == p*mean
            assert v == p**2*var+p*(1-p)*mean
            assert v-m == p**2*(var-mean)
            if p:
                assert affine(out, 1/p) == law
                assert (m/p, (v-(1-p)*m)/p**2) == (mean, var)
            for q in rates:
                assert affine(out, q) == affine(law, p*q)
    assert count == 70
    print("Example: P(X=3)=1/3, P(X=0)=2/3, retention 1/2.")
    print("Output masses (17,3,3,1)/24, mean 1/2, variance 3/4.")
    print("70 laws, 350 enumerated thinnings, 280 exact inversions, 1750 compositions.")


if __name__ == "__main__":
    main()
