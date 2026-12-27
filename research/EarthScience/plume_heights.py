"""Certified neutral and top heights of the supplied rising-plume model.

Uses the generic outward arithmetic in certificate.py, including Machin's
identity for pi. See PlumeHeights.md for the two endpoint substitutions.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import Box, PI, enc

RADIUS = Q(21, 20)
assert RADIUS**8 < Q(3, 2)
assert 1 - RADIUS**8/2 > Q(2, 3)**4
assert 1 - RADIUS**4/2 > Q(3, 4)**4
assert Q(1, 2) > Q(5, 6)**4
assert RADIUS**5 * Q(5, 4) / (2*Q(5, 6)) < Q(24, 25)


def weights(n):
    """Coefficients b_j of B(x) in the dimensionless flux primitive."""
    c = Q(1, 8)
    w = {}
    for j in range(1, n+1):
        if j > 1:
            c *= Q(4*j-5, 8*j)
        w[j] = c * Q(5, 4*j+5)
        assert 0 < w[j] < Q(1, 2**j)
    return w


def integrate(d, degree, power):
    """Integrate t^(power-1) / sqrt(1-D(t)) on [0,1]."""
    assert power in (3, 4) and all(j > 0 for j in d)
    terms = sorted(d.items())
    coeff = [enc(1)]
    value = enc(Q(1, power))
    for k in range(1, degree+1):
        total = enc(0)
        for j, dj in terms:
            if j > k:
                break
            total = total + (2*k-j)*(dj*coeff[k-j])
        nxt = total/(2*k)
        coeff.append(nxt)
        value = value + nxt/(k+power)
    # Both Taylor series have total absolute coefficient mass <= 5 at RADIUS.
    tail = Q(5, degree+1+power)/RADIUS**(degree+1)
    return value.widen(tail)


def heights(degree):
    n = degree//4 + 1
    w = weights(n)
    r = 1 - sum(w.values())
    r1 = Box(enc(r-Q(1, 2**n)).lo, enc(r).hi)
    assert enc(Q(5, 6)) < r1 < 1
    pos = {8*j: enc(b) for j, b in w.items() if 8*j <= degree}
    neg = {5: enc(1)/(2*r1)}
    neg.update({4*j+5: -enc(b)/(2*r1) for j, b in w.items() if 4*j+5 <= degree})
    constant = 4*enc(2).sqrt().sqrt()/5
    prefactor = (4*PI.sqrt()*constant).sqrt()
    neutral = 8*integrate(pos, degree, 3)/prefactor
    overshoot = 4*integrate(neg, degree, 4)/(prefactor*(2*r1).sqrt())
    assert enc(0) < overshoot < neutral
    return neutral, overshoot, neutral+overshoot


def main():
    first = heights(512)
    final = heights(1024)
    a = enc(Q(1, 8)).sqrt()
    print('Heights in units of L=(F/N^3)^(1/4)')
    for name, x, rough in zip(('neutral', 'overshoot', 'top'), final, first):
        assert rough.lo <= x.lo <= x.hi <= rough.hi
        print(name, 'times sqrt(alpha)', x.display(18))
        print(name, 'at alpha=1/8', (x/a).display(18))
    neutral, extra, top = final
    assert enc(Q(2935238721132, 10**12)) < neutral/a < Q(2935238721134, 10**12)
    assert enc(Q(3863976957833, 10**12)) < top/a < Q(3863976957835, 10**12)
    print('Overshoot as fraction of top height', (extra/top).display(18))


if __name__ == '__main__':
    main()
