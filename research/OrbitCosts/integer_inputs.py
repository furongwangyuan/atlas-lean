"""Regress integer and mixed inputs against exact-rational endpoint checks."""

from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from runpy import run_path


def load(name):
    return run_path(str(Path(__file__).with_name(name + '.py')))


def sqrt_bounds(q):
    """Independent enclosure, narrower than either tested cost enclosure."""
    q = F(q)
    scale = 10**120
    i = isqrt(q.numerator * scale**2 // q.denominator)
    lo, hi = F(i, scale), F(i+1, scale)
    assert lo**2 <= q < hi**2
    return lo, hi


def encloses(actual, inner):
    assert all(isinstance(x, F) for x in actual)
    assert actual[0] <= inner[0] <= inner[1] <= actual[1]


def main():
    inter, rate, peak, scale, stable = map(
        load, ('intermediate', 'limit_rate', 'maximum', 'scaling', 'stability'))
    exact_calls = 0

    def parity(fn, *args):
        nonlocal exact_calls
        result = fn(*args)
        assert result == fn(*map(F, args)), (fn.__name__, args)
        exact_calls += 1
        return result

    # R=3 has non-dyadic reciprocal. At t=0 both comparison sides equal 1+1/sqrt(3).
    assert parity(rate['compare'], 3, 0, 1, F(1, 3)) == 0
    assert parity(rate['check_pair'], 3, 0) == 0
    v, w = sqrt_bounds(2)
    l, u = sqrt_bounds(F(1, 3))
    h, k = sqrt_bounds(F(3, 2))
    limit = ((v-1)*(1+l), (w-1)*(1+u))
    cost = (2*h/3 - 1 + l, 2*k/3 - 1 + u)
    slope = ((10*h-12*u)/72, (10*k-12*l)/72)
    encloses(parity(inter['value'], 3, 0), limit)
    encloses(parity(inter['direct'], 3, 0), limit)
    encloses(parity(inter['reference'], 3), cost)
    encloses(parity(peak['cost_bracket'], 3, 3), cost)
    encloses(parity(peak['rate_bracket'], 3), slope)

    assert parity(scale['squared'], 3, 3) == F(1, 3)
    assert parity(scale['check'], 3, 3) is None
    assert parity(stable['parameters'], 3) == (49, F(7, 5), F(1, 7))
    for y in (F(-7, 5), F(7, 5), 0, 2):
        sharp = parity(stable['check_point'], 49, F(7, 5), F(1, 7), y, 0)
        assert sharp == (abs(y) == F(7, 5))

    # Hit both endpoints, a vanished derivative, a nonzero t and a stationary bracket.
    assert parity(inter['sample'], 3) > 0
    lo, hi = parity(inter['root_bracket'], 12)
    assert 0 < lo < hi < F(1, 12)
    for r in (2, 3, 7, 9, 12, 16, 49, 101):
        assert parity(inter['derivative'], r, 0) == r-9
        assert parity(rate['compare'], r, 0, 1, F(1, r)) == 0
        assert parity(rate['check_pair'], r, F(1, r)) == int(r >= 12)
        assert parity(rate['check_pair'], F(r), 2) == 0
        assert parity(scale['check'], r, r+1) is None
        assert isinstance(parity(scale['squared'], r, r), F)
        parity(inter['value'], r, F(1, r))
        parity(inter['direct'], F(r), 0)
        parity(peak['cost_bracket'], r, F(r+1))
    print(f'{exact_calls} integer and mixed-input calls agree with Fraction controls.')
    print('Independent R=3 enclosures and both R=49 stability equalities passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
