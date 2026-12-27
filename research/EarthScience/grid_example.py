"""Outward-rounded transmission error for S=1, B=1/100, fit 10, evaluation 20."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import Box, PI, UNIT, enc, erfc, exp

if not __debug__:
    raise SystemExit('Run without -O so that all assertions are active.')


def small_log(r):
    """Use 2 atanh((r-1)/(r+1)) on the closed interval [1,2]."""
    assert Q(1) <= r <= Q(2)
    z = (r - 1) / (r + 1)
    terms = 60
    s = 2 * sum(z ** (2*j+1) / (2*j+1) for j in range(terms))
    tail = 2 * z**(2*terms+1) / ((2*terms+1) * (1 - z*z))
    return Box(enc(s).lo, enc(s + tail).hi)


LOG2 = small_log(Q(2))


def log_ratio(r):
    assert isinstance(r, Q) and r >= 1
    power = 0
    while r > 2:
        r /= 2
        power += 1
    return power * LOG2 + small_log(r)


A = PI.sqrt() / 20


@lru_cache(maxsize=None)
def band(t):
    return exp(2 * A * (A - (A * A + t).sqrt()))


@lru_cache(maxsize=None)
def cumulative(y, t):
    """Threshold y equals exp(-10k). Integrate from 0 to the corresponding k."""
    assert Q(0) <= y <= Q(1)
    if y == 1:
        return enc(0)
    if y == 0:
        return band(t)
    return partial(log_ratio(1 / y) / 10, t)


def partial(k, t):
    """Transmitted mass between zero and k > 0."""
    root = enc(k).sqrt()
    c = (A * A + t).sqrt()
    minus = A / root - c * root
    plus = A / root + c * root
    return (band(t) * erfc(minus) + exp(2 * A * (A + c)) * erfc(plus)) / 2


def evaluate(n):
    frozen = enc(0)
    for i in range(n):
        upper, lower = Q(n-i, n), Q(n-i-1, n)
        g = cumulative(lower, 0) - cumulative(upper, 0)
        h = cumulative(lower, 10) - cumulative(upper, 10)
        assert enc(0) < g and g * lower < h < g * upper
        frozen = frozen + h * h / g
    gap = band(20) - frozen
    assert enc(0) < gap < Q(1, 4*n*n)
    return frozen, gap


def main():
    mass = band(0)
    assert mass.lo <= UNIT <= mass.hi
    print('S=1, B=1/100, u=10, v=20')
    print('Total transmission', band(20).display())
    print('Bins | Frozen transmission | True minus frozen | Squared bin count times error')
    previous = None
    for n in (1, 2, 4, 8, 16, 32, 64, 100):
        model, error = evaluate(n)
        if previous is not None:
            assert error < previous
        previous = error
        print(n, model.display(), error.display(), (n*n*error).display(), sep=' | ')


if __name__ == '__main__':
    main()
