"""Rational moment projections for independent thinning with unknown efficiency."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from typing import NamedTuple

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


class Bounds(NamedTuple):
    efficiency: tuple
    mean: tuple
    fano: object


def identify(M, V, low, high, *, zero_mean_implies_zero_variance=False):
    """Return closed marginal intervals or None for inconsistency.

    Inputs are rational. A zero source mean has an undefined Fano factor.
    The optional implication only rules out positive variance at zero mean.
    No other distributional restrictions are imposed.
    """
    M,V,low,high = map(Q, (M,V,low,high))
    if not 0 < low <= high <= 1:
        raise ValueError("Require 0 < low <= high <= 1.")
    if M < 0 or V < (1-high)*M:
        return None
    if M == 0:
        if zero_mean_implies_zero_variance and V != 0:
            return None
        return Bounds((low,high), (Q(0),Q(0)), None)
    a = max(low, 1-V/M)
    f1,f2 = (1+(V/M-1)/p for p in (a,high))
    return Bounds((a, high), (M/high, M/a), (min(f1,f2), max(f1,f2)))


def forward(m, v, p):
    """Measured mean and variance from one moment pair."""
    m,v,p = map(Q, (m,v,p))
    return p*m, p*p*v + p*(1-p)*m


def witness(M, V, p):
    """Use V-M = p²(v-m) to reconstruct and check a candidate pair."""
    M,V,p = map(Q, (M,V,p))
    if not 0 < p <= 1:
        raise ValueError("Require 0 < p <= 1.")
    m = M/p
    v = m+(V-M)/(p*p)
    assert forward(m,v,p) == (M,V)
    return m,v


def check():
    grid = tuple(Q(i,8) for i in range(1,9))
    windows = list(combinations_with_replacement(grid,2))
    means = tuple(map(Q, ("-1","0","1/3","1","2","5/2")))
    variances = tuple(map(Q, ("-1","0","1/8","1/4","1/2","3/4","1","3/2","2","3","4","5")))
    cases = valid = slices = unique = joint = zero = 0
    for (low,high),M,V in product(windows,means,variances):
        cases += 1
        result = identify(M,V,low,high)
        possible = []
        for p in grid:
            if not low <= p <= high:
                continue
            slices += 1
            m,v = witness(M,V,p)
            ok = m >= 0 and v >= 0
            if ok:
                possible.append(p)
            assert ok == (result is not None and result.efficiency[0] <= p <= result.efficiency[1])
        # The grid includes the largest efficiency in each window.
        assert bool(possible) == (result is not None)
        if result is None:
            continue
        valid += 1
        if M == 0:
            assert result.fano is None and result.mean == (0,0)
            strict = identify(M,V,low,high,zero_mean_implies_zero_variance=True)
            assert (strict is not None) == (V == 0)
            zero += 1
            continue
        (a,b),(ml,mh),(fl,fh) = result
        assert (a == b) == (low == high or V == (1-high)*M)
        assert (fl == fh) == (a == b or V == M)
        assert (fl == 0) == ((1-high)*M <= V <= (1-low)*M)
        unique += a == b
        values = []
        for j in range(5):
            m = ml+(mh-ml)*Q(j,4)
            p = M/m
            assert a <= p <= b
            mw,v = witness(M,V,p)
            assert mw == m and v >= 0
            assert v/m == 1+(V-M)*m/(M*M)
            values.append(v/m)
            joint += 1
        assert (min(values),max(values)) == (fl,fh)
        assert (values[0],values[-1]) == ((fl,fh) if V >= M else (fh,fl))

    print(cases, "moment and window cases,", valid, "feasible,", zero, "with zero mean")
    print(slices, "fixed-efficiency checks,", joint, "joint witnesses,", unique, "unique efficiencies at positive mean")
    assert identify(6,3,"1/4","3/4") == Bounds((Q(1,2),Q(3,4)),(8,12),(0,Q(1,3)))
    assert identify(6,9,"1/4","3/4") == Bounds((Q(1,4),Q(3,4)),(8,24),(Q(5,3),3))
    assert identify(6,6,"1/4","3/4").fano == (1,1)
    assert identify(6,"3/2","1/4","3/4") == Bounds((Q(3,4),Q(3,4)),(8,8),(0,0))
    assert identify(6,1,"1/4","3/4") is None
    assert identify(6,0,"1/4",1) == Bounds((1,1),(6,6),(0,0))
    print("Six exact examples passed")


if __name__ == "__main__":
    check()
