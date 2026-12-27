"""Exact marginal bounds from closed boxes of three fourth-power readings."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from runpy import run_path
from typing import NamedTuple

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

inverse = run_path(str(Path(__file__).with_name("inversion.py")))
interval, root, series = (inverse[k] for k in ("interval", "root", "series"))
Surd, parts = inverse["Surd"], inverse["parts"]
PAIRS = tuple(combinations(range(3), 2))


@lru_cache(maxsize=256)
def weight_bounds(z_parts, terms):
    """Certified bounds for theta^2/(3-z), including z = 3 by continuity."""
    a, b, r = z_parts
    z = Surd(a, b, r) if b else a
    return series(3-z, terms)[0]


class Edge(NamedTuple):
    z: object
    initial: object
    increment: object
    z_attained: bool
    joint_attained: bool

    def amplitude(self, terms=20):
        """Enclose K times the sample interval squared at this edge."""
        assert terms >= 2
        a, b = weight_bounds(parts(self.z), terms)
        return self.increment*a, self.increment*b


def fixed(box, z):
    """Return I_min, I_sup, u_inf, u_max at a feasible z."""
    if not isinstance(z, Surd):
        z = F(z)
    lo, hi = zip(*box)
    a = (F(1), z+1, z*z)
    il, ih, ul = F(0), min(hi), F(0)
    uh = min(h/t for h, t in zip(hi, a))
    for i, j in PAIRS:
        gap = a[j] - a[i]
        ul = max(ul, (lo[j]-hi[i])/gap)
        uh = min(uh, (hi[j]-lo[i])/gap)
        il = max(il, lo[i] - a[i]*(hi[j]-lo[i])/gap)
        ih = min(ih, hi[i] - a[i]*(lo[j]-hi[i])/gap)
    assert 0 <= il <= ih and 0 <= ul <= uh and uh > 0
    return il, ih, ul, uh


def projections(box, positive_launch=False):
    """Return the edges in increasing z order, or None for an inconsistent box.

    Supply three [low, high] pairs of nonnegative rational fourth powers.
    The first edge minimizes I and maximizes u and K. The second reverses
    these roles. Joint attainment refers to these three marginal bounds.
    The frequency bound can be attained even when the joint bound is open.
    """
    box = tuple((F(lo), F(hi)) for lo, hi in box)
    bounds = interval(box)
    if bounds is None:
        return None
    x, y = bounds
    il, ih_left, _, uh = fixed(box, x)
    _, ih, ul, _ = fixed(box, y)
    if positive_launch and ih == 0:
        return None
    return (Edge(x, il, uh, not positive_launch or ih_left > 0,
                 not positive_launch or il > 0),
            Edge(y, ih, ul, True, ul > 0))


def vertices(box, z):
    """Independently enumerate the vertices of the closed (I,u) polygon."""
    if not isinstance(z, Surd):
        z = F(z)
    a = (F(1), z+1, z*z)
    lines = [(F(1), F(0), F(0)), (F(0), F(1), F(0))]
    for t, bounds in zip(a, box):
        lines.extend((F(1), t, F(c)) for c in bounds)
    points = []
    for (b, c, d), (e, f, g) in combinations(lines, 2):
        det = b*f - e*c
        if det == 0:
            continue
        I, u = (d*f-g*c)/det, (b*g-e*d)/det
        if I >= 0 and u >= 0 and all(lo <= I+t*u <= hi for t, (lo, hi) in zip(a, box)):
            points.append((I, u))
    return points


def check_slice(box, z):
    il, ih, ul, uh = fixed(box, z)
    points = vertices(box, z)
    initials, increments = zip(*points)
    assert (il, ih, ul, uh) == (min(initials), max(initials), min(increments), max(increments))
    assert (il, uh) in points and (ih, ul) in points
    assert all(I == il for I, u in points if u == uh)
    if ul > 0:
        assert all(I == ih for I, u in points if u == ul)
    else:
        # Approach the excluded upper launch value along the upper I boundary.
        last = None
        for n in (2, 4, 16):
            u = uh/n
            a = (F(1), z+1, z*z)
            I = min(hi-t*u for t, (_, hi) in zip(a, box))
            assert 0 < I < ih and (last is None or I > last)
            assert all(lo <= I+t*u <= hi for t, (lo, hi) in zip(a, box))
            last = I
    return il, ih, ul, uh


def check_boxes():
    bins = list(combinations_with_replacement(range(5), 2))
    grid = [F(i, 4) for i in range(8, 13)]
    valid = open_right = slices = irrational = distinct = 0
    empty_positive = open_left = angle_open = 0
    for box in product(bins, repeat=3):
        edges = projections(box)
        if edges is None:
            continue
        valid += 1
        left, right = edges
        assert left.z_attained and right.z_attained and left.joint_attained
        low, high = zip(*box)
        common = max(low) <= min(high)
        assert common == (right.increment == 0) == (not right.joint_attained)
        if common:
            open_right += 1
            assert (left.z, right.z, right.initial) == (2, 3, min(high))
        assert left.initial <= right.initial and left.increment >= right.increment
        if left.z < right.z or left.increment > right.increment:
            assert left.amplitude()[0] > right.amplitude()[1]
            distinct += 1
        else:
            assert left.amplitude() == right.amplitude()
        irrational += sum(isinstance(e.z, Surd) for e in edges)

        zs = [left.z, *(z for z in grid if left.z < z < right.z), right.z]
        last = None
        for z in zs:
            il, ih, ul, uh = check_slice(box, z)
            slices += 1
            if last is not None:
                assert last[0] <= il and last[1] <= ih
                assert last[2] >= ul and last[3] >= uh
            last = (il, ih, ul, uh)

        pos = projections(box, True)
        if pos is None:
            empty_positive += 1
            assert right.initial == 0
        else:
            assert pos[1] == right
            a = vertices(box, left.z)
            assert pos[0].z_attained == any(I > 0 for I, u in a)
            assert pos[0].joint_attained == any(I > 0 and u == left.increment for I, u in a)
            open_left += not pos[0].joint_attained
            angle_open += not pos[0].z_attained
    print("Boxes", len(bins)**3, "feasible", valid, "zero increment in closure", open_right)
    print("Endpoint and interior checks", slices, "irrational endpoints", irrational)
    print("Separated amplitude bounds", distinct)
    print("Positive launch restriction removes", empty_positive,
          "boxes and opens", open_left, "left joint bounds and", angle_open, "left z bounds")


def check_examples():
    assert fixed(((1, 6), (1, 7), (2, 11)), 2)[3] == F(7, 3)
    box = ((1, 2), (2, 4), (7, 9))
    a, b = projections(box)
    t = (7+root(161))/8
    assert (a.z, a.initial, a.increment) == (t, 0, 4/(t+1))
    assert (b.z, b.initial, b.increment) == (3, F(11, 8), F(5, 8))
    assert inverse["samples"](a.initial, a.increment, a.z) == (a.increment, 4, 7)
    assert inverse["samples"](b.initial, b.increment, b.z) == (2, F(31, 8), 7)
    assert b.amplitude() == (F(5, 8), F(5, 8))
    x, y = projections(box, True)
    assert not x.z_attained and not x.joint_attained and y == b
    lower, upper = a.amplitude()
    assert F(1211702, 10**6) < lower <= upper < F(1211703, 10**6)
    assert F(1155711, 10**6) < a.increment < F(1155712, 10**6)
    assert F(2461072, 10**6) < a.z < F(2461073, 10**6)
    print("Amplitude in the first example starts at 5/8 and ends between 1.211702 and 1.211703")
    box = ((1, 2), (1, 3), (2, 4))
    a, b = projections(box)
    assert a == Edge(2, 0, 1, True, True)
    assert b == Edge(3, 2, 0, True, False)
    assert projections(box, True)[0] == Edge(2, 0, 1, True, False)
    assert projections(((1, 1), (3, 3), (4, 4)), True) is None
    print("Open endpoints and an excluded zero-launch singleton verified")


if __name__ == "__main__":
    check_examples()
    check_boxes()
