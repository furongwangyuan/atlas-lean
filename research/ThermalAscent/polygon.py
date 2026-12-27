"""Independent checks of the projection formulas by clipping in reading coordinates."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from json import dumps
from math import comb
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

SOURCE = Path(__file__).resolve().parent
api = run_path(str(SOURCE / "projections.py"))
fixed, projections = api["fixed"], api["projections"]


def clip(poly, side):
    """Clip a closed polygon (possibly a segment or a point) to side >= 0."""
    if not poly:
        return []
    out = []
    p = poly[-1]
    a = side(*p)
    for q in poly:
        b = side(*q)
        if (a < 0) != (b < 0):
            t = a / (a-b)
            out.append(tuple(x + t*(y-x) for x, y in zip(p, q)))
        if b >= 0:
            out.append(q)
        p, a = q, b
    return [v for j, v in enumerate(out) if v not in out[:j]]


def polygon(box, z):
    """Map the surviving corners from the first two readings back to (I,u)."""
    (a,b), (c,d), (e,f) = box
    poly = [(a,c), (b,c), (b,d), (a,d)]
    slope = z - 1/z
    for side in (lambda p,q: q-p, lambda p,q: (1+z)*p-q,
                 lambda p,q: p+slope*(q-p)-e, lambda p,q: f-p-slope*(q-p)):
        poly = clip(poly, side)
    return [(p-(q-p)/z, (q-p)/z) for p,q in poly]


def physical(face, strict):
    """The midpoint of a positive-I point and a positive-u point suffices."""
    return any(u > 0 for i,u in face) and (not strict or any(i > 0 for i,u in face))


@lru_cache(maxsize=None)
def independent_weight(z, n=24):
    """Square a bracket of arcsin(t)/t, using t^2 = (3-z)/4."""
    h = (3-z)/4
    def term(j):
        return F(comb(2*j, j), 4**j * (2*j+1)) * h**j
    partial = sum(term(j) for j in range(n))
    return partial**2, (partial + F(4,3)*term(n))**2


def check(box, counts):
    counts["boxes"] += 1
    bounds = projections(box)
    strict_bounds = projections(box, True)
    grid = [F(2), F(13,6), F(9,4), F(5,2), F(11,4), F(17,6), F(3)]
    if bounds:
        counts["feasible"] += 1
        x,y = [b.z for b in bounds]
        for z in (x,y):
            if z not in grid:
                grid.append(z)
        counts["singleton_z"] += x == y
        counts["singleton_I"] += bounds[0].initial == bounds[1].initial
        counts["singleton_u"] += bounds[0].increment == bounds[1].increment
        counts["no_positive_launch"] += strict_bounds is None
        counts["open_right"] += not bounds[1].joint_attained
        if strict_bounds:
            counts["open_left_joint"] += not strict_bounds[0].joint_attained
            counts["open_left_z"] += not strict_bounds[0].z_attained
    poly_at = []
    last = None
    for z in sorted(grid):
        corners = polygon(box, z)
        counts["slices"] += 1
        valid = physical(corners, False)
        assert valid == (bounds is not None and x <= z <= y)
        if not valid:
            continue
        counts["feasible_slices"] += 1
        poly_at.append((z, corners))
        i,u = zip(*corners)
        il,ih,ul,uh = min(i),max(i),min(u),max(u)
        assert fixed(box,z) == (il,ih,ul,uh)
        assert (il,uh) in corners and (ih,ul) in corners
        if last:
            assert last[0] <= il and last[1] <= ih and last[2] >= ul and last[3] >= uh
        last = il,ih,ul,uh
    for strict, edges in enumerate((bounds,strict_bounds)):
        assert (edges is not None) == any(physical(p,strict) for _,p in poly_at)
        if edges is None:
            continue
        for edge in edges:
            i,u = edge.initial,edge.increment
            face = next(p for z,p in poly_at if z == edge.z)
            assert (i,u) in face
            assert edge.z_attained == physical(face,strict)
            assert edge.joint_attained == physical([(i,u)],strict)
            for coord,level in enumerate((i,u)):
                assert edge.joint_attained == any(
                    physical([v for v in p if v[coord] == level],strict) for _,p in poly_at)
            counts["edges"] += 1
            if isinstance(edge.z, F):
                a,b = independent_weight(edge.z)
                lo,hi = edge.amplitude(terms=12)
                assert lo <= u*a <= u*b <= hi
                counts["rational_amplitude_brackets"] += 1


if __name__ == "__main__":
    assert fixed(((1,6),(1,7),(2,11)),2)[3] == F(7,3)
    counts = Counter()
    bins = list(combinations_with_replacement([F(0),F(1,3),F(1),F(2),F(5)], 2))
    for box in product(bins, repeat=3):
        check(box, counts)
    for raw in (((1,1),(3,3),(4,4)), ((2,2),(4,4),(5,5)), ((1,2),(2,4),(7,9)),
                ((1,2),(1,3),(2,4)), ((1,1),(3,3),(5,5))):
        check(tuple(tuple(map(F, pair)) for pair in raw), counts)
    hashes = {p.name:sha256(p.read_bytes()).hexdigest() for p in
              (Path(__file__), SOURCE / "projections.py", SOURCE / "inversion.py")}
    print(dumps({"counts": counts, "sha256": hashes}, indent=2, sort_keys=True))
