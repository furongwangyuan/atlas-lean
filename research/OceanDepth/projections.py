"""Project three nonnegative coefficients by exact Fourier-Motzkin elimination."""
from fractions import Fraction as F
from math import ceil, floor, gcd, lcm
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

certificate = run_path(str(Path(__file__).with_name("intervals.py")))["certify"]


def integers(row):
    m = lcm(*(x.denominator for x in row))
    return tuple(int(x*m) for x in row)


def eliminate(ineqs, j):
    """Combine each lower bound with every upper bound, preserving zero rows."""
    positive, negative, out = [], [], set()
    for v in ineqs:
        if v[j] > 0:
            positive.append(v)
        elif v[j] < 0:
            negative.append(v)
        else:
            out.add(v)
    for p in positive:
        for n in negative:
            y = tuple(p[j]*b - n[j]*a for a, b in zip(p, n))
            g = gcd(*y)
            if g:
                out.add(tuple(a//g for a in y))
    assert all(row[j] == 0 for row in out)
    return out


def interval(ineqs, i):
    for j in range(3):
        if i != j:
            ineqs = eliminate(ineqs, j)
    assert all(row[i] or row[-1] >= 0 for row in ineqs)
    left = max(F(v[-1], v[i]) for v in ineqs if v[i] < 0)
    right = min(F(v[-1], v[i]) for v in ineqs if v[i] > 0)
    assert left <= right
    return left, right


def projections(m, radius, clip):
    rows = {(-1,0,0,0), (0,-1,0,0), (0,0,-1,0)}
    for z in (200,m,400):
        W = 100*z*z+5000*z-F(500000000,z)
        for sign in (1,-1):
            d = z-sign*radius
            if clip:
                d = min(400,max(200,d))
            # Original unscaled formula with the endpoint wind on the right.
            rows.add(integers((sign*d*d, sign*d, F(-sign,d), sign*W+10000)))
    result = [interval(rows, j) for j in range(3)]

    # Construct the same inputs again for the independent primal/dual method.
    measured = []
    for z in (200, m, 400):
        w = F(100*z**3 + 5000*z**2 - 500000000, z)
        lo, hi = z - radius, z + radius
        if clip:
            lo, hi = max(200, lo), min(400, hi)
        measured.append((lo, hi, w - 10000, w + 10000))
    other = certificate(measured)
    assert result == [(other["min " + c], other["max " + c]) for c in "ABU"]
    return result


for r in (F(1, 2), F(1)):
    box = projections(250, r, False)
    A, B, U = box
    assert A[0]*(200-r)**3>U[1]
    rounded=[(floor(lo*k),ceil(hi*k)) for (lo,hi),k in zip(box,(1000,100,1))]
    if r==1:
        assert A[1]==F(1327312500,11926987) and B[0]==0
        assert rounded == [(86982,111287),(0,1087935),(373245400,645395305)]
    else:
        assert rounded == [(92708,107131),(179310,829250),(421256054,581358415)]
    print("Projected SI intervals at depth radius",r,box)

for r, clip, targets in [(F(0),False,(294,294,294)), (F(1,2),False,(286,286,286)),
                         (F(1,2),True,(286,287,287))]:
    rankings = [[], [], []]
    for m in range(201,400):
        for rank, (lo,hi) in zip(rankings,projections(m,r,clip)):
            rank.append((hi-lo,m))
    for v, rank, target in zip("ABU", rankings,targets):
        rank.sort()
        (first,best),(second,other)=rank[:2]
        assert first < second and best==target
        if clip and v=="A":
            assert F(8155,10**9)<second-first<F(8165,10**9)
        print("Radius",r,"clip",clip,v,"best",best,"second",other,"gap",second-first)

print("All 3594 exact endpoints match the independent primal/dual calculation.")
