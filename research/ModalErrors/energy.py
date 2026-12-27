"""Compare physical derivatives and sparse cosine expansions by quadrature."""

from math import cos, sin, pi, fsum, isclose
from itertools import combinations
from random import Random

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def simpson(f, a, b, n):
    assert n > 0 and n % 2 == 0
    h = (b-a) / n
    return h/3 * fsum((1 if i in (0, n) else 2 if i % 2 == 0 else 4) * f(a+i*h)
                      for i in range(n+1))


def physical(m):
    # Independent input formulas, before the spatial shift.
    rows = [(n*pi, -4/(5*(n*pi)**3), 4*(-1)**j/(5*(n*pi)**2))
            for j, n in enumerate(range(1, 2*m, 2))]

    def curvature(t):
        return fsum(-f*f*b*sin(f*t) for f, b, _ in rows)

    def slope(x):
        return fsum(0.5*f*c*cos(0.5*f*x) for f, _, c in rows)

    midpoint = fsum(c*sin(f/2) for f, _, c in rows)
    missing = 1 - 10*midpoint
    at_zero = fsum(f*b for f, b, _ in rows)
    assert abs(10*abs(-0.1-at_zero) - missing) < 1e-13
    for n in (1024, 2048):
        beam = 25*simpson(lambda x: (0.2-curvature(x))**2, 0, 1, n)
        left = simpson(lambda x: (0.1-slope(x))**2, 0, 1, n)
        right = simpson(lambda x: (-0.1-slope(x))**2, 1, 2, n)
        assert abs(left-right) < 1e-14
        tol = 2e-8 * (1024/n)**4
        assert abs(beam-missing) < tol, (m, n, beam, missing)
        assert abs(50*(left+right)-missing) < tol
    return missing


def weight(j):
    return 1/(2*j+1)**2


def test_support(s, rng):
    m = len(s)
    k = sum(j >= m for j in s)
    d = fsum(weight(m-k+j)-weight(m+j) for j in range(k))
    # Use a direct integral for the projection coefficients.
    w = [(2*j+1)*pi/2 for j in s]
    b = [2*simpson(lambda x: cos(f*x), 0, 1, 1024) for f in w]
    a = [v + rng.randrange(-24, 25)/16 for v in b]
    v = simpson(lambda x: (1-fsum(c*cos(f*x) for f,c in zip(w,a)))**2, 0, 1, 2048)
    penalty = fsum((x-y)**2 for x,y in zip(a,b))/2
    lhs = v-penalty
    assert isclose(lhs, 1-8/pi**2*fsum(map(weight,s)), abs_tol=2e-9, rel_tol=0)
    floor = 1+8/pi**2*(d-fsum(map(weight, range(m))))
    assert floor <= lhs+2e-9
    expected = tuple(range(m-k)) + tuple(range(m,m+k))
    assert (abs(lhs-floor) < 2e-9) == (s == expected), (s, lhs, floor)
    return int(s == expected)


if __name__ == "__main__":
    losses = [physical(m) for m in range(25)]
    assert all(a>b>0 for a,b in zip(losses,losses[1:]))
    assert losses[20] > 0.01 > losses[21]
    print("25 cutoffs, both physical intervals and two resolutions.")
    print("20 and 21 odd modes:", *(f"{x:.12f}" for x in losses[20:22]))
    rng = Random(132049)
    sets = [s for m in range(5) for s in combinations(range(8),m)]
    hits = sum(test_support(s, rng) for s in sets)
    assert hits == 15 and len(sets) == 163
    print("163 perturbed projections, 15 optimal support cases.")
