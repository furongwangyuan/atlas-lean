"""Exact inverse, admissibility and sharp wind-error checks for Identification.md."""
from fractions import Fraction as Q
from itertools import product


def wind(coeff, d):
    a, b, u = map(Q, coeff)
    return a*d**2 + b*d - u/d


def geometry(x, y):
    return (x*x + x*y + y*y)/(x+y)


def det(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


def recover(depths, winds):
    x, y, z = map(Q, depths)
    p, q, r = map(Q, winds)
    if not 0 < x < y < z:
        raise ValueError("Expected positive, strictly increasing depths")
    m = (q*y-p*x)/(y*y-x*x)
    n = (r*z-q*y)/(z*z-y*y)
    gap = geometry(y, z) - geometry(x, y)
    assert gap == (z-x)*(x*y+x*z+y*z)/((x+y)*(y+z)) > 0
    a = (n-m)/gap
    b = m-a*geometry(x, y)
    fit = (a, b, a*x**3 + b*x**2 - p*x)

    # Independent calculation by Cramer's rule for the three cubic equations.
    ds = x, y, z
    matrix = [(d**3, d**2, -1) for d in ds]
    rhs = [d*w for d, w in zip(ds, winds)]
    determinant = det(matrix)
    assert determinant == (y-x)*(z-y)*(z-x)*(x*y+x*z+y*z) > 0
    for j, value in enumerate(fit):
        other = [row[:j]+(w,)+row[j+1:] for row, w in zip(matrix, rhs)]
        assert value == det(other)/determinant
    assert [wind(fit, d) for d in ds] == list(winds)
    return fit


def factors(depths):
    x, y, z = map(Q, depths)
    a = (x+y)*(y+z)/((y-x)*(z-y)*(x*y+x*z+y*z))
    b = 1/(y-x)+geometry(x, y)*a
    u = x*y/(y-x)+x*x*y*y/(x+y)*a
    s, p = x+z, x*z
    assert b == ((s*s-p)*a-1)/s
    assert u == (p+p*p*a)/s
    return a, b, u


def check_noise(depths, winds):
    base = recover(depths, winds)
    a, b, u = factors(depths)
    for signs in product((-1, 1), repeat=3):
        changed = recover(depths, [w+j for w, j in zip(winds, signs)])
        delta = tuple(t-s for s, t in zip(base, changed))
        assert all(abs(d) <= c for d, c in zip(delta, (a, b, u)))
        if signs == (1, -1, 1):
            assert delta == (a, -b, -u)
        if signs == (-1, 1, -1):
            assert delta == (-a, b, u)


def main():
    ds = (1, 2, 3)
    for coeff in [(8, 1, 0), (Q(13, 2), Q(9, 2), 2), (5, 8, 4)]:
        winds = [wind(coeff, d) for d in ds]
        assert winds[:2] == [9, 34]
        assert all(w > d*coeff[1] for d, w in zip(ds, winds))
        assert recover(ds, winds) == coeff
        check_noise(ds, winds)
        print("two-point family", *coeff, "third wind", winds[2])

    for winds, target in [
        ((5, 8, 9), (-1, 6, 0)), ((1, 6, 15), (2, -1, 0)),
        ((2, Q(9, 2), Q(28, 3)), (1, 0, -1)), ((1, 2, 3), (0, 1, 0)),
        ((0, 7, Q(52, 3)), (2, 0, 2)), ((0, 0, 0), (0, 0, 0)),
    ]:
        assert recover(ds, winds) == target
        print("sign test", *winds, "=>", *target)
    try:
        recover((1, 1, 2), (9, 9, 34))
    except ValueError:
        pass
    else:
        raise AssertionError("Repeated depths were accepted")

    ds = (200, 250, 400)
    winds = (2500000, 5500000, 16750000)
    coeff = (100, 5000, 500000000)
    alt = (91, 8050, 550000000)
    assert recover(ds, winds) == coeff
    assert [wind(alt, d) for d in ds] == [*winds[:2], 16405000]
    assert all(wind(c, d) > c[1]*d for c in (coeff, alt) for d in ds)
    assert tuple(Q(w, 50000000) for w in winds) == (Q(1, 20), Q(11, 100), Q(67, 200))
    check_noise(ds, winds)
    print("SI example", *coeff, "alternative third wind", wind(alt, ds[-1]))
    print("SI unit wind sensitivity", *factors(ds))

    for h in map(Q, (1, "1/2", "1/8", "1/64")):
        ds = (2-h, 2, 2+h)
        check_noise(ds, [wind((8, 1, 0), d) for d in ds])
        assert h*h*factors(ds)[0] == (16-h*h)/(12-h*h)
        print("spacing", h, "northern sensitivity times spacing squared", h*h*factors(ds)[0])
    print("PASS. Exact arithmetic, independent determinant checks, 64 wind corners.")


if __name__ == "__main__":
    main()
