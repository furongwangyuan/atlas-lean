"""Independent synthetic calibration checked by exact rational integration bounds.

The settings are r=t=s=1, R=2, Q=4*pi. The only imported numerical
primitives are the rational Taylor and logarithm bounds in storage.py.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Assertions are required.")

S = run_path(str(Path(__file__).with_name("storage.py")))
K = F(4)


@lru_cache(maxsize=20)
def well(u):
    """Same Taylor degree at both integration limits, plus a tail bound."""
    assert 0 < u <= 4
    _, _, jl, jh = S["taylor"](u)
    ll, lh = S["log_large"](S["CUTOFF"]/u)
    low = ll + S["J_LO"] - jl
    high = lh + S["J_HI"] - jh + S["EXP_HI"]/S["CUTOFF"]
    assert 0 < low < high and high-low < F(1, 10**28)
    return low, high


def compare(u, q):
    """Compare W(ku) with q W(u). Never decide by rounding."""
    a, b = well(u)
    c, d = well(K*u)
    if c > q*b:
        return 1
    if d < q*a:
        return -1
    raise ArithmeticError("Sign unresolved at the current precision.")


def invert(a, b):
    """Enclose u, T and S from two readings, without a rounded value of pi."""
    a, b = F(a), F(b)
    assert 0 < b < a
    q = b/a
    x, y = F(1, 2), F(1)
    assert compare(y, q) < 0  # specific to these data
    while compare(x, q) < 0:
        y, x = x, x/2
        assert x >= F(1, 2**220)
    for _ in range(58):
        mid = (x+y)/2
        if compare(mid, q) > 0:
            x = mid
        else:
            y = mid
    assert compare(x, q) > 0 > compare(y, q)
    tl, th = well(y)[0]/a, well(x)[1]/a
    # Positive interval arithmetic does not assume u W(u) is monotone.
    sl, sh = 4*x*tl, 4*y*th
    for lo, hi in ((x, y), (tl, th), (sl, sh)):
        assert 0 < lo < hi and (hi-lo)/lo < F(1, 10**16)
    # Directly check both forward equations on the resulting intervals.
    for z, reading in ((F(1), a), (K, b)):
        assert well(z*y)[0]/th < reading < well(z*x)[1]/tl
    return (x,y), (tl,th), (sl,sh)


def outward(pair, digits=12):
    """Round a strict rational bracket outward, with a decimal exponent."""
    x, y = pair
    exponent = 0
    while y < 1:
        x *= 10
        y *= 10
        exponent -= 1
    scale = 10**digits
    a, b = x*scale//1, -(-y*scale//1)
    assert b == a+1
    return "(" + S["fixed"](a, digits) + ", " + S["fixed"](b, digits) + ") * 10^" + str(exponent)


def main():
    grid = {}
    for a in map(F, ("1.9", "2", "2.1")):
        for b in map(F, ("0.9", "1", "1.1")):
            grid[a, b] = invert(a, b)
    for (a,b), first in grid.items():
        for (c,d), second in grid.items():
            if a >= c and b <= d and (a,b) != (c,d):
                assert second[0][1] < first[0][0]
                assert first[1][1] < second[1][0]
    series = [
        ("Central", grid[F(2), F(1)]),
        ("Minimum T", grid[F("2.1"), F("0.9")]),
        ("Maximum T", grid[F("1.9"), F("1.1")]),
        ("Close readings", invert(2, "1.98")),
    ]
    for label, values in series:
        print(label)
        for name, pair in zip(("u", "T", "S"), values):
            print(name, outward(pair))
    # A=[2,3], B=[1,2]. Choose a=2 and b=2*ratio(4,u).
    prev = 0
    for n in (6, 12, 24, 48, 96):
        u = F(1, 10**n)
        assert compare(u, F(1,2)) > 0 > compare(u, F(1))
        tl, th = (w/2 for w in well(u))
        assert prev < tl
        prev = th
        print("Touching bands, u=10^-" + str(n), "T", outward((tl, th)))
    print("Ten inversions, nine ordered grid points and five overlap witnesses passed.")


if __name__ == "__main__":
    main()
