"""Independent exact cross-checks for the ratio of two thermal similarity speeds."""

from fractions import Fraction as Q
from itertools import product
from math import factorial, isqrt


def bracket_text(pair, digits=15):
    """Round both rational endpoints outwards without binary floats."""
    lower, upper = pair
    assert lower <= upper and lower >= 0
    scale = 10**digits
    def show(i):
        return f"{i//scale}.{i%scale:0{digits}d}"
    return f"[{show((lower*scale)//1)}, {show(-((-upper*scale)//1))}]"


def fourth_bounds(pair, bits=160):
    """Integer fourth-root enclosures on a dyadic grid."""
    def floor(x):
        t = (x.numerator << (4*bits)) // x.denominator
        return isqrt(isqrt(t))
    low, high = pair
    assert Q(0) <= low <= high
    a, b = Q(floor(low), 1 << bits), Q(floor(high) + 1, 1 << bits)
    assert a**4 <= low and high < b**4
    return a, b


def trig(x, sinc=False, pairs=14):
    """Enclose cos(x) or sinc(x) by consecutive alternating partial sums."""
    assert 0 < x < 4 and pairs >= 2
    term = acc = Q(1)
    for k in range(1, 2*pairs+1):
        n = 2*k + int(sinc)
        term *= -x*x / ((n-1)*n)
        acc += term
    # For the omitted tail all consecutive term ratios are strictly below 1.
    return acc-term, acc


def half_ratio_fourth(tau):
    lo, hi = trig(tau/2)
    sl, sh = trig(tau/2, True)
    assert 0 < lo <= hi < 1 and 0 < sl <= sh < 1
    return lo**4/sh**2, hi**4/sl**2


def direct_ratio_fourth(tau):
    # The dimensionless profile in the two submitted laws has no sinc factor.
    cl, ch = trig(tau)
    sl, sh = trig(tau, True)
    assert ch < 1 and sl > 0
    return (tau**2 * (tau*sl)**4 / (8*(1-cl)**3),
            tau**2 * (tau*sh)**4 / (8*(1-ch)**3))


def crossover():
    """Locate the positive crossing at which the two actual PR speeds agree."""
    def sign(tau):
        a, b = half_ratio_fourth(tau)
        assert 3*a > 2 or 3*b < 2
        return 1 if 3*a > 2 else -1
    lo, hi = Q(1, 2), Q(3, 2)
    assert sign(lo) == 1 and sign(hi) == -1
    for _ in range(64):
        m = (lo + hi)/2
        if sign(m) > 0:
            lo = m
        else:
            hi = m
    assert sign(lo) == 1 and sign(hi) == -1 and hi-lo == Q(1, 2**64)
    print("Crossover in tau = N t:", bracket_text((lo, hi), 17))


def series():
    """Recover coefficients by equating powers in r^2 sinc(tau/2)=(1+cos(tau))/2."""
    r = [Q(1)]
    for k in range(1, 5):
        rhs = Q((-1)**k, 2*factorial(2*k))
        known = Q(0)
        for j, a in enumerate(r):
            for n, b in enumerate(r):
                i = k-j-n
                if i >= 0:
                    known += a*b*Q((-1)**i, 4**i * factorial(2*i+1))
        r.append((rhs-known)/2)
    assert r[:3] == [1, Q(-5, 48), Q(1, 2560)]
    print("Coefficients of tau^(0,2,4,6,8):", ", ".join(str(x) for x in r))


def samples():
    print("Inertia-only coefficient:", bracket_text(fourth_bounds((Q(3, 2), Q(3, 2)))))
    previous = Q(1)
    for tau in map(Q, ("1/1000000", "1/1000", "1/8", "1/2", "1", "2", "3", "3.14159")):
        a, b = half_ratio_fourth(tau)
        c, d = direct_ratio_fourth(tau)
        # Intersection tests the algebraic half-angle reduction at the sampled time.
        assert max(a, c) <= min(b, d)
        lo, hi = fourth_bounds((max(a, c), min(b, d)))
        assert 0 < lo <= hi < previous and 1-lo <= tau*tau/8
        previous = lo
        pr = fourth_bounds((Q(3, 2)*a, Q(3, 2)*b))
        print(f"tau={tau}: matched {bracket_text((lo, hi), 16)}, PR {bracket_text(pr, 16)}")
        if tau == Q(1, 1000000):
            deficit = ((1-hi)/tau**2, (1-lo)/tau**2)
            quartic = ((lo-1+Q(5, 48)*tau**2)/tau**4,
                       (hi-1+Q(5, 48)*tau**2)/tau**4)
            assert all(abs(x-Q(5, 48)) < Q(1, 10**14) for x in deficit)
            assert all(abs(x-Q(1, 2560)) < Q(1, 10**14) for x in quartic)
            print("  (1-r)/tau^2:", bracket_text(deficit, 17))
            print("  (r-1+5*tau^2/48)/tau^4:", bracket_text(quartic, 17))


def scales():
    # Numerical units are fixed. Work with the fourth powers of all length and speed scales.
    count = 0
    positives = tuple(map(Q, ("1/5", "1", "3/2", "7")))
    for mu, a, buoyancy, n, gamma in product(positives, repeat=5):
        omega2 = n**2/gamma
        radius4 = 4*a*buoyancy/(3*mu**2*n**2)
        height4 = (3*mu/(4*a))**4 * radius4
        speed4 = height4*omega2**2
        qscale4 = (buoyancy/gamma)**4 / omega2**2
        assert speed4 * mu**4 * radius4**3 == qscale4
        uniform4 = 27*mu**2*buoyancy/(8*gamma*a**3)
        assert 8*speed4/omega2 == uniform4
        alpha = a/(3*mu)
        f0 = buoyancy/mu
        assert radius4 == 4*alpha*f0/n**2 and height4 == radius4/(4*alpha)**4
        assert uniform4 == f0/(8*gamma*alpha**3)
        if gamma == 1:
            assert 64*a**3*speed4 == 27*mu**2*buoyancy*n**2
        if gamma == Q(3, 2):
            assert uniform4 == 9*mu**2*buoyancy/(4*a**3)
        count += 1
    print(f"{count} exact parameter checks of momentum, speed, radius, height and inertia scales.")


if __name__ == "__main__":
    scales()
    series()
    samples()
    crossover()
