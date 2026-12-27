"""Exact checks of finite thermal launches. Run with python3 -IB finite.py."""

from fractions import Fraction as Q
from itertools import product
from math import acos, asin, isclose, isfinite, pi, sqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

KAPPA = Q(3, 2)


def delta(c):
    return (1-c)*(3-c)/(4*c)


def peak_power(c):
    return c**2*(3-c)/(1+c)


def peak_geometry(d):
    """Return the peak cosine, one minus that cosine and phase for a positive release."""
    if not isfinite(d) or d <= 0:
        raise ValueError("The release parameter must be finite and positive.")
    if d <= 1:
        # Solve b^2 + (2 + 4d)b = 4d directly. The cosine can round to one.
        t = 1+2*d
        b = 4*d/(t+sqrt(t*t+4*d))
        return 1-b, b, 2*asin(sqrt(b/2))
    # Scale the cosine equation by 1/d before any squaring.
    r = 1/d
    c = 3*r/(2*(1+r)+sqrt(4+8*r+r*r))
    return c, 1-c, acos(c)


def check_geometry():
    for exponent in (60, 500, 1000):
        d = 2.0**-exponent
        c, b, phase = peak_geometry(d)
        assert c == 1 and b == 2*d and isclose(phase, 2*sqrt(d), rel_tol=2e-15)
        assert d+b == 3*d
    for cosine in (Q(1, 1000), Q(1, 3), Q(1, 2), Q(999, 1000)):
        c, b, phase = peak_geometry(float(delta(cosine)))
        assert isclose(c, float(cosine), rel_tol=2e-15)
        assert isclose(b, float(1-cosine), rel_tol=2e-15)
        assert isclose(phase, acos(float(cosine)), rel_tol=2e-14)
    c, b, phase = peak_geometry(2.0**1000)
    assert c == 0.75*2.0**-1000 and b == 1 and isclose(phase, pi/2, rel_tol=2e-15)
    print("Peak geometry verified at eight release scales.")


def gaps(c, d):
    """Check the two polynomial certificates at enough points to identify them."""
    x0 = 1-c
    maximum = x0**2*(2-x0)**2/(d+x0)**3
    left = maximum*d**3/x0**2
    right = maximum*(d+2)**3/(2-x0)**2
    assert left > maximum*d**3/(2-x0)**2
    # Five distinct rational inputs suffice for degree at most four.
    for x in (Q(0), Q(1, 2), Q(1), Q(3, 2), Q(2)):
        gap = maximum*(d+x)**3 - x**2*(2-x)**2
        quadratic = x*(2-x) + ((2-x)*left + x*right)/2
        assert gap == (x-x0)**2*quadratic
        assert quadratic >= maximum*(d+x)**3/(2-x0)**2
        uniform = 4*(d+x)**3 - 27*d*x*x
        assert uniform == (x-2*d)**2*(4*x+d)


def peaks():
    """Compare physical momentum and volume at the two distinct maxima."""
    count = 0
    values = [Q(1, 7), Q(1), Q(3, 2)]
    cosines = [Q(1, 1000), Q(1, 17), Q(1, 3), Q(1, 2), Q(3, 5), Q(9, 10), Q(999, 1000)]
    for c in cosines:
        d = delta(c)
        gaps(c, d)

        def gradient(x):
            return 4*(1+d)*x-x**2-3

        assert gradient(c) == 0 and gradient(c/2) < 0 < gradient((1+c)/2)
        assert 0 < peak_power(c) < 1
        assert 1-peak_power(c) == (1-c)*(1+2*c-c*c)/(1+c)
        for mu, a, b, n, gs in product(values, repeat=5):
            alpha = a/(3*mu)
            omega2 = n**2/gs
            scale4 = 4*a*b/(3*mu**2*n**2)
            ri4 = d*scale4
            speed4 = omega2**2*scale4/(4*alpha)**4
            # P_S = B sin(tau)/(gamma_S omega), w_S = P_S/(mu R^3).
            ps2 = b**2*(1-c**2)/(gs**2*omega2)
            rs4 = ri4 + 4*alpha*b*(1-c)/(mu*gs*omega2)
            ws4 = ps2**2/(mu**4*rs4**3)
            assert rs4/ri4 == 3*(1+c)/(3-c)
            assert ws4 == speed4*(1-c*c)**2/(d+1-c)**3
            for k in (Q(1), KAPPA, Q(2, 3)):
                gu = k*gs
                tu2 = mu*gu*ri4/(alpha*b)
                ru4 = ri4 + 2*alpha*b*tu2/(mu*gu)
                wu4 = (b/gu)**4*tu2**2/(mu**4*ru4**3)
                assert tu2*omega2 == 4*k*d and ru4 == 3*ri4
                assert wu4 == b**2/(27*mu**2*gu**2*alpha**2*ri4)
                assert ws4/wu4 == k**2*peak_power(c)
                count += 1
    assert delta(Q(1, 2)) == Q(5, 8)
    assert KAPPA**2*peak_power(Q(1, 2)) == Q(15, 16)
    assert delta(Q(3, 5)) == Q(2, 5)
    assert KAPPA**2*peak_power(Q(3, 5)) == Q(243, 200)
    print(f"Physical peak comparisons checked exactly: {count}")
    print(f"Pairs of polynomial gap certificates checked: {len(cosines)}")


def integrate(initial, duration, derivative):
    """Fourth-order Runge-Kutta steps for the dimensional equations."""
    steps = 1024
    dt = duration/steps
    state = initial

    def stage(slope, h):
        return tuple(value+h*rate for value, rate in zip(state, slope))

    for _ in range(steps):
        k1 = derivative(state)
        k2 = derivative(stage(k1, dt/2))
        k3 = derivative(stage(k2, dt/2))
        k4 = derivative(stage(k3, dt))
        state = tuple(x+dt*(a+2*b+2*c+d)/6
                      for x, a, b, c, d in zip(state, k1, k2, k3, k4))
    return state


def trajectories():
    """Check the closed forms with ordinary floating point, independent of bisection."""
    count = 0
    a, n, buoyancy = 0.46, 0.77, 1.06
    grid = product((0.02, 0.4, 0.625, 3, 100), (1.2, 4*pi/3), (0.7, 1), (2/3, 1, 1.5))
    for d, mu, gs, k in grid:
        alpha = a/(3*mu)
        omega = n/sqrt(gs)
        r0 = (4*alpha*buoyancy/(mu*n*n))**0.25
        ri = r0*d**0.25
        c, b, phase = peak_geometry(d)
        tu = ri**2*sqrt(mu*k*gs/(alpha*buoyancy))
        wu = sqrt(buoyancy/(mu*k*gs*alpha))/(3**0.75*ri)
        ws = wu*(k*k*peak_power(c))**0.25
        neutral_speed = omega*r0/(4*alpha)/(d+1)**0.75
        # Each row starts again from release. The last column is the target radius.
        cases = [(phase/omega, n, gs, ws, r0*(d+b)**0.25),
                 (tu, 0, k*gs, wu, ri*3**0.25),
                 (pi/(2*omega), n, gs, neutral_speed, r0*(d+1)**0.25),
                 (pi/omega, n, gs, 0, r0*(d+2)**0.25)]
        for duration, frequency, gamma, speed, radius in cases:
            def balances(state):
                volume, p, h, _ = state
                w = p/volume
                return a*(volume/mu)**(2/3)*w, h/gamma, -frequency**2*p, w

            initial = (mu*ri**3, 0, buoyancy, 0)
            v, p, _, z = integrate(initial, duration, balances)
            for actual, expected in ((p/v, speed), ((v/mu)**(1/3), radius),
                                     (z, (radius-ri)/alpha)):
                assert abs(actual-expected) < 1e-8*max(1, abs(expected))
            count += 1
    print(f"Numerical trajectory endpoints checked: {count}")


def trig(x, shift):
    """Bound cos (shift 0) or sinc (shift 1) by sums through terms 15 and 16."""
    assert 0 < x <= 2 and shift in (0, 1)
    term = result = Q(1)
    for j in range(1, 17):
        n = 2*j+shift
        term *= -x*x/((n-1)*n)
        result += term
    # Every omitted pair decreases in absolute value.
    return result-term, result


def power_interval(tau, d):
    """Bound the fourth power of the simultaneous speed ratio. None means infinity."""
    low, high = trig(tau, 1)
    assert 0 < low < high < 1
    if d is None:
        return (KAPPA*low)**4, (KAPPA*high)**4
    cmin, cmax = trig(tau, 0)
    assert -1 < cmin < cmax < 1 and d >= 0
    volume = d + tau*tau/(2*KAPPA)
    return ((KAPPA*low)**4*(volume/(d+1-cmin))**3,
            (KAPPA*high)**4*(volume/(d+1-cmax))**3)


def same_time_sign(tau, d):
    lo, hi = power_interval(tau, d)
    assert lo > 1 or hi < 1, "Increase the order of the trigonometric enclosures."
    return 1 if lo > 1 else -1


def decreasing_root(sign, lo, hi):
    """Keep strict signs at both ends of an exact bisection."""
    assert sign(lo) > 0 > sign(hi)
    for _ in range(56):
        mid = (lo+hi)/2
        if sign(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert sign(lo) > 0 > sign(hi)
    return lo, hi


def enclose(interval, digits=12):
    """Write strict outward decimal bounds without binary floating point."""
    lo, hi = interval
    scale = 10**digits
    i, j = (scale*lo)//1, -((-scale*hi)//1)
    assert 0 <= Q(i, scale) <= lo < hi <= Q(j, scale) and j == i+1

    def show(n):
        return f"{n//scale}.{n%scale:0{digits}d}"

    return f"({show(i)}, {show(j)})"


def thresholds():
    c1, c2 = decreasing_root(lambda c: 1-KAPPA**2*peak_power(c), Q(1, 2), Q(3, 5))
    d1, d2 = delta(c2), delta(c1)
    assert Q(2, 5) < d1 < d2 < Q(5, 8)
    print(f"Equal maxima for kappa = {KAPPA}: c in {enclose((c1, c2))}")
    print(f"Equal maxima for kappa = {KAPPA}: delta in {enclose((d1, d2))}")
    last = Q(0)
    for d in (Q(0), Q(2, 5), Q(5, 8), Q(1), None):
        bounds = decreasing_root(lambda t: same_time_sign(t, d), Q(1, 2), Q(2))
        assert last < bounds[0]
        last = bounds[1]
        label = "infinity" if d is None else str(d)
        print(f"Equal instantaneous speeds for delta = {label}: tau in {enclose(bounds)}")


if __name__ == "__main__":
    peaks()
    thresholds()
    check_geometry()
    trajectories()
