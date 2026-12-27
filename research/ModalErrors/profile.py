"""Independent checks of the two signed modal profiles. Python standard library only."""

from fractions import Fraction as Q
from math import cos, fsum, pi, sin


if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def arctan_interval(q, count=44):
    """Adjacent partial sums for arctan(1/q), starting with an even term count."""
    assert q > 1 and count % 2 == 0
    low = sum(Q((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(count))
    return low, low + Q(1, (2*count+1)*q**(2*count+1))


def midpoint_boxes():
    """Outward bounds for finite midpoint deficits only. No infinite modal sum."""
    a, b = arctan_interval(5)
    c, d = arctan_interval(239)
    lower_pi, upper_pi = 16*a-4*d, 16*b-4*c
    assert Q('3.14159') < lower_pi < upper_pi < Q('3.14160')
    assert upper_pi-lower_pi < Q(1, 10**60)
    partial = Q()
    boxes = {}
    for m in range(513):
        lo = Q(1, 10)-4*partial/(5*lower_pi**2)
        hi = Q(1, 10)-4*partial/(5*upper_pi**2)
        assert 0 < lo <= hi and hi-lo < Q(1, 10**60)
        if m:
            assert hi < boxes[m-1][0]
        boxes[m] = lo, hi
        partial += Q(1, (2*m+1)**2)
    return boxes


def outward(box, digits=15):
    lo, hi = box
    scale = 10**digits
    a = (lo*scale)//1
    b = -((-hi*scale)//1)
    assert Q(a, scale) <= lo <= hi <= Q(b, scale)
    assert a <= b <= a+1
    return f"[0.{a:0{digits}d}, 0.{b:0{digits}d}]"


def deflection(t):
    return t*(t-1)/10


def initial(x):
    return min(x, 2-x)/10


def continued(t):
    return -deflection(-t) if t < 0 else deflection(t)


def integrate_profile(f, length, n, panels):
    """Composite Simpson quadrature in physical coordinates. The kink is a panel boundary."""
    assert panels % 4 == 0
    step = length/panels
    k = n*pi/length
    # The endpoint displacements vanish for both profiles.
    return step/3 * fsum((4 if i % 2 else 2)*f(i*step)*sin(k*(i*step))
                         for i in range(1, panels))


def amplitudes():
    """Obtain the signed coefficients independently from the two shapes."""
    coeffs = {}
    for n in range(1, 65):
        pairs = [(2*integrate_profile(deflection, 1, n, panels),
                  integrate_profile(initial, 2, n, panels)) for panels in (8192, 16384)]
        b, c = pairs[-1]
        assert abs(b-pairs[0][0]) < 2e-13 and abs(c-pairs[0][1]) < 2e-13
        if n % 2 == 0:
            assert abs(b) < 1e-15 and abs(c) < 1e-15
        else:
            assert abs(b+4/(5*(n*pi)**3)) < 2e-14
            assert abs(c-4*(-1)**((n-1)//2)/(5*(n*pi)**2)) < 2e-14
            coeffs[n] = b, c
    return coeffs


def check_grid(m, coeffs, box):
    terms = [(n*pi, b, c) for n, (b, c) in coeffs.items() if n < 2*m]
    assert len(terms) == m

    def beam(t):
        return fsum(b*sin(k*t) for k, b, _ in terms)

    def slope(t):
        return fsum(k*b*cos(k*t) for k, b, _ in terms)

    def string(x):
        return fsum(c*sin(k*x/2) for k, _, c in terms)

    def shifted_error(x):
        t = (x-1)/2
        return continued(t)-beam(t)

    def difference(x, h):
        return (shifted_error(x+h)-shifted_error(x-h))/(2*h)

    points = 512
    displacements, slopes = [], []
    for i in range(points+1):
        x = 2*i/points
        t = (x-1)/2
        delta = initial(x)-string(x)
        assert abs(slope(t)+string(x)) < 2e-11
        assert abs(((2*abs(t)-1)/10-slope(t))+delta) < 2e-11
        # The extrapolation also cancels the O(h) term at the odd extension point.
        h = 2**-16
        dx = 2*difference(x, h/2)-difference(x, h)
        assert abs(dx+delta/2) < 2e-9
        displacements.append(abs(delta))
        y = i/points
        slopes.append(abs((2*y-1)/10-slope(y)))

    exact = float(sum(box)/2)
    assert abs(initial(1)-string(1)-exact) < 2e-11
    assert abs(slopes[0]-exact) < 2e-11 and abs(slopes[-1]-exact) < 2e-11
    assert max(displacements[:points//2]+displacements[points//2+1:]) < exact-1e-8
    assert max(slopes[1:-1]) < exact-1e-8


def main():
    boxes = midpoint_boxes()
    coeffs = amplitudes()
    orders = [0, 1, 2, 3, 4, 8, 16, 32]
    for m in orders:
        check_grid(m, coeffs, boxes[m])
    print("Physical quadrature at two resolutions: modes 1 through 64 on both intervals.")
    print("Signed derivative, factor 1/2 and extremizers: 8 truncations on two 513-point grids.")
    print("Exact positive, strictly decreasing midpoint deficits checked for M=0 through 512.")
    for m in [0, 1, 2, 8, 32, 128, 512]:
        print(f"M={m:3d}  {outward(boxes[m])}")


if __name__ == "__main__":
    main()
