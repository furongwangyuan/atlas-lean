"""Approximate common-grid constants by two independent changes of variable.

Pure Python 3.10+ with no packages. Run as python3 -IB joint_limits.py.
These floating-point checks illustrate the analytic limits in JointLimit.md.
"""

from math import exp, fsum, isclose, pi, sqrt


S, B, U = 1.0, 0.01, 10.0
AMOUNTS = (5.0, 20.0, 40.0)


def simpson(f, a, b, n):
    """Composite Simpson rule on an even number of uniform subintervals."""
    assert n > 0 and n % 2 == 0
    h = (b-a)/n
    return h/3 * fsum([f(a), f(b)] +
                      [(4 if j%2 else 2) * f(a+j*h) for j in range(1, n)])


def constants(amounts, n):
    """Return cubes of integrals computed in log k and square root of k."""
    def log_integrand(z):
        k = exp(z)
        density = sqrt(B*S)/(2*k**1.5) * exp(pi*B/4 * (2-S/k-k/S))
        total = fsum(v*abs(v-U)*exp(-v*k) for v in amounts)
        return k*(density*total/24)**(1/3)

    def root_integrand(t):
        if t == 0:
            return 0.0
        k = t*t
        # Factor out the common k^(-1/2) before multiplying by dk/dt.
        total = fsum(v*abs(v-U) * exp(-(v+pi*B/(4*S))*k) for v in amounts)
        return 2*(sqrt(B*S)*total/48)**(1/3) * exp(pi*B/12 * (2-S/k))

    return (simpson(log_integrand, -12, 4, n)**3,
            simpson(root_integrand, 0, 8, n)**3)


def single(v):
    d = 1+4*v*S/(pi*B)
    transmission = exp(-2*S*v/(1+sqrt(d)))
    return sqrt(3)*v*abs(v-U)*S*S*transmission/(2*B*d**1.5)


def main():
    print(f"S={S:g}, B={B:g}, fit={U:g}, evaluation amounts={AMOUNTS}")
    for v in AMOUNTS + (U,):
        a, b = constants((v,), 16384)
        expected = single(v)
        assert all(isclose(x, expected, rel_tol=1e-11) for x in (a, b))
        print(f"single amount {v:g}, analytic constant {expected:.12g}")
    separate = fsum(single(v) for v in AMOUNTS)
    print(f"sum for separate grids {separate:.12g}")
    for n in (1024, 4096, 16384, 32768):
        a, b = constants(AMOUNTS, n)
        print(f"quadrature panels={n:5d}, joint log={a:.14g}, root={b:.14g}")
    assert isclose(a, b, rel_tol=1e-11)
    assert isclose(a, constants(AMOUNTS + (U,), 1024)[0], rel_tol=1e-11)
    assert separate < a < fsum(single(v)**(1/3) for v in AMOUNTS)**3
    print(f"common-grid constant divided by separate sum {a/separate:.10g}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    main()
