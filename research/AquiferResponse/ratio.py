"""Synthetic verification of the well-function ratio. Python standard library only."""

from decimal import Decimal as D, localcontext
from functools import lru_cache
from itertools import combinations
from math import exp, expm1, fsum, log1p


if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def correction(x, tolerance):
    """Sum (-x)^n / (n n!) using a recurrence with decreasing tails."""
    term = total = -x
    n = 1
    while n < x or abs(term) > tolerance:
        term = -term*x*n/((n+1)**2)
        total += term
        n += 1
    return total


def gamma_estimate():
    """Use the convergent expansion at 400, where 0 < W(400) < exp(-400)/400."""
    with localcontext() as ctx:
        ctx.prec = 390
        x = D(400)
        assert (-x).exp()/x < D('1e-176')
        return -x.ln()-correction(x, D('1e-200'))


GAMMA = gamma_estimate()


@lru_cache(maxsize=256)
def well(x):
    assert 0 < x <= 70
    result = -GAMMA-x.ln()-correction(x, D('1e-108'))
    assert result > 0
    return result


def scaled_integral(x):
    """Independent quadrature of exp(x) W(x) after the change y=x exp(s)."""
    end = log1p(70/x)

    def simpson(count):
        step = end/count
        weighted = fsum((2 if i % 2 == 0 else 4)*exp(-x*expm1(i*step))
                        for i in range(1, count))
        return step/3*(1+weighted+exp(-70))

    # Beyond this endpoint the exact integral is bounded by exp(-70)/(x+70).
    return (16*simpson(8192)-simpson(4096))/15


def ratio(k, u):
    return well(k*u)/well(u)


def bracket(k, q):
    left = max((-GAMMA-k.ln()/(1-q)).exp(), -(k*q).ln()/(k-1))
    right = -q.ln()/(k-1)
    return left, right


def recover(k, q):
    """Geometric bisection on a strictly positive bracket."""
    left, right = bracket(k, q)
    assert ratio(k, left) > q > ratio(k, right)
    for _ in range(112):
        mid = (left*right).sqrt()
        if ratio(k, mid) > q:
            left = mid
        else:
            right = mid
    return left, right


def point(u):
    w = well(u)
    b = ((1+4/u).sqrt()-1)/2
    assert 1/(u+1) < u.exp()*w < b < 1/u
    assert u*w*((-u).exp()+w) < (-2*u).exp()
    integral = scaled_integral(float(u))
    expected = float(u.exp()*w)
    assert abs(integral/expected-1) < 1e-11


def solve(k, u):
    q = ratio(k, u)
    upper = (-(k-1)*u).exp()
    assert 0 < upper/k < q < upper < 1
    assert 0 < well(u)-well(k*u) < k.ln()
    left, right = bracket(k, q)
    assert 0 < left < u < right
    low, high = recover(k, q)
    assert low <= u <= high
    assert (high-low)/u < D('1e-30')
    return q


def secant(k, u, v):
    delta = ratio(k, u).ln()-ratio(k, v).ln()
    assert (k-1)*(v-u) < delta < (k-1)*(v-u)+k.ln()


def sharpness():
    k, u = D(2), D('0.5')
    for c in [D('0.5'), D('0.8'), D('0.95'), D('0.975')]:
        v = u+k.ln()/(1/c-(k-1))
        secant(k, u, v)
        assert c*(ratio(k, u).ln()-ratio(k, v).ln()) < v-u


def main():
    with localcontext() as ctx:
        ctx.prec = 145
        factors = list(map(D, ['1.01', '1.25', '2', '3', '5']))
        inputs = list(map(D, ['1e-30', '1e-5', '0.01', '0.5', '1', '4', '10']))
        samples = set(inputs) | {k*u for k in factors for u in inputs}
        for x in sorted(samples):
            point(x)
        pairs = 0
        for k in factors:
            readings = [solve(k, u) for u in inputs]
            assert all(a > b for a, b in zip(readings, readings[1:]))
            for u, v in combinations(inputs, 2):
                secant(k, u, v)
                pairs += 1
        sharpness()
        print(f"Series and independent scaled quadrature agree at {len(samples)} arguments.")
        print(f"{len(factors)*len(inputs)} inverse brackets closed to relative width below 1e-30.")
        print(f"Verified {pairs} strict logarithmic secants and four sharpness examples.")
        for u in map(D, ['0.01', '0.5', '4']):
            k = D(2)
            q = ratio(k, u)
            left, right = bracket(k, q)
            print(f"k=2, u={u}: q={q:.12f}, bracket ({left:.12f}, {right:.12f})")


if __name__ == "__main__":
    main()
