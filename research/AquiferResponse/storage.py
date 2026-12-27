"""Exact rational enclosures for the median and 90% Theis storage quantiles."""

from fractions import Fraction as Q
from math import factorial, isqrt, lcm

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

CUTOFF = Q(64)
N = 255
LOG_TERMS = 42
assert N % 2 == 1 and CUTOFF < N + 1

# Integer coefficients in increasing powers with a common denominator.
D = factorial(N) * lcm(*range(1, N+1))
EXP = tuple((-1)**j * (D // factorial(j)) for j in range(N+1))
INT = (0,) + tuple(EXP[j] // j for j in range(1, N+1))
assert all(EXP[j] * factorial(j) == (-1)**j * D for j in range(N+1))
assert all(INT[j] * j == EXP[j] for j in range(1, N+1))
LD = lcm(*range(1, 2*LOG_TERMS, 2))
LOG = tuple(LD // j for j in range(1, 2*LOG_TERMS, 2))


def polynomial(x, coeff, denominator):
    """Exact Horner evaluation, keeping a common integer denominator."""
    x = Q(x)
    a,b = x.numerator,x.denominator
    value,power = coeff[-1],1
    for c in reversed(coeff[:-1]):
        power *= b
        value = a*value + c*power
    return Q(value, denominator*power)


def log_small(x):
    """Positive series for log(x) on [1,2], with a geometric upper tail."""
    x = Q(x)
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    lo = 2*z*polynomial(z*z, LOG, LD)
    j = 2*LOG_TERMS + 1
    return lo, lo + 2*z**j/(j*(1-z*z))


LOG_TWO = log_small(2)


def log_large(x):
    """Reduce log(x) to a rational argument in [1,2] and log(2)."""
    x = Q(x)
    assert x >= 1
    k = 0
    while x > 2:
        x /= 2
        k += 1
    lo,hi = log_small(x)
    return lo + k*LOG_TWO[0], hi + k*LOG_TWO[1]


def taylor(x):
    """Return P_N, P_(N+1) and the corresponding integrated nonconstant parts."""
    x = Q(x)
    e = polynomial(x, EXP, D)
    j = polynomial(x, INT, D)
    delta = x**(N+1)/factorial(N+1)
    return e,e+delta,j,j+delta/(N+1)


EXP_LO,EXP_HI,J_LO,J_HI = taylor(CUTOFF)
assert 0 < EXP_LO < EXP_HI < Q(1,10**27)


def fraction_bounds(u):
    """Enclose 1-exp(-u)+u*E1(u) using a finite integral and a tail bound."""
    u = Q(u)
    if not 0 < u <= CUTOFF:
        raise ValueError("Use 0 < u <= 64.")
    el,eh,jl,jh = taylor(u)
    ll,lh = log_large(CUTOFF/u)
    # Integrate the same Taylor polynomial at both endpoints: J_N(M)-J_N(u).
    lower_w = ll + J_LO - jl
    upper_w = lh + J_HI - jh + EXP_HI/CUTOFF
    return 1-eh+u*lower_w, 1-el+u*upper_w


def bisect(p, steps=78):
    """Find a strict bracket. Ambiguous comparisons never choose a side."""
    p = Q(p)
    a,b = Q(1,8),Q(2)
    assert fraction_bounds(a)[1] < p < fraction_bounds(b)[0]
    for _ in range(steps):
        m = (a+b)/2
        lower,upper = fraction_bounds(m)
        assert 0 < upper-lower < Q(1,10**28)
        if upper < p:
            a = m
        elif p < lower:
            b = m
        else:
            raise ArithmeticError("Bounds overlap the target. Increase the enclosure precision.")
    return a,b


def fixed(n, digits):
    a,b = divmod(n,10**digits)
    return f"{a}.{b:0{digits}d}"


def certify(p, digits=18):
    """Print decimal rational brackets for u_p and R_p/sqrt(T*t/S)."""
    p = Q(p)
    lo,hi = bisect(p)
    scale = 10**digits
    a,b = lo*scale//1, -(-hi*scale//1)
    assert b == a+1
    al,ah = fraction_bounds(Q(a,scale))
    bl,bh = fraction_bounds(Q(b,scale))
    assert al < ah < p < bl < bh
    assert ah-al < Q(1,10**28) and bh-bl < Q(1,10**28)
    assert min(p-ah,bl-p) > Q(5,10**20)
    c = isqrt(4*lo.numerator*scale**2 // lo.denominator)
    d = isqrt(4*hi.numerator*scale**2 // hi.denominator)+1
    assert d == c+1
    assert Q(c,scale)**2 < 4*lo < 4*hi < Q(d,scale)**2
    # Verify the displayed radius endpoints again, directly in the similarity coordinate.
    xl,xh = Q(c,scale)**2/4,Q(d,scale)**2/4
    assert fraction_bounds(xl)[1] < p < fraction_bounds(xh)[0]
    print("Storage fraction",p)
    print(f"{fixed(a,digits)} < u_p < {fixed(b,digits)}")
    print(f"{fixed(c,digits)} < R_p / sqrt(T*t/S) < {fixed(d,digits)}")


if __name__ == "__main__":
    certify(Q(1,2))
    certify(Q(9,10))
