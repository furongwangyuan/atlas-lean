"""Compare two heights in Equation (1) of Yu and Carlsson (2023).

Use Python 3.8 or later. All bounds use exact integers and fractions.
The adjacent README derives the error estimates.
"""

from fractions import Fraction as Q
from math import factorial, isqrt


S = 225 * 2**120     # One unit of fixed-point arithmetic represents 1/S.
M = 48               # Terms in the logarithm sum.
N = 4096             # Even number of subintervals per dyadic panel.


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def ceil_div(p, q):
    return -((-p) // q)


def log_lower(p, q):
    """Lower bound for S log(p/q), with an error below 5M + 1."""
    check(0 < q <= p <= 2*q, "Logarithm outside the series range")
    power = (p-q)*S // (p+q)
    square = power*power // S
    total = 0
    for j in range(M):
        total += (2*power) // (2*j+1)
        power = power*square // S
    return total


check(18*S < 8*(2*M+1)*3**(2*M+1), "Logarithm tail exceeds one unit")
LOG2 = log_lower(2, 1)


def conditional(a, z):
    """For scaled inputs a = S h^2, z = S Z, enclose S F(Z)."""
    root = isqrt(a*a + z*z)
    p = a + root
    check(p > S and p >= z > 0, "Unexpected logarithm argument")
    k = p.bit_length() - z.bit_length()
    if p < (z << k):
        k -= 1
    log_lo = k*LOG2 + log_lower(p, z << k)
    log_hi = log_lo + (k+1)*(5*M+1) + 1

    # The square root can have a negative coefficient.
    w = a*a - 2*z*z
    base = w*root + 2*z**3
    divisor = 3*a*a*S
    lo = ((base + min(0, w))*S + 3*a*z*z*log_lo) // divisor
    hi = ceil_div((base + max(0, w))*S + 3*a*z*z*log_hi, divisor)
    check(0 < lo <= hi, "Invalid conditional expectation interval")
    return lo, hi


def exp_step(dx):
    """Enclose S exp(-dx) by alternating polynomials of degrees 27 and 28."""
    check(0 < dx <= Q(1, 8), "Exponential step outside the chosen range")
    odd = sum((-dx)**j / factorial(j) for j in range(28))
    even = odd + dx**28 / factorial(28)
    return (S*odd) // 1, -((-S*even) // 1)


def enclose(h2, n=N):
    """Compute strict bounds and an error budget for h^2 = 3 or (26/15)^2."""
    check(type(h2) in (int, Q), "Use an integer or Fraction for the squared height")
    h2 = Q(h2)
    check(h2 in (Q(3), Q(26, 15)**2), "Choose one of the two reviewed heights")
    check(type(n) is int and n >= 256 and (n & (n-1)) == 0, "Use a power of two of at least 256")
    check(S % h2.denominator == 0, "Input is off the fixed-point grid")
    a = int(S*h2)
    h_lo = isqrt(a*S)
    h_hi = h_lo + int(h_lo*h_lo < a*S)
    delta = Q(1, 2**64)
    origin = delta*(delta + h2/3)
    lower = upper = error = Q(0)

    for j in range(-64, 6):
        left = Q(2)**j
        step = left/n
        check(S % step.denominator == 0, "Grid step is inexact")
        dz = int(S*step)
        q, r = exp_step(step)
        el, eh = q, r
        for _ in range(n.bit_length()-1):
            el, eh = el*el // S, ceil_div(eh*eh, S)
        fourth = (2*left + h2/3 + 4 + 6/left + 12/left**2 + 12/left**3)*Q(eh, S)
        error += left*step**4*fourth/180

        low = high = 0
        for i in range(n+1):
            fl, fh = conditional(a, dz*(n+i))
            weight = 1 if i in (0, n) else 4 if i % 2 else 2
            low += weight*el*fl
            high += weight*eh*fh
            if i < n:
                el, eh = el*q // S, ceil_div(eh*r, S)
        lower += step*low / (3*S*S)
        upper += step*high / (3*S*S)

    check(2*left == 64 and 0 < el <= eh, "Tail endpoint changed")
    tail = (65 + h2/3)*Q(eh, S)
    check(0 < lower-error <= upper+error, "Invalid integral bounds")
    lo = (lower-error)*S/h_hi
    hi = (upper+error+origin+tail)*S/h_lo
    rounding = (upper-lower)*S/h_lo + (lower-error)*(Q(S, h_lo)-Q(S, h_hi))
    budget = (error*S/h_lo, rounding, origin*S/h_lo, tail*S/h_lo)
    check(hi-lo == budget[0] + sum(budget), "Interval width disagrees with budget")
    return lo, hi, budget


def report(label, lo, hi):
    """Check the strict outward bounds before printing 15 decimal places."""
    scale = 10**15
    left, right = (lo*scale) // 1, -((-hi*scale) // 1)
    check(0 < Q(left, scale) < lo < hi < Q(right, scale) < 1, "Check output precision")
    print(f"0.{left:015d} < {label} < 0.{right:015d}")


def main():
    x, y, e = enclose(Q(3))
    a, b, f = enclose(Q(26, 15)**2)
    check(Q(921155, 10**6) < a < b < x < y < Q(921165, 10**6),
          "Ordering or rounding to five places changed")
    report("C(sqrt(3))", x, y)
    report("C(26/15)", a, b)
    report("C(sqrt(3)) - C(26/15)", x-b, y-a)
    labels = ("Simpson radius", "Rounding width", "Origin", "Tail")
    for label, v, w in zip(labels, e, f):
        ceiling = -((-max(v, w)*10**27) // 1)
        print(f"{label} <= {ceiling} * 10^-27 for either height")


if __name__ == "__main__":
    main()
