"""Compare the closed-form count cutoff with direct integer realizability."""
from fractions import Fraction as F
from math import comb, isqrt

if not __debug__:
    raise SystemExit("Enable assertions.")

ONE = F(1)


def root_decision(mean, variance, p):
    """Test the larger quadratic root with exact signs, before squaring."""
    mean, variance, p = map(F, (mean, variance, p))
    assert mean > 0 and 0 < p <= 1
    c = (variance-mean+mean**2)/mean**2
    if c < 0:
        return False
    if c >= 1:
        return True
    n = int(1/(1-c))
    delta = n*n - n*(n+1)*c
    assert n >= 1 and 0 <= delta <= 1
    r = n*(n+1)*p/mean - n
    return r >= 0 and r*r >= delta


def direct(mean, variance, p):
    """Check the adjacent-integer variance floor after undoing thinning."""
    mean, variance, p = map(F, (mean, variance, p))
    assert mean > 0 and 0 < p <= 1
    m, v = mean/p, (variance-(1-p)*mean)/(p*p)
    f = m - int(m)
    return v >= f*(1-f)


def inverse(p):
    p = F(p)
    assert 0 < p <= 1
    return (1 - 1/p + 1/(6*p*p), 1/p - 1/(3*p*p), 1/(6*p*p))


def thin(weights, p):
    """Sum all binomial output probabilities."""
    weights = tuple(map(F, weights))
    p = F(p)
    assert 0 < p <= 1
    return tuple(sum(w*comb(k,i)*p**i*(1-p)**(k-i)
                     for k,w in enumerate(weights) if k >= i)
                 for i in range(len(weights)))


def mixed_inputs():
    """At this boundary, dividing two Python ints must retain exactness."""
    p = F(7,10)
    for a, b in ((3,1), (3,F(1)), (F(3),1), ("3","1")):
        assert root_decision(a, b, p) and direct(a, b, p)
        assert not root_decision(a, b, p-F(1,10**16))
        assert root_decision(a, b, p+F(1,10**16))
    assert root_decision(3,1,"0.7")
    assert inverse(1) == (F(1,6), F(2,3), F(1,6))
    source = [0, 0, 0, 0, F(5,7), F(2,7)]
    out = thin(source, p)
    assert sum(out) == 1
    assert sum(k*w for k,w in enumerate(out)) == 3
    assert sum((k-3)**2*w for k,w in enumerate(out)) == 1
    print("Mixed inputs and binomial witness passed at efficiency 7/10")


def count_tests():
    total = passed = stronger = 0
    efficiencies = sorted({F(i,j) for j in range(1,13) for i in range(1,j+1)})
    for m in range(1,25):
        mean = F(m,6)
        for v in range(41):
            variance = F(v,9)
            prev = False
            for p in efficiencies:
                total += 1
                ok = root_decision(mean, variance, p)
                assert ok == direct(mean, variance, p)
                assert ok or not prev
                prev = ok
                passed += ok
                stronger += not ok and variance >= (1-p)*mean
    assert 0 < stronger < passed < total
    print(total, "comparisons,", passed, "feasible,", stronger,
          "rejected only after imposing the integer constraint")
    # At a constant integer source, the elementary variance bound is sharp.
    for k in range(1,11):
        for p in efficiencies:
            mean, variance = k*p, k*p*(1-p)
            assert root_decision(mean, variance, p)
            assert not root_decision(mean, variance, p*F(999,1000))
    print(len(efficiencies)*10, "integer boundary pairs checked")


def histogram_tests():
    # A strict decimal enclosure for (1+sqrt(1/3))/2.
    scale = 10**18
    n = (scale+isqrt(scale**2//3))//2
    assert 3*(2*n-scale)**2 < scale**2 < 3*(2*(n+1)-scale)**2
    assert not root_decision(ONE, F(1,3), F(n,scale))
    assert root_decision(ONE, F(1,3), F(n+1,scale))
    print(f"0.{n} < exact edge < 0.{n+1}")
    target = (F(1,6), F(2,3), F(1,6))
    hits = 0
    for i in range(1,1001):
        p = F(i,1000)
        w = inverse(p)
        assert sum(w) == 1
        assert min(w) >= 0 if root_decision(ONE, F(1,3), p) else min(w) < 0
        # Equality of the output coefficients even for signed inverses.
        assert thin(w, p) == target
        if min(w) >= 0:
            hits += 1
            assert w[1]+2*w[2] == 1/p
            assert w[1]+4*w[2]-(1/p)**2 == (p-F(2,3))/p**2
    assert inverse(F(3,4))[0] == -F(1,27)
    assert inverse(F(4,5)) == (F(1,96), F(35,48), F(25,96))
    assert inverse(ONE) == target
    print(hits, "nonnegative inverse laws among 1000 candidate efficiencies")


if __name__ == "__main__":
    mixed_inputs()
    count_tests()
    histogram_tests()
