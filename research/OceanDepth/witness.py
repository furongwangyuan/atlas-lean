"""Independent exact arithmetic for the ocean-design note. No numerical root finder."""
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def poly_product(*factors):
    """Polynomials are in increasing powers of d."""
    out = [1]
    for p in factors:
        w = [0] * (len(out)+len(p)-1)
        for j, a in enumerate(out):
            for k, b in enumerate(p):
                w[j+k] += a*b
        out = w
    return tuple(out)


def wind(params, d):
    a, b, u = params
    return a*d*d+b*d-u/d


# Whole-interval witness. The positive endpoints are defined by W_delta(d)=1.
plus, minus = (103, 1, 1), (97, 11, 3)
center = tuple(Q(h+l, 2) for h, l in zip(plus, minus))
delta = tuple(Q(h-l, 2) for h, l in zip(plus, minus))
assert center == (100, 6, 2) and delta == (3, -5, -1)
A, B, U = delta
assert (-U, 1, B, A) == poly_product((-1, 1), (-1, 1), (1, 3))  # d(p+1)
assert (U, 0, B, 2*A) == poly_product((-1, 1), (1, 1, 6))       # d² p'
test = (Q(1, 3), Q(1, 2), Q(5, 3), Q(2))
signs = [d*(wind(delta, d)-1) for d in test]
assert signs == [Q(2, 9), Q(-3, 8), Q(-2, 3), Q(3)]
assert wind(delta, Q(1)) == -1
assert test[1]*test[-1] == 1 and test[0]+test[2] == 2
for a, b, u in (plus, center, minus):
    assert a*test[0]**3 > u > 0 and b > 0
print("Interior pair", plus, minus, "with unit error and gains", (3, 5, 1))
print("Signs of d(p-1) at 1/3, 1/2, 5/3, 2:", *signs)
print("Minimum strict residual numerator margin at d=1/3:", 97*test[0]**3-3)


# Check independent cardinal polynomials and the gain derivative on rational triples.
def cardinal(x, y, z):
    r = y*z/(y+z)
    t = x/((x-y)*(x-z)*(x+r))
    return t, t*(r-y-z), -t*y*z*r


tested = 0
for a, c in ((Q(1,8), Q(7)), (Q(1), Q(2)), (Q(2), Q(201,100)), (Q(200), Q(400))):
    s, p = a+c, a*c
    for j in range(1, 16):
        x = a+(c-a)*Q(j,16)
        ds = a, x, c
        q = (x-a)*(c-x)
        n, d = (a+x)*(x+c), q*(s*x+p)
        dn, dd = 2*x+s, (s-2*x)*(s*x+p)+q*s
        assert dn*d-n*dd == s*(2*(x*x-p)*(s*x+p)-n*q)
        cols = [cardinal(ds[i], ds[(i+1)%3], ds[(i+2)%3]) for i in range(3)]
        for i, col in enumerate(cols):
            assert all(wind(col, t) == int(i == k) for k, t in enumerate(ds))
            assert min(col[0]*(-1)**i, -col[1]*(-1)**i, -col[2]*(-1)**i) > 0
        g = n/d
        norm = tuple(sum(map(abs, row)) for row in zip(*cols))
        assert norm == (g, ((s*s-p)*g-1)/s, (p+p*p*g)/s)
        tested += 1
print("Exact cardinal, row norm and derivative checks:", tested)

# Independent integer-grid certificate. K(d)/(d-294) has exactly one positive root.
a, b, c = 200, 294, 400
s, p = a+c, a*c
n, d = (a+b)*(b+c), (b-a)*(c-b)*(s*b+p)
K = (p*d+n*p*p, s*d, d-n*(s*s-p), s*n)
assert K[0] % b == 0
q = (-K[0]//b, K[2]+b*K[3], K[3])
assert K == poly_product((-b, 1), q) and q[0] < 0 < q[2]
at = tuple(sum(coef*x**i for i, coef in enumerate(q)) for x in (b, b+1))
assert at[0] < 0 < at[1]
print("Integer-grid quadratic (ascending powers):", *q)
print("Quadratic at 294 and 295:", *at)

# Check both nonnegative forms used in Grid.lean, coefficient by coefficient.
assert Q(n, d) == Q(85709, 638692400)
normalized = tuple(Q(k, 4) for k in K)
assert normalized == poly_product((294, -1), (294*6878307600 + 17345565600,
                                              294*51425400 - 6878307600, -51425400))
assert normalized == poly_product((-294, 1), (-295*6929733000 + 4703235000,
                                              6929733000 - 295*51425400, 51425400))
print("Both grid slack identities agree as exact cubic polynomials.")
