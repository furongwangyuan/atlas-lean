# Why an extra odd degree can cost nothing

Consider a finite set of integer offsets symmetric about $1/2$.
For each $r$ in a set of distinct nonnegative radii we have both
$-r$ and $1+r$. We want to evaluate a polynomial at $t\in[0,1]$ by
a weighted sum of its values on these nodes. A shifted version covers
symmetry about $k+1/2$. Use the cost $\sum_i|c_i|$. For a rule exact
on constants this equals $1+2\eta$, where $\eta$ is the
[maximum one-step undershoot](Signed.md) on data in $[0,1]$.

**For every $m\ge0$, the set of feasible cost budgets is the same for
exactness through degree $2m$ as for degree $2m+1$.** The result includes
irregularly spaced pairs and nonnegative real radii. It applies to an
upper bound on cost and requires the target to lie between the members
of every pair. One can keep the same available nodes. Redistributing
the weights may activate a previously unused node. For instance, at
$t=1/2$ on $(-1,0,1,2)$ the quadratic rule $(-1/8,3/4,3/8,0)$ and the
cubic rule $(-1,9,9,-1)/16$ both cost $5/4$.

## Collapsing the pairs

Put $q(x)=x(x-1)$. Both members of the pair have $q$ value
$z_r=r(r+1)$, while the target has $z_*=-t(1-t)$. Given an exact
degree $2m$ rule, add its two coefficients in each pair to get $w_r$.
The test functions $q(x)^j$, $0\le j\le m$, give

$$
 \sum_r w_r z_r^j=z_*^j,\qquad
 \sum_r |w_r|\le\sum_i |c_i|.
$$

Conversely, given any such degree $m$ rule on the collapsed nodes, set

$$
 c_{-r}=w_r\frac{1+r-t}{1+2r},\qquad
 c_{1+r}=w_r\frac{t+r}{1+2r}.
$$

The two fractions are nonnegative, sum to one and have weighted node
mean $t$. Consequently the sum of the absolute coefficients is unchanged.
The lifted rule integrates both $q(x)^j$ and $x q(x)^j$ exactly at the
target for all $j\le m$. These functions span the polynomials of degree
at most $2m+1$ because $x^2=x+q(x)$. Equivalently, apply the recurrence

$$
 x^{n+2}q^j=x^{n+1}q^j+x^n q^{j+1}.
$$

[Pairing.lean](Pairing.lean) proves both directions by induction on the
monomial powers. The statement `paired_iff` compares feasible rules at
a fixed cost cap. It holds even when no rule of that degree exists.

## How to certify a minimizing rule

For context, Len Bos connects the finite polynomial moment equations
and minimum absolute coefficient sum to optimal prediction measures in
[Theorem 3.2](https://arxiv.org/pdf/2312.03091#page=7).
Here we use direct polynomial inequalities. No distribution for the
input data is needed.

Suppose there are at least $m+1$ distinct collapsed nodes. Take an
ordered subset $z_0<\cdots<z_m$ with Lagrange basis $L_i$. Write
$H(z)=\sum_{i=0}^m(-1)^iL_i(z)$. If $|H|\le1$ at every available
collapsed node, the absolute weight sum $H(z_*)$ is optimal for every
target strictly to the left of the nodes. Indeed $L_i(z_*)$ has sign
$(-1)^i$, and any exact rule satisfies

$$
 H(z_*)=\sum_r w_r H(z_r)\le\sum_r|w_r|.
$$

When the target itself is a node, evaluation there costs one and is
optimal. If there are fewer than $m+1$ nodes and the target is off the
grid, the product of the linear factors vanishing on the grid rules
out exactness.

To see why a suitable subset exists, choose one minimizing the absolute
sum at any fixed exterior target $z_*<\min_r z_r$. If an unused node $y$
has $|H(y)|>1$, assign it weight $\tau$ with the sign of $H(y)$ and
replace each old weight by $L_i(z_*)-\tau L_i(y)$. This preserves all
moments. Before any sign changes, the cost drops by
$|\tau|(|H(y)|-1)$. At least one original magnitude decreases. Continue
to the first zero. At most $m+1$ weights remain, and no smaller support
can evaluate every degree $m$ polynomial at this exterior target. This
gives a better subset, a contradiction. The chosen subset therefore
works for all exterior targets on the left.

For a given $m$, this selects the same $m+1$ available pairs across
the entire open cell. Every one of their lifted weights is nonzero
there. If the central pair is absent, the same holds at the endpoints.
When the central pair is present and $m\ge1$, every certifying subset
must include the smallest and largest collapsed nodes. At an omitted
extreme, the alternating interpolant would have magnitude
$\sum_i |L_i|>1$ since the nonzero weights alternate and sum to one.
For $t=0,1$ the optimum then reduces to unit mass at $t$. Indeed, cost
one forces nonnegative weights, and exactness on $(x-t)^2$ forces every
other weight to vanish. When $m=0$, any single pair suffices.

## Closed forms for two pairs of degrees

Assume the central pair is available. Set $D=t(1-t)$ and
$Q=\max_r z_r$.

* For degrees 2 and 3 with at least two pairs, the least negative mass
  is $D/Q$. The rule on $0,Q$ has negative weight $-D/Q$ at $Q$.
* For degrees 4 and 5 with at least three pairs, put
  $M=\max_r z_r(Q-z_r)>0$. The least negative mass is $D(Q+D)/M$.
  Indeed $z(Q-z)/M$ lies in $[0,1]$ at every node but equals
  $-D(Q+D)/M$ at the target. Interpolation at $0$, a maximizer of
  $z(Q-z)$ and $Q$ attains the bound, since only the middle coefficient
  is negative when $D>0$.

For the ten nodes $-4,-3,\ldots,5$ and $t=1/2$, the exact results are

| Degree | Selected collapsed nodes | Minimum negative mass |
| --- | --- | ---: |
| 0 or 1 | 0 | 0 |
| 2 or 3 | 0, 20 | 1/80 |
| 4 or 5 | 0, 12, 20 | 27/512 |
| 6 or 7 | 0, 6, 12, 20 | 539/4096 |
| 8 or 9 | 0, 2, 6, 12, 20 | 9225/32768 |

Run `python3 -IB pairing.py`. The [exact script](pairing.py) checks
540 grid, degree and target combinations, including fractional radii,
absent central pairs and endpoints. It verifies the polynomial bound
at every compressed node and tests each lifted moment through the odd
degree. On grids with up to four pairs it also compares all basic
interpolation formulas before compression. The alternation argument
and closed forms above are analytical consequences outside the Lean file.
