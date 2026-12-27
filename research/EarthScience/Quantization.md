# Transmission grids at twice the fitted absorber amount

Take a positive strength $S$, a positive overlap parameter $B$ and a fixed
absorber amount $u>0$. We fit one coefficient per absorption bin at $u$,
then hold the coefficients fixed and evaluate the model at $2u$. The goal
is to quantify the effect of moving the bin boundaries.

The high-resolution rule below is classical. See Yury Polyanskiy and
Yihong Wu, [*Information Theory: From Coding to Learning*, p. 482](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=507).
We give the argument for this density, including its endpoints, and evaluate
the coefficient in terms of the band parameters. This is an analytic derivation.
The finite checks in [adaptive.py](adaptive.py) use the enclosures derived
[separately](enclosures.md).

## A change of variable

Let $K$ have density

$$
f(k)=\frac{\sqrt{BS}}{2k^{3/2}}\exp\left[
 \frac{\pi B}{4}\left(2-\frac{S}{k}-\frac{k}{S}\right)\right],
 \qquad k>0.
$$

For $Y=\exp(-uK)$, the density on $0<y<1$ is
$p(y)=f(-\log y/u)/(uy)$. The mapping reverses the order of the bins.
Write $T(t)=\int_0^\infty f(k)\exp(-tk)\,dk$. On each interval $I_i$ in
the new coordinate let $g_i=\int_{I_i}p$ and $h_i=\int_{I_i}y p(y)\,dy$.
The fit gives $\exp(-u c_i)=m_i=h_i/g_i$. All intervals of positive
length have positive mass.

At $2u$ the true transmission minus the frozen prediction is exactly

$$
E(\mathcal P)=T(2u)-\sum_i h_i^2/g_i
=\sum_i\int_{I_i}(y-m_i)^2p(y)\,dy.
$$

Expansion proves the equality. Replacing $m_i$ by any real $z$ adds
$g_i(z-m_i)^2$ to that cell's error. This gives the centroid and explains
why splitting a cell cannot increase the error. Comparison to the midpoint
bounds the cell error by $g_i |I_i|^2/4$. In particular the uniform
transmission grid with $n$ bins has $E\le1/(4n^2)$. The first cell in
$y$ accounts for the full unbounded tail in $k$.

## Two limits

Denote the uniform-grid error by $U_n$ and the infimum over partitions
into $n$ intervals by $D_n$. We have

$$
\lim_{n\to\infty}n^2U_n=\frac1{12},\qquad
\lim_{n\to\infty}n^2D_n=\frac1{12}
 \left(\int_0^1p(y)^{1/3}\,dy\right)^3 .
$$

Here is a direct proof that allows $p$ to be unbounded near zero.
On an interior cell of length $d$ the least integral of $(y-z)^2$ for
Lebesgue measure is $d^3/12$. Bounding the density below by its infimum,
and testing the midpoint with the density bounded above by its supremum,
sandwich the weighted error between these same factors times $d^3/12$.

First apply this comparison to a uniform mesh on a fixed interval of
length $L$ and mass $M$. On a compact interior subinterval the two sums
converge, after multiplication by $n^2$, to $L^2/12$ times its mass.
The cells outside that subinterval, including at most two crossing cells,
contribute at most $L^2/4$ times their total mass after rescaling.
Let the compact subinterval exhaust the interval. Absolute continuity of
the integral gives the limit $ML^2/12$, proving the first assertion.

For the lower bound on $D_n$, split any partition at the boundaries of
$J$ fixed coarse intervals of lengths $L_j$. Let $r_j$ count the resulting
fragments in coarse interval $j$ and let $a_j$ be its density infimum.
There are at most $n+J-1$ fragments. Optimizing the centroids of the
fragments can only decrease the error. Convexity of the cube applied to
their lengths, followed by Hölder's inequality, gives

$$
12E(\mathcal P)\ge\sum_j\frac{a_j L_j^3}{r_j^2}
\ge\frac{(\sum_j L_j a_j^{1/3})^3}{(n+J-1)^2}.
$$

Take $n$ to infinity for each fixed mesh. Refine the mesh on a compact
interior interval first and then exhaust $(0,1)$. The endpoint terms
are nonnegative and $\int p^{1/3}\le1$ by Hölder's inequality.

For the upper bound, give block $j$ of mass $M_j$ a fraction of the cells
proportional to $w_j=(M_j L_j^2)^{1/3}$. For fixed $J$, round the counts
to sum to $n$ with individual errors at most one. Each count is positive
for large $n$. Subdivide each block uniformly. The local uniform-grid
limit gives the coefficient $(\sum_j w_j)^3/12$. The sum of the weights
is the integral of the cube root of the block-average density. As the mesh
shrinks the averages converge in $L^1$ to $p$. This follows by approximating
$p$ by continuous functions in $L^1$ and using contraction of averaging.
The inequality $|s^{1/3}-t^{1/3}|^3\le|s-t|$ for $s,t\ge0$ yields the
claimed limit. The order of the two limits matters in this construction.

## A closed coefficient for the Malkmus density

Set $A=\pi BS/12$, $D=\pi B/(12S)+2u/3$ and
$r=\sqrt{1+8uS/(\pi B)}$. Changing back to $k$ gives

$$
\int_0^1 p^{1/3} =
u^{2/3}\left(\frac{\sqrt{BS}}2\right)^{1/3}e^{\pi B/6}
\int_0^\infty k^{-1/2}\exp(-A/k-Dk)\,dk .
$$

The last integral is $\sqrt{\pi/D}\exp(-2\sqrt{AD})$.
Indeed $x=\sqrt{Dk}$ leaves the factor $2/\sqrt D$ and the integrand
$\exp(-x^2-AD/x^2)$. Put $b=\sqrt{AD}$. The inversion $x\mapsto b/x$
shows that multiplying this integrand by $b/x^2$ leaves its integral
unchanged. Average the two versions and substitute $z=x-b/x$ to obtain
the Gaussian integral over the real line. Cubing and simplifying gives

$$
\boxed{\displaystyle
 \lim_{n\to\infty} n^2D_n =
 \frac{\sqrt3\,(uS)^2}{B r^3}\,T(2u)},\qquad
 T(2u)=\exp\left[\frac{\pi B}{2}(1-r)\right].
$$

The coefficient is strictly smaller than $1/12$ because this positive
density is nonconstant and the cube root is strictly concave. Neither
coefficient is a finite-$n$ lower bound.

## Example with a fixed bin count

Use $S=1$, $B=1/100$ and $u=10$. The optimal asymptotic coefficient is
in $[0.0619296671057,0.0619296671058]$. We also compare actual partitions.
The two-stage examples split $[0,1]$ into $J$ equal blocks, estimate the
weights above using enclosed masses, and allocate $n$ cells by largest
remainders. The script uses the midpoints of the weight enclosures for
this design choice. It evaluates the resulting rational cuts with
outward rounding. The table reports absolute error rounded to 11 decimal
places and relative reduction against the uniform grid at the same $n$.

| $n$ | $J$ | Uniform error | Two-stage error | Reduction |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 4 | 0.00028840717 | 0.00027077028 | 6.12% |
| 64 | 16 | 0.00001894703 | 0.00001651475 | 12.84% |
| 100 | 16 | 0.00000777259 | 0.00000669791 | 13.83% |
| 100 | 32 | 0.00000777259 | 0.00000681604 | 12.31% |

For 100 cells the allocation to 32 blocks gives a larger error than the
allocation to 16. The finer coarse mesh changes the rounding and the
cuts. These two partitions have the same size and neither refines the
other. The comparisons establish finite examples of improvement. They
leave the exact optimum over continuous boundaries open.
