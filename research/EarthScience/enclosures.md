# Continuous example and rational enclosures

The [calculation](certificate.py) specializes to $S=1$, $B=1/100$ and
$x=1/10$. This note derives the integrals for general positive $S,B,x$ and
nonnegative absorber amount $t$. It uses the published density and the
Gaussian integral. The formulas and remainder bounds here have been checked
analytically. The interval code is ordinary Python and has no kernel certificate.

## Primitives

Let

$$
a=\frac{\sqrt{\pi B S}}2,\qquad
b=\frac{\sqrt{\pi B/S}}2,\qquad c=\sqrt{b^2+t}.
$$

The transmitted density is

$$
w_t(k)=\frac{a}{\sqrt\pi\, k^{3/2}}
\exp(2ab-a^2/k-c^2k).
$$

Set $y=a/\sqrt{x}-c\sqrt{x}$, $z=a/\sqrt{x}+c\sqrt{x}$ and

$$
P=e^{2a(b-c)}\operatorname{erfc}(y),\qquad
Q=e^{2a(b+c)}\operatorname{erfc}(z).
$$

For $x>0$ direct differentiation using
$\operatorname{erfc}'(s)=-2e^{-s^2}/\sqrt\pi$ yields
$P'=(1+cx/a)w_t(x)$ and $Q'=(1-cx/a)w_t(x)$. Both terms vanish
as $x\downarrow0$ because $y,z\to+\infty$. Therefore

$$
\int_0^x w_t(k)\,dk=\frac{P+Q}2,\qquad
\int_0^x k w_t(k)\,dk=\frac{a(P-Q)}{2c}.
$$

As $x\to\infty$, $y\to-\infty$ and $z\to+\infty$.
The corresponding whole-band quantities are
$T(t)=e^{2a(b-c)}$ and $aT(t)/c$. Subtracting the lower bin accounts for
the complete unbounded tail. At $t=0$ these values reduce to 1 and $S$.
Rationalizing the exponent also gives
$T(t)=\exp[-2St/(1+\sqrt{1+4St/(\pi B)})]$ and the total first
moment $ST(t)/\sqrt{1+4St/(\pi B)}$.

For the fitted amount 10, $e^{-10c_i(10)}=h_i(10)/g_i$.
At $5/2$ take two square roots of that ratio. At 40 square it twice.
Multiply each resulting factor by its mass before summation.
At 10 exact cancellation gives zero error. Interval overlap alone would
not establish equality.

## Enclosure arithmetic

All internal interval endpoints are signed integers in units of $10^{-50}$.
A rational input uses floor and ceiling. Addition and subtraction combine
the appropriate endpoints. Multiplication and division use all four endpoint
pairs, rounded outward. Division requires a strictly positive denominator
interval. For square roots of nonnegative intervals the lower endpoint is
the integer square root of the scaled lower bound. The upper endpoint is
the integer square root of the scaled upper bound rounded up when necessary.

- **π.** Machin's identity gives
  $\pi=16\arctan(1/5)-4\arctan(1/239)$.
  The tangent double-angle formula gives $5/12$ and then $120/119$ for
  twice and four times $\arctan(1/5)$. The latter angle is in $(0,\pi/2)$.
  Subtracting $\arctan(1/239)$ gives a positive angle with tangent one.
  Consecutive alternating series sums of 40 and 41 terms enclose each arctangent.
- **Exponential.** Halve the argument until its absolute value is at most 2.
  Evaluate the Taylor polynomial of degree 80 in nested form and widen
  both endpoints by $9\cdot 2^{81}/81!$. The Lagrange remainder is bounded
  by this quantity because $e^2<9$. Reverse each halving by squaring.
- **Complementary error function.** For an integer radius $3\le R\le 8$
  with $|x|\le R$, the code uses the degree-$N$ Taylor polynomial of
  $e^{-r}$ at $r=s^2$. In order of increasing radius the choices of $N$
  are 100, 135, 180, 230, 285 and 350. Every derivative has absolute value
  at most one for nonnegative $r$. Hence

$$
\left|\int_0^x e^{-s^2}\,ds-
\sum_{j=0}^N\frac{(-1)^j x^{2j+1}}{j!(2j+1)}\right|
\le \frac{R^{2N+3}}{(N+1)!\,(2N+3)}.
$$

  Widen the integrated polynomial by this remainder before forming
  $1-(2/\sqrt\pi)\int_0^x e^{-s^2}\,ds$. The absolute bound works for
  either sign of $x$.
- **Logarithm.** The [uniform grid](grid_example.py) and
  [adaptive example](adaptive.py) start from rational boundaries $y$
  in $[0,1]$. For interior cuts they set $k=\log(1/y)/10$. Divide $1/y$
  by powers of two to reduce the argument to $1\le r\le2$. With
  $z=(r-1)/(r+1)$, we have $0\le z\le1/3$. The first 60 terms of
  $2\sum_{j\ge0}z^{2j+1}/(2j+1)$ give a lower bound for $\log r$.
  The omitted terms add at most $2z^{121}/(121(1-z^2))$ by the geometric
  series. Use the same series for $\log 2$ and restore the power of two.
  The endpoints $y=1$ and $y=0$ use zero and the exact whole-band formula,
  respectively.
- **Cube root.** For each nonnegative integer endpoint $e$ representing
  $e/10^{50}$, binary search finds the integer $t$ with
  $t^3\le e\,10^{100}<(t+1)^3$. Use $t$ as the lower endpoint. Increase
  it by one for an upper endpoint unless the cube is exact.
- **Output.** Round lower endpoints down and upper endpoints up at the
  requested display precision. Each strict comparison in the scripts
  requires disjoint internal enclosures. Overlap at the fitted amount is
  consistent with the exact identity established above.

## Quantile enclosures

In [quantile_example.py](quantile_example.py), the design distribution
in [QuantileGrid.md](QuantileGrid.md) uses
$\alpha=\pi/1200$, $\beta=\alpha+v/3$.
A binary floating-point bisection proposes an initial value. Two corrections
use the midpoints of enclosed Newton steps. These proposals need no
precision guarantee. For the final rational proposal $k$ and
$\delta=10^{-25}$, the code verifies

$$
 0<k-\delta,\qquad
 F_v(k-\delta)<i/n<F_v(k+\delta)
$$

by separate outward evaluations of the exact design CDF $F_v$. Its
positive derivative proves that this bracket contains the unique cut.
The proof does not depend on correctness of the floating-point seed.
All consecutive brackets must be disjoint, including those from different
grids when pooling candidates. Identical uniform cuts are merged first
by exact equality of the rational values of $e^{-10k}$.

The transmitted cumulative mass is increasing. Its range over a cut
bracket therefore lies between the lower endpoint from the left
evaluation and the upper endpoint from the right evaluation.
Subtract consecutive cumulative enclosures to obtain the mass $g$ and
fit contribution $h$ of each bin. Check $0<h<g$. For evaluation amounts
5, 20 and 40 the factors on $h/g$ are respectively a square root, a
square and a fourth power. The final bin subtracts the last bounded
cumulative value from the exact whole-band formula.

## Optimization

[Shared grids](shared_example.py) and the [reverse check](runner_up.py)
use the same enclosed cut locations and signed segment costs. A path
is better than all alternatives once its upper endpoint lies below every
alternative lower endpoint. The [continuous bound](ContinuousBounds.md)
uses separate centroid and endpoint distributions. Its linearly ordered
search keeps any potential exact optimizer even when cost intervals
overlap. Each optimization keeps exact integer endpoints internally.
