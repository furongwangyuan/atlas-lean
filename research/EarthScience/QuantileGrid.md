# An asymptotically optimal quantile grid for a fitted Malkmus band

For a fixed evaluation amount $v$, distribute the cuts in absorption coefficient
$k$ according to the cube root of the transmitted density. The resulting grid
attains the least possible leading error among partitions into intervals. Its
cuts depend on $v$ and the band parameters alone. The fitting amount $u$ affects
the size and sign of the error.

This note gives a direct construction for the comparison in
[MultiAmount.md](MultiAmount.md). The [published bin definitions](../../library/PhyslibExt/EarthScience/MalkmusBins.lean#L56-L90)
and [band density](../../library/PhyslibExt/EarthScience/MalkmusDensity.lean#L49-L58)
follow Lacis and Oinas (1991), pp. 9033, 9036–9038, equations (7), (9), (17)
and (23)–(27). The asymptotic result below is an independent mathematical
deduction. It concerns a homogeneous path with pure absorption.

## Theorem

Fix $S,B,u,v>0$. Let $K$ have the Malkmus density

$$
f_K(k)=\frac{\sqrt{BS}}{2k^{3/2}}
\exp\!\left[\frac{\pi B}{4}\left(2-\frac{S}{k}-\frac{k}{S}\right)\right],
\qquad k>0.
$$

Write $D_t=1+4tS/(\pi B)$ and let

$$
T(t)=\int_0^\infty e^{-tk}f_K(k)\,dk
=\exp\!\left[\frac{\pi B}{2}(1-\sqrt{D_t})\right],\qquad t\ge0.
$$

For an interval $I$ of positive mass put
$G_I=\int_I f_K(k)\,dk$ and $H_I(t)=\int_I e^{-tk}f_K(k)\,dk$.
Fitting the coefficient $\log(G_I/H_I(u))/u$ gives the prediction
$G_I(H_I(u)/G_I)^{v/u}$ at $v$. For a partition $\mathcal P$ into
$n$ intervals, including the unbounded tail, define

$$
E(\mathcal P)=
\left|T(v)-\sum_{I\in\mathcal P}G_I
\left(\frac{H_I(u)}{G_I}\right)^{v/u}\right|.
$$

Here $n$ counts bins, so there are $n-1$ finite interior cuts. Endpoints have
zero mass. Let $\mathcal Q_n$ have cuts at the $j/n$ quantiles, $1\le j<n$,
of the probability density proportional to $[e^{-vk}f_K(k)]^{1/3}$. Then

$$
\boxed{
\lim_{n\to\infty} n^2 E(\mathcal Q_n)
=\lim_{n\to\infty} n^2 \min_{\#\mathcal P=n} E(\mathcal P)
=\frac{\sqrt3\,v|v-u|S^2}{2B\,D_v^{3/2}}\,T(v).
}
$$

For $u=v$ every partition is exact. In the proof assume $u\ne v$. The conclusion
is asymptotic for fixed parameters and makes no claim of exact optimality
for a prescribed finite number of bins.

## 1. Coordinates and the interior error

Choose $0<w\le\min(u,v/2)$ and set

$$
X=e^{-wK},\qquad p=u/w\ge1,\qquad r=v/w\ge2,\qquad
f_X(x)=\frac{f_K(-\log x/w)}{wx},\quad 0<x<1 .
$$

The change of coordinates reverses interval order. For an $x$-cell $I=[a,b]$,
write $g=\int_I f_X$ and let $\mathbb E_I$ denote expectation conditional on
membership in $I$. Its absolute error is

$$
e(I)=g\left|\mathbb E_I X^r-(\mathbb E_I X^p)^{r/p}\right|.
$$

The function $\phi(y)=y^{r/p}$ is strictly convex for $v>u$ and strictly
concave for $v<u$. Every signed error has the same sign, so $E$ is the
sum of the $e(I)$. Splitting a cell cannot increase this sum. Indeed, apply
Jensen's inequality to the conditional means of $X^p$ in the child cells,
using their relative masses. A genuine interior cut improves the sum
strictly because the two conditional means differ.

Put

$$
c_0=\frac{r|r-p|}{24},\qquad
\lambda(x)=[x^{r-2}f_X(x)]^{1/3},\qquad
L(I)=\int_I\lambda(x)\,dx,\qquad Z=L([0,1]).
$$

The integral $Z$ is positive and finite by Hölder's inequality, since
$x^{r-2}\le1$ and $f_X$ is a probability density. For cells of width $h$
and midpoint $m$ in any compact subinterval of $(0,1)$,

$$
e(I)=c_0\,m^{r-2}f_X(m)h^3+o(h^3)
=c_0 L(I)^3(1+o(1)). \tag{1}
$$

Both remainders are uniform on the compact subinterval. To see this, the
conditional density of $(X-m)/h$ on $[-1/2,1/2]$ converges uniformly to
one, since $f_X$ is continuous and bounded away from zero there. Thus
$g=f_X(m)h+o(h)$ and
$\operatorname{Var}_I(X^p)=p^2m^{2p-2}h^2/12+o(h^2)$.
Taylor expansion of $\phi$ at $\mathbb E_I X^p$ cancels the linear term.
The quadratic term contributes
$g|\phi''(m^p)|\operatorname{Var}_I(X^p)/2$ to leading order, giving (1).

## 2. A bound uniform up to both endpoints

We need a constant $C$ depending only on the fixed parameters such that

$$
e(I)\le C L(I)^3 \tag{2}
$$

for every sufficiently short cell, including the two end cells. Interior
cells satisfy (2) by (1). The endpoints require different estimates.

**At zero.** For $b>0$ use the tangent to $\phi$ at $b^p$. Its residual is

$$
D_b(x)=x^r-b^r-\frac rp b^{r-p}(x^p-b^p).
$$

Both $D_b(X)$ and $D_b((\mathbb E_I X^p)^{1/p})$ have the sign of $r-p$.
Jensen's inequality shows that subtracting the latter from the conditional
mean of the former can only reduce its magnitude. For $0<t<1$, the function
$s\mapsto t^s$ is decreasing and convex. A secant slope increases in each
endpoint. Since $\min(p-1,r-1)\ge0$ and $\max(p-1,r-1)\ge1$, comparison
with the secant on $[0,1]$ gives

$$
|t^{p-1}-t^{r-1}|\le |p-r|(1-t).
$$

Integrating in $t$ from $x/b$ to $1$ and multiplying by $rb^r$ yields

$$
|D_b(x)|\le \frac{r|r-p|}{2} b^{r-2}(b-x)^2,\qquad
e(I)\le \frac{r|r-p|}{2} b^{r-2}(b-a)^2\int_a^b f_X(x)\,dx. \tag{3}
$$

Continuity gives the estimate at $x=0$. Write $\ell(x)=-\log x$,
$\eta=\pi B/(4Sw)>0$ and $\xi=\pi BSw/4>0$. The transformed density is

$$
f_X(x)=\frac{\sqrt{BSw}}2 e^{\pi B/2}
x^{\eta-1}\ell(x)^{-3/2}e^{-\xi/\ell(x)}. \tag{4}
$$

For $b$ sufficiently small, $f_X(x)$ on $[b/2,b]$ is bounded above and
below by positive constant multiples of $b^{\eta-1}\ell(b)^{-3/2}$.
All comparison constants below are independent of the cell.

* If $a\ge b/2$, the right side of (3) is at most a constant times
  $(b-a)^3 b^{\eta+r-3}\ell(b)^{-3/2}$. The same expression is a lower
  bound for $L(I)^3$ up to a positive factor.
* If $a<b/2$, then
  $\int_a^b f_X\le C_1 b^\eta\ell(b)^{-3/2}$ by (4) and $\eta>0$.
  Equation (3) gives $e(I)\le C_2 b^{\eta+r}\ell(b)^{-3/2}$.
  Integrating $\lambda$ just on $[b/2,b]$ gives the matching lower
  bound for $L(I)^3$ up to a positive factor.

These estimates allow an unbounded $f_X$ at zero.

**At one.** On $[1/2,1]$, the derivative of $x^p$ and the second derivative
of $\phi$ on $[2^{-p},1]$ are bounded. The tangent at $a^p$ therefore gives

$$
e(I)\le C_3\int_a^b (x-a)^2f_X(x)\,dx
\le C_4\int_a^b (x-a)^2\lambda(x)^3\,dx .
$$

By (4), the logarithmic derivative of $\lambda$ with respect to $\log x$ is

$$
\frac{\eta+r-3}{3}+\frac{1}{2\ell(x)}-\frac{\xi}{3\ell(x)^2},
$$

which is negative sufficiently close to one. In that neighborhood,
$(x-a)\lambda(x)\le\int_a^x\lambda$. Consequently

$$
\int_a^b (x-a)^2\lambda(x)^3\,dx
\le \int_a^b \lambda(x)\left(\int_a^x\lambda(t)\,dt\right)^2 dx
=\frac{L(I)^3}{3}.
$$

This proves (2) near one. Together the two endpoint neighborhoods and an
overlapping compact interior interval cover every sufficiently short cell.

## 3. Attainment and the matching lower bound

Use cuts of equal $\lambda$-mass, so each cell has $L(I)=Z/n$. The mesh
tends to zero because the normalized cumulative integral of $\lambda$ is a
continuous strictly increasing bijection of $[0,1]$, with uniformly continuous
inverse. Let $J=[\delta,1-\delta]$, where $0<\delta<1/2$ is fixed.
At most $n(1-L(J)/Z)+2$ cells fail to lie inside $J$. For cells within $J$,
the quotients $e(I)/L(I)^3$ converge uniformly to $c_0$ by (1).
All quotients are bounded by (2) for large $n$. Since

$$
n^2 E(\mathcal Q_n)=Z^3\,\frac1n\sum_{I\in\mathcal Q_n}
\frac{e(I)}{L(I)^3},
$$

first letting $n\to\infty$ and then $\delta\downarrow0$ gives $c_0 Z^3$.

For completeness, a minimizing partition exists. In $x$ coordinates allow
repeated cuts on the compact ordered simplex. An empty cell contributes
zero continuously because both transmitted and fitted masses lie in $[0,g]$.
Any repeated cut can be replaced by splitting a positive-width cell, which
decreases the error. A minimizer therefore has $n$ positive-width cells.

Take such a minimizer and intersect its cells with $J$, discarding empty
intersections. The resulting at most $n$ intervals cover $J$. Splitting at
the two endpoints of $J$ and discarding exterior errors gives a lower bound
for the original error. The mesh on $J$ tends to zero. Otherwise some
intersection has length bounded away from zero along a subsequence. Its
error has a positive lower bound by continuity, compactness and strict
Jensen, contradicting the $O(n^{-2})$ construction above. Applying (1)
and the power-mean inequality to the surviving cells $I'$ gives

$$
\min_{\#\mathcal P=n} E(\mathcal P)
\ge (c_0-o(1)) \sum_{I'} L(I')^3
\ge (c_0-o(1))\,\frac{L(J)^3}{n^2}.
$$

Letting $\delta\downarrow0$ proves the matching lower bound.

## 4. Explicit design distribution and constant

Under $x=e^{-wk}$ the positive measure $\lambda(x)\,|dx|$ becomes
$w^{2/3}[e^{-vk}f_K(k)]^{1/3}\,dk$. This identifies the equal-mass
partition above with $\mathcal Q_n$ and removes dependence of its physical
cuts on $w$. Define

$$
\alpha=\frac{\pi BS}{12},\qquad
\beta=\frac{\pi B}{12S}+\frac v3=\frac{\pi B}{12S}D_v .
$$

The normalized design density in $k$ and its cumulative distribution are

$$
\rho_v(k)=\sqrt{\frac{\beta}{\pi k}}\,
 e^{2\sqrt{\alpha\beta}-\alpha/k-\beta k},
$$

$$
F_v(k)=\frac12\left[
\operatorname{erfc}\!\left(\sqrt{\alpha/k}-\sqrt{\beta k}\right)
-e^{4\sqrt{\alpha\beta}}\operatorname{erfc}\!\left(\sqrt{\alpha/k}+\sqrt{\beta k}\right)
\right]. \tag{5}
$$

For positive $\alpha,\beta$, differentiation of (5) gives $F_v'=\rho_v$.
The limits at zero and infinity are zero and one. This both normalizes
$\rho_v$ and evaluates the design integral. The **minus sign** between
the two terms in (5) is important. Using a plus sign instead gives derivative
$\sqrt{\alpha/\pi}\,k^{-3/2} e^{2\sqrt{\alpha\beta}-\alpha/k-\beta k}$.
With $\alpha=\pi BS/4$, $\beta=\pi B/(4S)+t$ this latter derivative
is $e^{-tk}f_K(k)/T(t)$, proving the stated transmission law, including
$T(0)=1$.

In increasing $k$ order use $k_j=F_v^{-1}(j/n)$. In increasing $x$ order
use $x_j=\exp[-w F_v^{-1}(1-j/n)]$ for interior cuts. Finally,

$$
Z^3=w^2\frac{\sqrt{BS}}2
\left(\frac{\pi}{\beta}\right)^{3/2} e^{\pi B/2-6\sqrt{\alpha\beta}}
=w^2\frac{12\sqrt3\, S^2}{B D_v^{3/2}}\,T(v).
$$

Multiplying by $c_0$ and using $w^2r|r-p|=v|v-u|$ gives the claimed
constant.

## 5. Uniform grids and numerical checks

For uniform cells in $x$, (3) bounds $n^2 e(I)$ by a constant times
the cell probability. Applying (1) on compact interiors and letting the
endpoint masses tend to zero gives

$$
\lim_{n\to\infty} n^2 E(\mathcal U_n)
=c_0\int_0^1\lambda(x)^3 dx
=c_0 T(v-2w).
$$

At $r=2$ the factor is $T(0)=1$. For $u\ne v$ this uniform-grid constant
is strictly larger than $c_0Z^3$, since $\lambda$ is positive in the
interior, tends to zero at one and hence is not almost everywhere constant.

Run `python3 -IB numerical_limits.py` for the [numerical check](numerical_limits.py).
It uses the plus sign for bin integration and the minus sign for design.
Direct quadrature of the density in $\log k$ checks both cumulative laws.
Across six parameter choices, at 4096 bins the scaled errors on quantile
grids differ by less than 0.026% from the limiting constants.

The calculation also illustrates the finite-grid distinction. For
$S=B=u=1$, $v=2$ and two bins, the design median is about 0.789224.
The computed error falls from 0.0134605 to 0.0133429 when the cut is
increased by 5%. These are floating-point checks only. The
[Lean comparison](Refinement.lean) proves the strict
finite split and its equality cases. The asymptotic results above are
proved here on paper.
