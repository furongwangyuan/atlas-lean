# One partition for several evaluation amounts

Use the Malkmus density and fitted transmission of [MultiAmount.md](MultiAmount.md).
Fix $S,B,u>0$ and a finite list of positive evaluation amounts $v_1,\ldots,v_m$.
Let $E_i(\mathcal P)$ denote the absolute error in whole-band transmission at
$v_i$ from a single partition $\mathcal P$ fitted at $u$. The objective is
$\sum_i E_i(\mathcal P)$. Taking absolute values separately matters when
the evaluations straddle the fit.

## Leading error and common cuts

Define
$$
A_i(k)=\frac{v_i|v_i-u|}{24}e^{-v_i k}f_K(k),\qquad
A(k)=\sum_i A_i(k),\qquad Z=\int_0^\infty A(k)^{1/3}\,dk.
$$

If at least one $v_i\ne u$, take $\mathcal Q_n$ to be the $n$ intervals of
equal mass under the density $A^{1/3}/Z$. Then

$$
\lim_{n\to\infty} n^2\sum_i E_i(\mathcal Q_n)
=\lim_{n\to\infty} n^2\min_{\#\mathcal P=n}\sum_i E_i(\mathcal P)
=Z^3 .
$$

An evaluation at $u$ contributes zero. If all amounts equal $u$, every
partition is exact. Fixed positive importance weights can be included by
multiplying each error and its corresponding $A_i$ by the same weight.

**Proof.** Omit zero terms and take $0<w\le\min(u,\min_i v_i/2)$.
In $x=e^{-wk}$ coordinates the measures $A_i(k)^{1/3}|dk|$ have densities
$$
\lambda_i(x)=\left[\frac{r_i|r_i-p|}{24}
x^{r_i-2}f_X(x)\right]^{1/3},
\qquad p=u/w,\quad r_i=v_i/w .
$$
The joint density before normalization is $\lambda=(\sum_i\lambda_i^3)^{1/3}$.
It is positive in the interior and integrable because it is at most
$\sum_i\lambda_i$. For each amount, every signed cell error has the same
sign, so the objective adds over cells. By (1) in
[QuantileGrid.md](QuantileGrid.md), the sum of absolute errors in a short
interior cell $I$ of midpoint $x_I$ and width $h$ is
$h^3\sum_i\lambda_i(x_I)^3+o(h^3)=(\int_I\lambda)^3(1+o(1))$
uniformly on compact interiors. By (2) there, the error in any sufficiently
short cell, including either end cell, is at most
$\sum_i C_i(\int_I\lambda_i)^3\le(\sum_i C_i)(\int_I\lambda)^3$.

These are precisely the two estimates used in §3 of that proof. Equal-mass
cells shrink uniformly, and those outside a compact interior have arbitrarily
small limiting proportion as the interior expands. Averaging the cell
estimates gives $Z^3$. Conversely, intersect minimizing cells with a fixed
compact interior $J$. Refinement improves each active contribution. A
positive-width cell has strictly positive error, so the restricted mesh tends
to zero. The resulting at most $n$ cells give the lower bound
$(1-o(1))(\int_J\lambda)^3/n^2$ by the power-mean inequality. Expanding $J$
proves the result.

## Cost of sharing the grid

Allowing a different grid for each evaluation gives the smaller or equal
constant $\sum_i(\int A_i^{1/3})^3$. Indeed, under the probability density
$A^{1/3}/Z$ let $Y_i=(A_i/A)^{1/3}$. Then $\sum_iY_i^3=1$ and the ratio
of the separate sum to the common constant is $\sum_i(\mathbb E Y_i)^3\le1$.
Strict convexity gives equality only when every $Y_i$ is constant almost
everywhere. This holds exactly when all active amounts coincide, since two
distinct active amounts have a nonconstant exponential ratio $A_i/A_j$.

For $S=1$, $B=0.01$, $u=10$ and $v_i=5,20,40$, the common constant is
approximately **0.4334954346**. The separate constants are approximately
0.0918733615, 0.0619296671 and 0.0946366922, summing to **0.2484397209**.
Thus the ratio is about 1.745 at equal bin counts per evaluation.
These limits concern unrestricted cuts. A fixed finite candidate set or
a finite bin count defines a different optimization problem.

Run `python3 -IB joint_limits.py` to reproduce the [numerical check](joint_limits.py).
Composite Simpson quadrature in $\log k$ and $\sqrt{k}$ agrees at the displayed
precision. Each coordinate also reproduces the single-amount constants from
[QuantileGrid.md](QuantileGrid.md). The numbers are floating-point estimates.
