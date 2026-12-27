# One transmission grid for several absorber amounts

How much accuracy survives if the bins and coefficients fitted at $u$ are
reused across different absorber amounts $v$? Here we allow arbitrary
positive $u,v$. The case $v=2u$ in [Quantization.md](Quantization.md)
has an exact variance formula. The argument below controls the error on
both sides of the fit, even when the corresponding power has a singular
second derivative at zero.

We use the Malkmus density $f$, positive $S,B$, and whole-band
transmission $T(t)=\int_0^\infty f(k)e^{-tk}\,dk$ from
[enclosures.md](enclosures.md). All results on this page are analytic.
They use the same high-resolution principle as the quadratic case. They
do not rely on numerical estimates.

## A finite bound that includes the unbounded absorption bin

Choose $0<w\le\min(u,v/2)$ and define

$$
X=e^{-wK},\qquad p=u/w\ge1,\qquad r=v/w\ge2,\qquad
 f_X(x)=\frac{f(-\log(x)/w)}{wx}.
$$

For each interval $I=[a,b]\subset[0,1]$ of positive length let $M$ be
its probability and take conditional expectations on it. Endpoints have
zero mass. Its contribution to the true transmission minus the frozen
prediction is

$$
 M\left(\mathbb E X^r - (\mathbb E X^p)^{r/p}\right).
$$

The function $z\mapsto z^{r/p}$ is convex for $r\ge p$ and concave for
$r\le p$. All cell contributions have the same sign, that of $v-u$.
Refining a partition cannot increase the sum of their absolute values.
Call this sum $E_v$.

When $r=p$ the error vanishes. Otherwise set $\sigma=\operatorname{sign}(r-p)$.
The tangent at $b^p$ bounds the absolute cell error above by
$M\,\mathbb E H(X)$, where

$$
H(x)=\sigma\left[x^r-b^r-\frac r p b^{r-p}(x^p-b^p)\right].
$$

Here $H(b)=H'(b)=0$. For $t=x/b\in(0,1]$,

$$
H''(x)=\sigma r b^{r-2}\big[(r-1)t^{r-2}-(p-1)t^{p-2}\big]
\le r |r-p| b^{r-2}.
$$

Indeed the power with larger exponent is smaller on this interval.
For $r>p$ the bracket is at most $(r-p)t^{r-2}$. For $p>r$ the
negated bracket is at most $(p-r)t^{p-2}$. Integrate twice, using
continuity to reach $x=0$. We get

$$
 E_v(I)\le\frac{r|r-p|}{2}\,M b^{r-2}(b-a)^2.
$$

Consequently a single uniform $X$ grid with $n$ cells satisfies

$$
 E_v\le\frac{v|v-u|}{2w^2 n^2}.
$$

For an entire range $0<v_{\min}\le v\le v_{\max}$, the same cuts
work by choosing $w=\min(u,v_{\min}/2)$. Replacing the numerator by
$v_{\max}\max(|v_{\min}-u|,|v_{\max}-u|)$ gives a uniform guarantee.
The special case $v=2u$, $w=u$ admits the sharper variance bound
$1/(4n^2)$. At zero absorber amount both transmissions equal one.

## Limiting error

Write $U_n(w)$ for $E_v$ on the uniform $X$ grid and $D_n$ for its
infimum over all $n$-interval partitions. For $v\ne u$ define

$$
 A(x)=\frac{r|r-p|}{24}\,f_X(x)x^{r-2}.
$$

Then

$$
 \lim_{n\to\infty}n^2 U_n(w)=\int_0^1 A(x)\,dx
 =\frac{v|v-u|}{24w^2} T(v-2w),\qquad
 \lim_{n\to\infty}n^2D_n=\left(\int_0^1 A(x)^{1/3}\,dx\right)^3.
$$

### Proof on compact interiors

Let $J$ be a closed interval inside $(0,1)$, $h(x)=x^p$ and
$\phi(z)=z^{r/p}$. On any subcell $I\subset J$, Taylor's theorem at
$\mathbb E h(X)$ bounds the absolute gap above and below by half the
conditional variance of $h(X)$ times the corresponding extreme of
$|\phi''|$ on $h(J)$. The linear term integrates to zero.

For the variance, minimize $\int_I(h(x)-c)^2f_X(x)\,dx$ over $c$.
The minimizer is in $h(I)$. Write it as $h(z)$, bound the density and
$h'$ from below on $J$ and use
$\int_I(x-z)^2dx\ge|I|^3/12$. For an upper bound, take $z$ at the
midpoint and bound the same factors from above. Combining gives

$$
 A_J^- |I|^3\le E_v(I)\le A_J^+ |I|^3,\qquad
 A_J^-=\frac1{24}
 \inf_{h(J)}|\phi''|\cdot(\inf_J h')^2\cdot\inf_J f_X,
$$

with suprema in $A_J^+$. Both extremes approach $A(x)$ as $J$ contracts
to any interior point $x$, uniformly on compact interior sets. This follows
from $|\phi''(h(x))|(h'(x))^2=r|r-p|x^{r-2}$.

### Endpoints and arbitrary partitions

For the uniform grid, summation gives the Riemann integral over compact
interiors. The finite bound controls the omitted cells after rescaling
by $n^2$ by a constant times their total mass, which tends to zero as the
interior exhausts $(0,1)$. The same reasoning on any fixed block $J$ of
length $L_J$ shows that $m$ equal subcells there give a local error with
$m^2 E_v(J)\to L_J^2\int_J A$.

Split any $n$-cell partition at the boundaries of $q$ fixed blocks.
This decreases or preserves the error and gives at most $n+q-1$ pieces.
On interior blocks use $A_J^-$ above, and on endpoint blocks set it to
zero. If $m_J$ pieces occur in block $J$, convexity of the cube and
Hölder's inequality give

$$
 E_v\ge\sum_J\frac{A_J^- L_J^3}{m_J^2}
 \ge\frac{(\sum_J L_J(A_J^-)^{1/3})^3}{(n+q-1)^2}.
$$

Take $n\to\infty$, refine the blocks on compact interiors and exhaust
the open interval. This proves the lower bound. Conversely, with blocks
fixed, use cell counts asymptotically proportional to
$(L_J^2\int_J A)^{1/3}$ and subdivide each uniformly. The local uniform
limit yields the coefficient $(\sum_J (L_J^2\int_J A)^{1/3})^3$.
Since $A$ is integrable, the block-average argument of
[Quantization.md](Quantization.md) gives convergence to the stated
optimum as the block mesh decreases.

## What depends on the fit?

Transforming the design measure back to $k$ yields

$$
 A(x)^{1/3}|dx|=
 \left(\frac{v|v-u|}{24}\right)^{1/3}f(k)^{1/3}e^{-vk/3}\,dk.
$$

Thus for a given $v$ the **normalized limiting allocation in absorption
space is independent of the fit amount** for all $u\ne v$. The error
magnitude still depends on $u$. Using the integral from
[Quantization.md](Quantization.md) with $D=\pi B/(12S)+v/3$ gives

$$
 \lim_{n\to\infty}n^2D_n
 =\frac{\sqrt3\,v|v-u|S^2}{2B R_v^3} T(v),\qquad
 R_v=\sqrt{1+\frac{4vS}{\pi B}}.
$$

When $v=u$ every partition is exact and both limits are zero. For a
fixed interval of evaluation amounts, the uniform finite bound above
uses a single grid. The optimal limiting formula concerns each $v$
separately.
