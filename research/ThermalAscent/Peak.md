# How much does a near-maximum speed constrain the phase?

Let a thermal start from rest with positive release parameter $d$.
The [finite-release model](Finite.md) writes this parameter as
$\delta=(R_i/r_0)^4$. Put $x=1-\cos\tau$, so $0\le x\le2$ during ascent.
The fourth powers of two dimensionless speeds at matched inertia are

$$
 S_d(x)=\frac{x^2(2-x)^2}{(d+x)^3},
 \qquad U_d(u)=\frac{4u^2}{(d+u)^3},\quad u=\tau^2/2 .
$$

The domain of $U_d$ is $u\ge0$. Comparison of the two maxima allows
different observation times. For a comparison at a common time, use
[the ratio theorem](Comparison.lean) instead.

## A bound valid from launch to turnover

There is a unique $b\in(0,1)$ with $4d(1-b)=b(2+b)$. The left side
decreases to zero and the right side increases from zero. Define
$M=S_d(b)=64(1-b)^3/[27b(2-b)]$. Then

$$
 1-\frac{S_d(x)}{M}\ge \frac{(x-b)^2}{(2-b)^2}.
$$

Consequently the maximum is unique. A measured speed of at least a
fraction $f\in[0,1]$ of the maximum requires
$|x-b|\le(2-b)\sqrt{1-f^4}$. This bounds the cosine of the phase.
Converting a cosine interval to a phase interval reverses its endpoints.

The proof uses the exact identity

$$
\begin{aligned}
 M(d+x)^3\left((2-b)^2-(x-b)^2\right)
 -(2-b)^2x^2(2-x)^2 &=(x-b)^2(2-x)P(x),\\
 P(x)&=Mx^2+\left(M(3d+2)+(2-b)^2\right)x\\
 &\quad+\frac{2(1-b)(b+2)^3}{27(2-b)} .
\end{aligned}
$$

Substitute $d=b(2+b)/[4(1-b)]$ and expand. All three coefficients of
$P$ are positive. Dividing by $M(d+x)^3(2-b)^2$ proves the estimate.
Equality occurs only at the peak and at $x=2$. The latter fixes the
largest possible coefficient of $(x-b)^2$.

The uniform maximum is $U_d(2d)=16/(27d)$. In this case the exact gap is

$$
 1-\frac{U_d(u)}{U_d(2d)}
 =\frac{(u-2d)^2}{4(d+u)^2}+\frac{3u(u-2d)^2}{4(d+u)^3}.
$$

The second term vanishes at launch and at the peak. These identities
and bounds are checked in [Peak.lean](Peak.lean).

## When does a change in inertia reverse the comparison?

Set $c=1-b$ and let $\kappa=\gamma_U/\gamma_S>0$ denote the ratio of
the inertia factors. From [the speed scales](Finite.md) the comparison
of the separate peaks becomes

$$
 \left(\frac{w_{S,*}}{w_{U,*}}\right)^4
 =\kappa^2\frac{c^2(3-c)}{1+c},
 \qquad d=\frac{(1-c)(3-c)}{4c}.
$$

At fixed $\kappa$ the expression on the right increases strictly with
$c$, and $d$ decreases strictly. For $0<\kappa\le1$ the stratified peak
is always lower. When $\kappa>1$ exactly one release parameter gives
equal peak speeds. Smaller releases give the larger stratified peak.

With the two source conventions $\kappa=3/2$, the equation becomes
$9c^2(3-c)=4(1+c)$. Evaluation at the rational numbers
$0.52265690155236$ and $0.52265690155237$ brackets its root. Since the
release function decreases, the resulting bounds are

$$
 0.565640014997 < d_{\mathrm{critical}} < 0.565640014998 .
$$

[Crossover.lean](Crossover.lean) checks the monotonicity, unique
equal-peak cosine, threshold comparison and this rational enclosure.
The derivation of the physical scales and the interpretation of the
two inertia choices are analytical.

## The zero-volume limit

At $d=0$ the similarity speeds diverge as the time since release
approaches zero. The finite peak analysis above requires $d>0$.
For zero initial radius, the ratio at matched inertia is
$\cos(\tau/2)/\sqrt{\operatorname{sinc}(\tau/2)}$ on $0<\tau<\pi$.
Its deficit below one is positive and less than $\tau^2/8$. With
the two source conventions the zero-volume speed ratio tends to
$(3/2)^{1/4}$ as $\tau\downarrow0$.

[Limit.lean](Limit.lean) applies the two source laws under their
stated hypotheses and connects the scales. [checks.py](checks.py)
checks the algebra at 1,024 parameter combinations and computes
independent rational enclosures for the ratio, Taylor coefficients
and the time of equal instantaneous speeds. The [solution proof](Existence.lean)
handles the singular launch directly.
