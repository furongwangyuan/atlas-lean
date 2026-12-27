# Inferring a thermal's launch size and buoyancy frequency

Three equally spaced radius measurements can separate a finite launch
radius from an unknown buoyancy frequency. This requires a known release
time, zero initial momentum and measurements during the first ascent.
The reconstruction below includes uniform fluid and the limiting case of
zero initial volume. It also gives a test for inconsistent measurements.

## From the balances to three numbers

Take positive constants $\mu,a,\gamma,B$ and $N\ge0$. Let $R$ be the
radius, $V=\mu R^3$ the volume, $w$ the upward speed, $P=Vw$, $H$ the
integrated buoyancy and $Z$ the rise. The model assumes

$$
 V'=aR^2w,\qquad \gamma P'=H,\qquad H'=-N^2 P,\qquad Z'=w,
 \qquad (R,P,H,Z)(0)=(R_i,0,B,0).
$$

Allow $R_i\ge0$. Interpret the release and ascent endpoints by continuity
of these four fields. The equations apply in the interior where $R>0$.
The constant inertia factor $\gamma$ allows either convention for added
mass. Set

$$
 \alpha=\frac{a}{3\mu},\quad \omega=\frac{N}{\sqrt\gamma},\quad
 I=R_i^4,\quad K=\frac{2\alpha B}{\mu\gamma},\quad
 \operatorname{sinc}(x)=\frac{\sin x}{x},\quad \operatorname{sinc}(0)=1.
$$

The oscillator gives $P(t)=Bt\operatorname{sinc}(\omega t)/\gamma$.
As $R'=\alpha w$ and $(R^4)'=4\alpha P/\mu$, integration gives

$$
 R(t)^4=I+Kt^2\operatorname{sinc}^2(\omega t/2),\qquad
 R(t)-R_i=\alpha Z(t).
$$

In SI units $I$ is in $\mathrm{m}^4$ and $K$ in $\mathrm{m}^4/\mathrm{s}^2$.
There is no assumption of a finite initial speed when $I=0$.

For readings at $\Delta,2\Delta,3\Delta$ with $\Delta>0$ and
$3\omega\Delta\le\pi$, introduce

$$
 \theta=\omega\Delta,\quad z=1+2\cos\theta\in[2,3],\quad
 u=K\Delta^2\operatorname{sinc}^2(\theta/2)>0.
$$

Write $p,q,r$ for the **fourth powers** of the three radii. The double
and triple angle identities give

$$
 (p,q,r)=(I+u,\ I+(z+1)u,\ I+z^2u).
$$

Indeed the two squared sine ratios are $4\cos^2(\theta/2)=z+1$ and
$(1+2\cos\theta)^2=z^2$. At $\theta=0$ the multipliers are $4,9$.
For $z=2$ the third sample is exactly at the end of ascent.

## Exact recovery and its limits

Put $d=q-p$ and $e=r-p$. The complete consistency test is

$$
 p>0,\qquad d>0,\qquad \frac32 d\le e\le\frac83 d,\qquad d^2\le pr.
$$

To prove it, note that $d=zu$ and $e=(z^2-1)u$. Thus
$s=e/d=S(z)=z-1/z$ lies in $[3/2,8/3]$. The strictly increasing
function $S$ gives the unique solution

$$
 z=\frac{s+\sqrt{s^2+4}}2,\qquad
 u=\frac{d}{z}=\frac{\sqrt{e^2+4d^2}-e}{2},\qquad I=p-u.
$$

Use $d/z$ to avoid subtraction of nearly equal numbers. The positive
root $u$ satisfies $u(u+e)=d^2$, so $I\ge0$ is equivalent to
$d^2\le p(p+e)=pr$. Conversely the test permits precisely this solution.
The last inequality is an equality exactly at zero initial volume.

The remaining reconstruction is

$$
 R_i=I^{1/4},\qquad \theta=\arccos((z-1)/2),\qquad
 \omega=\theta/\Delta,\qquad
 K=\frac{u}{\Delta^2\operatorname{sinc}^2(\theta/2)}.
$$

For any two distinct sample times, the ratio of the radius increment to
the rise increment fixes $\alpha$. With $\mu,\gamma$ calibrated, one then
has $a=3\mu\alpha$, $N=\sqrt\gamma\,\omega$ and $B=\mu\gamma K/(2\alpha)$.
Without a rise measurement, scaling $\alpha$ and $B$ by reciprocal factors
leaves the radii unchanged. Without inertia calibration one may scale
$\gamma,B,N^2$ by the same positive factor. This preserves every radius
and rise. The observations alone cannot choose the added mass convention.

Two radii at $\Delta,2\Delta$ give $u=d/z$ and $I=p-d/z$. For $p,d>0$
every $z\in[\max(2,d/p),3]$ is feasible. The interval can be empty or
a singleton. In its interior there is a continuum of indistinguishable
models even if a rise difference fixes $\alpha$.

## Exact bounds from intervals

Suppose $p,q,r$ lie in separate closed intervals $[L_j,H_j]$, $j=1,2,3$,
with finite nonnegative endpoints. For radius intervals, first raise their
endpoints to the fourth power. The following projection assumes all
combinations within the observation box are allowed.

Reject immediately unless

$$
 H_1>0,\qquad H_2>L_1,\qquad H_3>\max(L_1,L_2).
$$

These strict tests follow from $0<p<q<r$. For a candidate $2\le z\le3$
put $s=S(z)$. The exact remaining conditions are

$$
 \begin{aligned}
 (z+1)H_1 &\ge L_2,\\
 M(z)=\min\left(z^2H_1,\frac{z^2H_2}{z+1},L_1+s(H_2-L_1)\right)&\ge L_3,\\
 H_1+s(L_2-H_1)&\le H_3\quad\text{if }L_2>H_1.
 \end{aligned}
$$

Each term of $M$ increases with $z$. Consequently the feasible set is
empty or a closed interval, even for overlapping readings. For explicit
endpoints use $D(c,b)=(c+\sqrt{c^2+4b})/2$. Start with $[2,3]$ and
increase the lower endpoint to at least each of

$$
 \frac{L_2}{H_1}-1,\quad \sqrt{L_3/H_1},\quad
 D(L_3/H_2,L_3/H_2),\quad D((L_3-L_1)/(H_2-L_1),1).
$$

When $L_2>H_1$, also decrease the upper endpoint to at most
$D((H_3-H_1)/(L_2-H_1),1)$. Reversed endpoints mean infeasibility.
The frequency range follows in **reverse** endpoint order under
$z\mapsto\arccos((z-1)/2)/\Delta$ for $\omega$.

### Proof and a witness for every feasible value

Fix $z$. The first two readings must satisfy $p<q\le(z+1)p$.
For these pairs the predicted third reading is the linear function
$r=p+s(q-p)$. Its maximum is attained at

$$
 p_1=\max(L_1,\min(H_1,H_2/(z+1))),\qquad
 q_1=\min(H_2,(z+1)p_1).
$$

Indeed at fixed $p$ the upper envelope is
$\min(z^2p, sH_2-(s-1)p)$, increasing then decreasing. The proposed
$p_1$ clamps its peak to the first interval. The conditions
$(z+1)H_1\ge L_2$ and $H_2>L_1$ ensure $q_1\ge L_2$ and $q_1>p_1$.
Substitution yields $M(z)$ in the three possible positions of the peak.

If $L_2>H_1$, the minimizing pair is $(p_0,q_0)=(H_1,L_2)$ and its
value is $m=H_1+s(L_2-H_1)$. Otherwise take
$p_0=q_0=m=\max(L_1,L_2)$. This pair is in the closure of the allowed
pairs. Its value is the unattained infimum since $r>q>p$.
In this case $H_3>m$ and $M>m$.

Set $r_*=\min(H_3,M)$ and interpolate the two pairs with weight
$\lambda=(r_*-m)/(M-m)$ on $(p_1,q_1)$. When $M=m$, take just that
maximizing pair. In the open case $\lambda>0$, so the resulting pair
always has $q>p$. All other constraints are closed and linear for fixed
$z$. This gives $r=r_*$ in the third box, $u=(q-p)/z>0$ and $I=p-u\ge0$.
Thus the endpoint calculations are simultaneous, including at tangencies.

For example, the boxes $[0,1],[0,1],[1,1]$ admit every $z\in[2,3]$
by taking $I=0,u=1/z^2$. The boxes $[0,1],[1,2],[0,1]$ admit none.
The point readings $(1,3,5)$ give the irrational singleton $z=1+\sqrt2$.

## Sharp error estimates

For two admissible triples at the same $\Delta$ use tildes for the
second reconstruction. Write $\delta$ for the largest absolute change
among $p,q,r$ and $d_*=\min(d,\tilde d)>0$. Then

$$
 \begin{aligned}
 |\tilde u-u| &\le \tfrac85\delta,&
 |\tilde I-I| &\le \tfrac{13}5\delta,\\
 |\tilde\theta^2-\theta^2| &\le \tfrac{24}5\delta/d_*,&
 \Delta^2|\tilde K-K| &\le
 \left(\tfrac{2\pi^2}{45}+\tfrac{4\pi}{5\sqrt3}\right)\delta .
 \end{aligned}
$$

All four constants are best possible. The first, second and fourth
estimates have no small denominator. Frequency recovery becomes
sensitive when the change $q-p$ is small.

### Proof

The line segment between the data sets remains admissible. Indeed
$d^2\le pr$ is equivalent here to
$\sqrt{e^2+4d^2}\le 2p+e$, a convex condition. The other tests are
linear. Along the segment $d\ge d_*$. It suffices to bound sums of
absolute values of partial derivatives in $(p,q,r)$ and integrate.

Differentiating $u(u+e)=d^2$ and $s=e/d$ gives

$$
 \nabla u=\frac{(1-2z,2z,-1)}{z^2+1},\qquad
 \nabla s=\frac{(s-1,-s,1)}{d}.
$$

The first norm is $4z/(z^2+1)\le8/5$ and the norm for $I=p-u$ is
one larger. The second is $2s/d$. Since
$d(\theta^2)/dz=-\theta/\sin\theta$ with limiting value $-1$ at $z=3$,

$$
 s\left|\frac{d(\theta^2)}{ds}\right|
 =\frac{z(z^2-1)}{z^2+1}\frac{\theta}{\sin\theta}
 \le \frac{4z(z-1)}{z^2+1}\le\frac{12}{5}.
$$

The first inequality uses $\sin\theta/\theta\ge\cos^2(\theta/2)=(z+1)/4$,
equivalent to $\tan(\theta/2)\ge\theta/2$. The last rational function
increases on $[2,3]$.

For the amplitude put $h=3-z=4\sin^2(\theta/2)$ and
$F(h)=\theta^2/h$ with $F(0)=1$. Then $\Delta^2K=uF(h)$.
The function $F$ has a positive power series on $[0,1]$. To see this,
$Q(h)=\theta^2=4\arcsin^2(\sqrt h/2)$ is analytic at zero and satisfies

$$
 h(4-h)Q''+(2-h)Q'=2,\qquad Q(0)=0,\quad Q'(0)=1.
$$

Direct differentiation gives the equation. Matching coefficients of
$F(h)=\sum_{n\ge0}c_n h^n$ gives $c_0=1$ and
$c_{n+1}/c_n=(n+1)^2/((n+2)(4n+6))<1/4$.
In particular $F,F',F''$ are positive. The signs of $\nabla u$ and
$\nabla h$ agree coordinate by coordinate. Hence the sum of absolute
partial derivatives of $uF(h)$ is

$$
 A(z)F(h)+C(z)F'(h),\qquad
 A(z)=\frac{4z}{z^2+1},\qquad C(z)=\frac{2(z^2-1)}{z^2+1}.
$$

Its derivative in $z$ is $A'F+(C'-A)F'-CF''<0$, since
$A'<0$ and $C'-A=z A'$. At $z=2$ use $F(1)=\pi^2/9$ and
$F'(1)=2\pi/(3\sqrt3)-\pi^2/9$ to obtain the claimed constant.

### Attainment in the limit

Starting with $(1,3,4)$ at $z=2$, perturb the readings by
$(+\varepsilon,-\varepsilon,+\varepsilon)$. Then $e$ stays fixed,
$s$ increases and $I$ increases from zero. For small positive
$\varepsilon$ the perturbed triple is admissible. The direction
simultaneously realizes the absolute derivative sums for $u,I,K$ at
$z=2$. Starting instead with $(2,5,10)$ at $z=3$, use
$(-\varepsilon,+\varepsilon,-\varepsilon)$. Here $I$ starts at one,
$s$ decreases and $d_*=3$. The corresponding derivative of $\theta^2$
has magnitude $24/(5d_*)$. These one-sided limits prove sharpness.

Concavity of the root functions gives

$$
 |\tilde R_i-R_i|\le (13\delta/5)^{1/4},\qquad
 |\tilde\omega-\omega|\le\frac{1}{\Delta}\sqrt{\frac{24\delta}{5d_*}}.
$$

The same examples show why the fourth root at zero volume and the square
root at zero frequency are unavoidable. With both radii bounded away
from zero, divide the difference in $I$ by the sum of the four cubic
products in the difference of fourth powers. For positive frequencies
bounded away from zero, divide the difference in squared frequencies by
the sum of the frequencies. Both operations restore linear error estimates
when $d_*$ also stays bounded away from zero.

## A bounded measurement example

Take fourth-power boxes $[7/4,9/4]$, $[17/4,19/4]$ and $[7,15/2]$
in consistent units. The opposite corners $(7/4,19/4,7)$ and
$(9/4,17/4,15/2)$ are both admissible. They give
$z_{\min}=(7+\sqrt{113})/8$ and $z_{\max}=(21+\sqrt{697})/16$.
The derivative signs above and the admissible line segments from each
corner to any feasible triple show that these same two corners give
the exact extrema of all five quantities below.

| Quantity | At the first corner | At the second corner |
| --- | ---: | ---: |
| $z$ | 2.203768 | 2.962547 |
| $\theta$ (radians) | 0.924937 | 0.193830 |
| $u$ | 1.361304 | 0.675094 |
| $I$ | 0.388695 | 1.574905 |
| $K\Delta^2$ | 1.462652 | 0.677212 |

Each displayed value is rounded down with error less than $10^{-6}$.
This is a synthetic example of bounded errors. It assumes no probability
distribution for observations.

## Formal scope

[Inversion.lean](Inversion.lean) verifies eight results. It proves that the
algebraic model describes exactly the sampled cosine and uniform profiles
and that the inverse angle is unique on the ascent interval. It proves the
reconstruction formulas for $z,u,I$, joint uniqueness, the zero-volume
boundary and the consistency test in both directions. For interval data it
proves both the projection inequalities and the explicit radical endpoints
with the strict tests for overlapping boxes. The conversion to dimensional
parameters, the two-reading argument, the sensitivity bounds and their
sharpness are analytical results in this note.

## Reproduction

Run `python3 -IB inversion.py` with the [exact check](inversion.py).
The script uses rational arithmetic and quadratic radicals, including
comparisons between different radicals by squaring quantities of known
sign. It tests all 3,375 triples of closed intervals with integer endpoints
from 0 through 4. It verifies both endpoints of the 1,196 feasible boxes
including 150 irrational endpoint occurrences. An independent elimination
of $I$ agrees at those endpoints and at five fixed values of $z$ per box
for 16,875 additional comparisons.

The script also checks 136 exact round trips and each sharpness family
at 17 scales. It brackets the example and the amplitude constant with the
series above. The tails of $F$ and $F'$ are bounded by $4/3$ and $2$
times their respective first omitted terms, from the coefficient ratio.
These computations supplement the analytical proofs.
