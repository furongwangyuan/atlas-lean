# Existence and uniqueness of a rising plume in uniform stratification

Fix the positive buoyancy frequency $N$, source buoyancy flux $F$ and
entrainment coefficient $\alpha$. The steady top-hat model has a rising
branch with finite height $H$. The height and all three fluxes on $0<z<H$
are unique. The plume passes through neutral buoyancy with positive speed
and continues to rise until its buoyancy flux tends to $-F$.

The neutral height and the top height both scale as
$(F/N^3)^{1/4}/\sqrt\alpha$. The construction below gives the two
constants as definite integrals. See
[PlumeHeights.md](PlumeHeights.md) for numerical enclosures.

**Scope of verification.** Existence is proved analytically here.
[Uniqueness.lean](Uniqueness.lean) and [Entrainment.lean](Entrainment.lean)
prove uniqueness and the height scaling in Lean for *given* branches.
[Compare.lean](Compare.lean) gives a separate comparison with a plume
in a homogeneous fluid.

## Model and boundary conditions

We use [`BalanceAt` and `IsRisingBranch`](../../library/PhyslibExt/EarthScience/StratifiedPlumeHeight.lean#L69-L109)
for a steady, axisymmetric plume in a still Boussinesq fluid. Write $Q$ for
the volume flux, $M$ for the specific momentum flux and $B$ for the signed
buoyancy flux. The upward speed is $w=M/Q$ and the buoyancy relative to
the local ambient is $B/Q$. In particular $B$ is a flux, and $F$ denotes
its source limit.

A branch consists of $H>0$ and functions satisfying $Q,M>0$ and

$$
 Q'=2\alpha\sqrt{\pi M},\qquad M'=\frac{QB}{M},\qquad B'=-N^2Q
 \qquad (0<z<H).
$$

Its boundary conditions are one-sided limits,

$$
 (Q,M,B)\longrightarrow(0,0,F)\quad(z\downarrow0),\qquad
 \frac{M}{Q}\longrightarrow0\quad(z\uparrow H).
$$

Only the open interval carries differential equations. Values assigned
at the endpoints or outside the interval are arbitrary. The ideal point
source permits singular speed and buoyancy. The
[model references](../../library/PhyslibExt/EarthScience/StratifiedPlumeHeight.lean#L54-L62)
are Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*,
pp. 3, 5–6 and 11, and Emanuel, *Atmospheric Convection*, §§2.7–2.8.
We derive the existence and uniqueness results below from those balances
and the stated branch conditions.

## Recovering momentum and volume from signed flux

First consider any branch. Differentiating gives

$$
 (N^2M^2+B^2)'=2N^2M\frac{QB}{M}-2N^2BQ=0.
$$

The source limits fix the constant at $F^2$. Thus $-F<B<F$, and
positivity of momentum selects the positive square root. Define, for
$-F\le s\le F$,

$$
 m(s)=\frac{\sqrt{F^2-s^2}}{N},\qquad
 W(s)=\frac{4\alpha}{N^2}\int_s^F\sqrt{\pi m(t)}\,dt.
$$

Then $M=m(B)$. The integrand is continuous on the closed interval and
positive in its interior, so $W(F)=0$ and $0<W(s)<\infty$ for $s<F$.
On the open branch,

$$
 \frac{d}{dz}W(B(z))=
 -\frac{4\alpha}{N^2}\sqrt{\pi M}\,(-N^2Q)
 =4\alpha Q\sqrt{\pi M}=(Q^2)'.
$$

The difference $Q^2-W(B)$ has zero derivative and tends to zero at the
source. Thus $Q=\sqrt{W(B)}$. These identities are
[proved in Lean](Uniqueness.lean#L53-L138) for any supplied branch.

## Constructing a branch

Now start with $N,F,\alpha>0$ alone. Use the preceding formulas as
definitions of $m$ and $W$. For $-F\le s<F$ put

$$
 Z(s)=\int_s^F\frac{dt}{N^2\sqrt{W(t)}}.
$$

The upper limit is improper. To check it, take $0<x\le F$. The inequality
$Fx\le x(2F-x)\le2Fx$ and the substitution $t=F-r$ give

$$
 W(F-x)=\frac{4\alpha\sqrt\pi}{N^{5/2}}
          \int_0^x [r(2F-r)]^{1/4}\,dr,
$$

$$
 A x^{5/4}\le W(F-x)\le 2^{1/4}A x^{5/4},
 \qquad A=\frac{16\alpha\sqrt\pi\,F^{1/4}}{5N^{5/2}}.
$$

Consequently the integrand of $Z$ at $F-x$ is bounded above by
$x^{-5/8}/(N^2\sqrt A)$, which is integrable at zero. At the other
endpoint $W(-F)>0$, so the integrand extends continuously there.
Set $Z(F)=0$ and $H=Z(-F)$. Then $0<H<\infty$ and $Z$ is a continuous
strictly decreasing bijection from $[-F,F]$ onto $[0,H]$.

Take the continuous inverse and define

$$
 B(z)=Z^{-1}(z),\qquad M(z)=m(B(z)),\qquad
 Q(z)=\sqrt{W(B(z))}\qquad(0\le z\le H).
$$

For functions on the whole real line, extend each by its adjacent
endpoint value on each exterior ray. This choice has no effect on
the branch conditions.

For $0<z<H$ the flux $B(z)$ lies in $(-F,F)$, so both $M$ and $Q$ are
positive. For any interior $s_0$ and $s$, subtracting $Z(s_0)$ cancels
the improper endpoint,

$$
 Z(s)-Z(s_0)=-\int_{s_0}^s\frac{dt}{N^2\sqrt{W(t)}}.
$$

The fundamental theorem of calculus now gives the finite nonzero derivative
$Z'(s)=-1/(N^2\sqrt{W(s)})$ throughout this open flux interval.
The inverse function theorem gives

$$
 B'=\frac{1}{Z'(B)}=-N^2Q.
$$

The positive square roots defining $Q$ and $M$ are differentiable
at every interior height. Differentiate their squares to get

$$
 2QQ'=W'(B)B'=4\alpha Q\sqrt{\pi M},\qquad
 2N^2MM'=-2BB'=2N^2BQ.
$$

Dividing by the positive factors gives the two remaining balances.
At the source the inverse tends to $F$, so $(Q,M,B)\to(0,0,F)$.
At the top it tends to $-F$, so

$$
 (Q,M,B)\longrightarrow(Q_H,0,-F),\qquad Q_H=\sqrt{W(-F)}>0.
$$

In particular $M/Q\to0$. This proves every condition of
`IsRisingBranch` without differentiating the inverse at either endpoint.

## Uniqueness and the two levels

For any branch, the flux identities give $(Z(B(z)))'=1$ in its open
interval. Since $Z(B(z))\to Z(F)=0$ at the source, $Z(B(z))=z$.
The three interior fluxes therefore coincide with the construction
wherever the branch is defined.

To determine its top, observe that $B$ decreases strictly and is
bounded below by $-F$. Thus it has a limit there, strictly less than
$F$. Also $Q^2=W(B)\le W(-F)$, so the prescribed speed limit implies
$M\to0$. The invariant forces $B\to-F$. Taking the limit from below in
$Z(B(z))=z$ gives the same top $Z(-F)$ for every branch.

The [Lean proof](Uniqueness.lean#L155-L276) of uniqueness works even
without the improper integral. It uses the increasing coordinate

$$
 \Psi(s)=\int_0^s\frac{dt}{N^2\sqrt{W(t)}}\qquad(-F<s<F).
$$

Each integration interval is compact and interior, with negative
orientation when $s<0$. On each of two branches the chain rule gives
$(\Psi(B_i(z)))'=-1$, so $\Psi(B_i(z))+z=c_i$.
For any interior $x$ on the first, a sufficiently small positive $y$ on
the second has $B_2(y)>B_1(x)$, since $B_2(y)\to F$. Hence
$c_1-x<c_2-y<c_2$. Let $x\downarrow0$ and exchange the branches to
obtain $c_1=c_2$. Injectivity gives equality of the three fluxes on
the common interior. If one top were lower, the other branch would
have continuous positive speed at the lower top, contradicting the
common speed's left limit of zero. This proves `profile_unique` and
`height_unique` without assuming matched speeds.

At the **neutral level** $H_{\mathrm{n}}=Z(0)$ the buoyancy flux vanishes.
There $M=F/N$ and $Q=\sqrt{W(0)}>0$. In particular the speed is still
positive. The sign of $M'=QB/M$ changes from positive to negative, so
this is the unique interior maximum of momentum flux. Throughout $H_{\mathrm{n}}<z<H$ the
plume rises with negative buoyancy flux. The **level of rest** is reached
in the limit at $H=Z(-F)>H_{\mathrm{n}}$.

## Two parameter changes and a universal height

The [normalization in the model](../../library/PhyslibExt/EarthScience/StratifiedPlumeHeight.lean#L169-L208)
sets $L=(F/N^3)^{1/4}$ and sends the fluxes to

$$
 \frac{Q(Lx)}{NL^3},\qquad
 \frac{M(Lx)}{N^2L^4},\qquad
 \frac{B(Lx)}{F}.
$$

The resulting branch has $N=F=1$, unchanged $\alpha$, and top $H/L$.
Thus a reference branch at these normalized parameters determines
the original height by [`height_from_reference`](Uniqueness.lean#L266-L277).

A second change, [proved in Entrainment.lean](Entrainment.lean#L18-L70),
takes any $\lambda>0$ and sends

$$
 (Q,M,B)(z)\ \longmapsto\
 \big(\lambda Q(\lambda z),M(\lambda z),B(\lambda z)\big).
$$

The two factors of $\lambda$ in the volume derivative replace $\alpha$
by $\lambda^2\alpha$. The other balances acquire the single factor
already present in the transformed volume flux. The source limits
persist, and the new speed is $w(\lambda z)/\lambda$, with left limit
zero at $H/\lambda$. Choose $\lambda=1/\sqrt\alpha$ to obtain unit
entrainment. Normalizing both branches and applying uniqueness gives
`universal_height` for any two supplied branches,

$$
 \frac{\sqrt\alpha\,H}{(F/N^3)^{1/4}}
 =\frac{\sqrt{\alpha'}\,H'}{(F'/(N')^3)^{1/4}}.
$$

The construction identifies the common value. Write $f=B/F$,
$u=1-f$, and

$$
 J(f)=\int_f^1(1-y^2)^{1/4}\,dy
     =I(1-f),\qquad I(u)=\int_0^u[v(2-v)]^{1/4}\,dv.
$$

Substituting $t=Fy$ into the two flux integrals gives

$$
 W(Ff)=\frac{4\alpha\sqrt\pi\,F^{3/2}}{N^{5/2}}J(f),\qquad
 \frac{Z(Ff)}{L}=\int_f^1\frac{dy}{\sqrt{4\alpha\sqrt\pi\,J(y)}}.
$$

In particular the dimensionless constants for the rise to neutrality
and the rise above neutrality are

$$
 h_+=\frac{1}{2\pi^{1/4}}\int_0^1\frac{dy}{\sqrt{J(y)}},\qquad
 h_-=\frac{1}{2\pi^{1/4}}\int_{-1}^0\frac{dy}{\sqrt{J(y)}}.
$$

Thus $H_{\mathrm{n}}=h_+L/\sqrt\alpha$ and $H=(h_+ + h_-)L/\sqrt\alpha$.
The fraction of the ascent above neutral is $h_-/(h_+ + h_-)$, independent
of all three positive parameters. [PlumeHeights.md](PlumeHeights.md)
evaluates these integrals with outward rounding and gives the example
$\alpha=1/8$.

## Comparison at a fixed height

For the same $F$ and $\alpha$, take the self-similar homogeneous model
of [PurePlume.lean](../../library/PhyslibExt/EarthScience/PurePlume.lean#L197-L224).
It assumes power laws for the positive radius and speed, the flux
definitions, the homogeneous balances and point-source limits. Its
volume flux, radius and speed are

$$
 P(z)=\frac{6}{5}\left(\frac{9}{10}\right)^{1/3}
       \pi^{2/3}\alpha^{4/3}F^{1/3}z^{5/3},\qquad
 R_0(z)=\frac{6}{5}\alpha z,\qquad w_0(z)=\frac{P(z)}{\pi R_0(z)^2}.
$$

Set $\eta=Q/P$, $\sigma=(M/Q)/w_0$ and $E=3N^2zP/(8F)$.
For every $0<z<H$, [Compare.lean](Compare.lean#L254-L385) proves

$$
 0<\sigma<\eta<1,\qquad R_0<\frac{Q}{\sqrt{\pi M}},
 \qquad \frac{B}{F}<\sigma^2.
$$

The [error estimates](Compare.lean#L409-L474) give

$$
 0<1-\eta<1-\sigma<1-\sigma^2<1-B/F<E,\qquad
 0<\frac{B}{F}-(1-E)<E^2 .
$$

For fixed $z,F,\alpha>0$, the height law places $z$ inside the ascent
for all sufficiently small $N>0$. The two ratios tend to one as
$N\downarrow0$, with a positive remainder of order at most $N^4$ in
the displayed buoyancy approximation. The [Lean limit theorem](Compare.lean#L478-L542)
requires a family of supplied branches at sufficiently small frequencies.
The analytic construction above supplies such a family. Convergence
of the speed ratio is pointwise in height. It cannot be uniform over
the entire ascent, since $\sigma$ tends to zero at each finite top.
