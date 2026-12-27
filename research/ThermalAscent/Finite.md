# Speed peaks for a thermal released from rest at finite radius

With the same inertia convention, stable stratification makes the thermal
reach a **lower peak speed earlier** than in uniform fluid. The speed at
every common positive time during ascent is lower too. The distinction
between these comparisons matters if the two models use different inertia
conventions. The instantaneous speeds can cross even when the stratified
peak is lower.

## Model and units

The ATLAS [stratified height law](../../library/PhyslibExt/EarthScience/SphericalThermal.lean#L144-L165)
starts at zero scaled volume and uses the thermal's own mass. The
[uniform speed law](../../library/PhyslibExt/EarthScience/ThermalSpeed.lean#L114-L139)
assumes vanishing volume and momentum at a virtual origin and includes
half the displaced mass as added inertia. Here we vary the release radius
and inertia explicitly. These are model calculations for an entraining
parcel in a still fluid. No observations enter the comparison.

Let $R$ be the radius, $Z$ the rise above release, $w$ the upward speed,
$V=\mu R^3$ the volume, $P=Vw$ and $H$ the volume integral of the buoyancy
acceleration. With constant shape $\mu>0$, entrainment $a>0$, effective
inertia $\gamma>0$ and ambient buoyancy frequency $N\ge0$, take

$$
 V'=aR^2w,\qquad \gamma P'=H,\qquad H'=-N^2P,\qquad Z'=w.
$$

Assume continuous $R,P,H,Z$, the balances in the interior, positive
radius and initial values $R_i>0$, $P=Z=0$, $H=B>0$. At the endpoints
use the continuous extension $w=P/V$ for speeds. Length and time
have units m and s. Both $P$ and $B$ contain the volume factor, with
units $\mathrm{m^4/s}$ and $\mathrm{m^4/s^2}$ respectively. The constants
$\mu,a,\gamma$ are dimensionless. With $\alpha=a/(3\mu)$ we obtain

$$
 R'=\alpha w,\qquad Z=(R-R_i)/\alpha,\qquad (R^4)'=4\alpha P/\mu.
$$

A sphere has $\mu=4\pi/3$. Its inward entrainment speed is $\alpha w$
during ascent. We stop the stratified model at the first return to zero
speed, before any change in the entrainment law for descent.

## Two profiles on one time scale

Write $\gamma_S$ and $\gamma_U$ for stratified and uniform inertia.
Keep $R_i,\mu,a,B$ the same. Use the stratified $N>0$ to set common
units for both solutions.

$$
 \omega=N/\sqrt{\gamma_S},\qquad \tau=\omega t,\qquad
 r_0^4=\frac{4\alpha B}{\mu N^2},
$$

$$
 s=\frac{\omega r_0}{4\alpha},\qquad
 \delta=\frac{R_i^4}{r_0^4},\qquad\kappa=\frac{\gamma_U}{\gamma_S}.
$$

Denote $D=1-\cos\tau$ and $A=\tau^2/2$. The oscillator gives
$P_S=B\sin\tau/(\gamma_S\omega)$ and $H_S=B\cos\tau$ on $[0,\pi]$
in scaled time. The uniform balances give $P_U=Bt/\gamma_U$ and
$H_U=B$ for all $t\ge0$. Integrating the radius equation gives

$$
 \frac{R_S^4}{r_0^4}=\delta+D,\qquad
 \frac{w_S}{s}=\frac{\sin\tau}{(\delta+D)^{3/4}},
$$

$$
 \frac{R_U^4}{r_0^4}=\delta+\frac A\kappa,\qquad
 \frac{w_U}{s}=\frac{\tau/\kappa}{(\delta+A/\kappa)^{3/4}} .
$$

In particular $R_U^4=R_i^4+2\alpha Bt^2/(\mu\gamma_U)$, independent of
the comparison frequency. At release each speed vanishes linearly with
slope $B/(\mu\gamma R_i^3)$ using its own $\gamma$. The stratified speed
also vanishes at the end, with $w_S/s\sim(\pi-\tau)/(\delta+2)^{3/4}$.

## The two maxima

The derivative of $w_S/s$ with respect to $\tau$ has the sign of
$4(1+\delta)c-c^2-3$, where $c=\cos\tau$. This polynomial increases
strictly on $[-1,1]$ and changes sign between $0$ and $1$. Thus the
unique maximum occurs before buoyancy vanishes, at

$$
 c_*=\frac{3}{2(1+\delta)+\sqrt{4(1+\delta)^2-3}},\qquad
 \tau_*=\arccos c_*<\frac\pi2,\qquad
 4\delta c_*=(1-c_*)(3-c_*).
$$

In particular $c_*$ decreases strictly from $1$ to $0$ as $\delta$
grows from zero to infinity. At the maximum,
$\delta+1-c_*=3(1-c_*^2)/(4c_*)$. The derivative of the uniform profile
has the sign of $\delta-\tau^2/(4\kappa)$. Its peak phase is
$2\sqrt{\kappa\delta}$, which can exceed the end of stratified ascent.
The stratified peak time is $t_{S,*}=\tau_*/\omega$. The physical
uniform peak time and speed are

$$
 t_{U,*}=R_i^2\sqrt{\frac{\mu\gamma_U}{\alpha B}},\qquad
 w_{U,*}=\frac{1}{3^{3/4} R_i}\sqrt{\frac{B}{\mu\gamma_U\alpha}} .
$$

Substitution at the two separate maxima gives

$$
 \frac{R_S(t_{S,*})^4}{R_i^4}=\frac{3(1+c_*)}{3-c_*},\qquad
 \left(\frac{w_{S,*}}{w_{U,*}}\right)^4
 =\kappa^2 h(c_*),\qquad h(c)=\frac{c^2(3-c)}{1+c}.
$$

For matched inertia $\kappa=1$, the peak speed ratio decreases strictly
from one to zero since $h'(c)=2c(3-c^2)/(1+c)^2>0$ on $(0,1)$.
The peak time ratio decreases strictly as well. Its square is

$$
 \frac1\kappa\,\frac{\tau_*^2\cos\tau_*}
 {(1-\cos\tau_*)(3-\cos\tau_*)}.
$$

For $0<x<\pi/2$ put $c=\cos x$. The logarithmic derivative of this
expression in $x=\tau_*$ is
$2/x-(1+c)/\sin x-3\sin x/[c(3-c)]$. Since $x>\sin x$, the first
two terms sum to less than $\sin x/(1+c)$, strictly smaller than the
last term's magnitude. The ratio therefore falls from $1/\sqrt\kappa$
to zero. At matched inertia the stratified maximum occurs strictly earlier.

### How close to the peak must a fast sample be?

The speed deficit bounds the distance to the peak in the cosine coordinate.
For the entire ascent,

$$
 1-\left(\frac{w_S}{w_{S,*}}\right)^4
 \ \ge\ \frac{(\cos\tau-c_*)^2}{(1+c_*)^2}.
$$

The coefficient is sharp since equality holds at $\tau=\pi$ as well as at
the peak. For example, a sample at 99% of peak speed must have
$|\cos\tau-c_*|\le (1+c_*)\sqrt{1-0.99^4}$.

To prove this, put $x=1-\cos\tau$, $b=1-c_*$ and
$M=b^2(2-b)^2/(\delta+b)^3$. The gap
$G(x)=M(\delta+x)^3-x^2(2-x)^2$ vanishes to second order at $b$
by the peak equation. The quotient $G(x)/(x-b)^2$ extends to a
quadratic with leading coefficient $-1$. Its endpoint values are
$M\delta^3/b^2$ and $M(\delta+2)^3/(2-b)^2$. Since $0<b<1$, both
are at least the corresponding values of the convex function
$M(\delta+x)^3/(2-b)^2$. The concave quadratic therefore lies above
this function on $[0,2]$, strictly in the interior. Multiplication by
$(x-b)^2$ and division by $M(\delta+x)^3$ give the bound.

For the uniform solution write $u=A/\kappa\ge0$. Factoring the gap gives

$$
 1-\left(\frac{w_U}{w_{U,*}}\right)^4
 =\frac{(u-2\delta)^2(4u+\delta)}{4(\delta+u)^3}
 \ \ge\ \frac{(u-2\delta)^2}{4(\delta+u)^2}.
$$

Here the coefficient is sharp at release.

### Limiting releases

For $\delta$ small, $q=1-c_*$ satisfies $4\delta(1-q)=q(2+q)$,
so $q=2\delta-6\delta^2+O(\delta^3)$. Expanding the cosine and $h$ gives

$$
 \frac{\tau_*}{2\sqrt\delta}=1-\frac43\delta+O(\delta^2),\qquad
 h(c_*)^{1/4}=1-\frac12\delta+O(\delta^2).
$$

As $\delta$ grows, $c_*=3/(4\delta)+O(\delta^{-2})$. Thus
$\tau_*=\pi/2-3/(4\delta)+O(\delta^{-2})$ and
$h(c_*)^{1/4}\sim 3^{3/4}/(2\sqrt\delta)$.
At fixed $N$ and fixed coefficients, shrinking $R_i$ sends the peak
time to zero and the speed to infinity. Weakening $N$ at fixed $R_i$
instead recovers the finite uniform peak with inertia $\gamma_S$.

### Rise after neutral buoyancy

The maximum rise divided by the rise at $H_S=0$ is
$F_\delta(2)/F_\delta(1)$ for $F_\delta(x)=(\delta+x)^{1/4}-\delta^{1/4}$.
The ratio increases strictly from $2^{1/4}$ to $2$. In fact, subtracting
one gives the integral of $(\delta+x)^{-3/4}$ over $[1,2]$ divided by
its integral over $[0,1]$. Each integral's logarithmic derivative in
$\delta$ is a weighted average of $-3/[4(\delta+x)]$, strictly higher
on the later interval. The endpoint limits follow directly by continuity
and by scaling the integrands by $\delta^{3/4}$.

## Comparing speeds at the same time

For $0<\tau<\pi$ the instantaneous ratio is

$$
 L_\delta(\tau)=\kappa\frac{\sin\tau}{\tau}
 \left(\frac{\delta+A/\kappa}{\delta+D}\right)^{3/4}.
$$

For $\kappa\ge1$ its logarithmic derivative satisfies

$$
 (\log L_\delta)'=\cot\tau-\frac1\tau+
 \frac34\left(\frac{\tau}{\kappa\delta+A}
          -\frac{\sin\tau}{\delta+D}\right)<-\frac{\tau}{12}.
$$

Indeed, $\sin\tau-\tau\cos\tau-\tau^2\sin\tau/3$ starts at zero and
has positive derivative $\tau(\sin\tau-\tau\cos\tau)/3$. Thus the first
two terms sum to less than $-\tau/3$. Since $D<A$, the parenthesis is
smaller than $(\tau-\sin\tau)/A<\tau/3$, using
$1-\cos x<x^2/2$ and integration. This proves strict decrease.
At matched inertia, $L_\delta(0^+)=1$ and even
$L_\delta(\tau)<\exp(-\tau^2/24)$.

For $0<\kappa<1$ the instantaneous ratio is at most $\kappa^{1/4}$
times its matched-inertia value since $\kappa\delta+A<\delta+A$.
Thus it also stays below one.

For $\kappa>1$, $L_\delta$ decreases from $\kappa$ to zero and passes
through one exactly once. The crossing phase grows strictly with
$\delta$. To see this let $T$ solve $\sin T/T=1/\kappa$ on $(0,\pi)$.
The sinc function decreases there since $\sin x-x\cos x>0$.
For $0<\tau\le T$,

$$
 D/A=\operatorname{sinc}^2(\tau/2)>\operatorname{sinc}(\tau)\ge1/\kappa,
 \qquad\operatorname{sinc}(x)=\sin x/x .
$$

The strict inequality uses $\sin u>u\cos u$ at $u=\tau/2$. Hence
$L_\delta(T)<1$ for every finite $\delta$, and $L_\delta$ increases
strictly with $\delta$ throughout $(0,T]$. This proves the crossing order.
By continuity and strict decrease in phase, the limiting crossings are the
root for $\delta=0$ and $T$ as $\delta$ tends to infinity.

The order of release limits matters. At fixed positive phase, letting
$\delta$ tend to zero gives
$\kappa^{1/4}\cos(\tau/2)/\sqrt{\operatorname{sinc}(\tau/2)}$.
This tends to $\kappa^{1/4}$ at release. Taking the time limit first
at positive radius gives $\kappa$. More generally if
$\tau\downarrow0$ and $\delta/A\to\lambda\ge0$, then

$$
 L_\delta\longrightarrow\kappa
 \left(\frac{\lambda+1/\kappa}{\lambda+1}\right)^{3/4}.
$$

## The two ATLAS inertia conventions

Set $\gamma_S=1$ and $\gamma_U=3/2$ while retaining the finite release.
The peak speeds agree at exactly one release parameter $\delta_c$.
Solving $h(c_*)=4/9$ gives
$0.565640014997<\delta_c<0.565640014998$. The stratified peak is higher
for $\delta<\delta_c$ and lower for $\delta>\delta_c$.
The instantaneous speeds cross in every case.

| Release parameter | Fourth power of peak speed ratio | Phase of equal instantaneous speeds |
| --- | ---: | ---: |
| $\delta=2/5$ | $243/200$ | $(1.265984002323,1.265984002324)$ |
| $\delta=5/8$ | $15/16$ | $(1.312869614456,1.312869614457)$ |

For comparison, the crossing phase tends to a value in
$(0.963633044576,0.963633044577)$ at zero radius and in
$(1.495781568222,1.495781568223)$ at large $\delta$.

## Verification

[Comparison.lean](Comparison.lean) starts from the two speed profiles.
It defines `ratio` as $L_\delta^4$ with the continuous extension at
release. The uniform fourth power in `ratio_formula` is written as
$\tau^4/[\kappa(\kappa\delta+A)^3]$, equal to
$(\tau/\kappa)^4/(\delta+A/\kappa)^3$. The extension gives $\kappa^4$
for positive radius and $\kappa$ at zero volume.

The formal comparison proves the logarithmic rate bound, strict decrease
when $\kappa\ge1$, the exponential upper bound, strict suppression for
matched inertia, absence of a crossing for $0<\kappa\le1$, and uniqueness
and ordering of crossings for $\kappa>1$. These results include $\delta=0$.
The rise ratio after neutral buoyancy, asymptotic expansions and decimal
enclosures are outside this Lean file.

Run `python3 -IB finite.py`. The [replay script](finite.py) checks 5,103
physical peak comparisons and seven pairs of polynomial gap certificates
using exact rational arithmetic. It encloses each crossing by 56 bisections,
bounding cosine and sinc by consecutive alternating sums at rational phases
and rounding outwards.

A separate numerical check takes 1,024 fourth-order Runge–Kutta steps on
the original dimensional equations for each of 240 synthetic trajectories.
It compares speed, radius and height at the predicted maxima, at neutral
buoyancy and at the first stratified stop. The floating-point tolerance for
a quantity with predicted SI value $y$ is $10^{-8}\max(1,|y|)$. The
continuous comparisons and limits use the analytical arguments above.
