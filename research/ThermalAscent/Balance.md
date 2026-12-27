# From the volume budget to the ascent trajectory

The launch radius changes the leading behavior of the speed. At positive
radius the initial acceleration is finite. In the zero-volume model the
speed diverges as the inverse square root of time. Both conclusions
follow from the same differential equations with the same four
continuous state variables.

## State and assumptions

The [stratified ATLAS law](../../library/PhyslibExt/EarthScience/SphericalThermal.lean#L144-L165)
uses dimensionless variables and a zero-volume launch. The
[uniform ATLAS law](../../library/PhyslibExt/EarthScience/ThermalSpeed.lean#L114-L135)
uses dimensional variables, an added half mass and limits at a virtual
origin. Here we study dimensional balances with a common inertia
parameter $\gamma$. The two inertia conventions correspond to
$\gamma=1$ and $\gamma=3/2$, respectively.

In [`Balances`](Balance.lean#L33-L54), the radius $R$, momentum per unit
reference density $P$, integrated buoyancy $H$ and rise $Z$ are continuous
on $[0,T]$, where $T>0$. At release their values are $(R_i,0,B,0)$,
with $R_i\ge0$ and $B>0$. The shape factor $\mu$, entrainment coefficient
$a$ and effective inertia $\gamma$ are positive constants. We take a
constant buoyancy frequency $N\ge0$. For $0<t<T$ we require $R>0$ and

$$
 V=\mu R^3,\qquad V'=aR^2w,\qquad P=Vw,\qquad
 P'=H/\gamma,\qquad H'=-N^2P,\qquad Z'=w.
$$

There is no prescribed endpoint value for $w$. No separate derivative of
$R$ is assumed. The derivative of $r\mapsto\mu r^3$ is positive at each
interior radius. Inverting this differential gives the first identity in

$$
 R'=\frac{a}{3\mu}w,\qquad
 Z=\frac{3\mu}{a}(R-R_i),\qquad
 (R^4)'=\frac{4a}{3\mu^2}P,\qquad
 N^2(R^4-R_i^4)=\frac{4a}{3\mu^2}(B-H).
$$

The [first four theorems](Balance.lean#L70-L123) prove these identities.
The integrated identities hold throughout the closed interval by the
mean value theorem. The last one gives $H=B$ when $N=0$.

## Two explicit solutions

For $N>0$ let $\omega=N/\sqrt\gamma$ and restrict ascent to
$\omega T\le\pi$. The squared distance between $(\gamma\omega P,H)$ and
$(B\sin(\omega t),B\cos(\omega t))$ has zero derivative and starts at
zero. The [oscillator and integrated solution](Balance.lean#L130-L186)
give

$$
 P=\frac{B\sin(\omega t)}{\gamma\omega},\qquad
 H=B\cos(\omega t),\qquad
 R^4=R_i^4+\frac{4aB}{3\mu^2N^2}(1-\cos(\omega t)).
$$

The [uniform solution](Balance.lean#L190-L221) applies on every finite
$[0,T]$ with $N=0$. Integrating $P'=B/\gamma$ and the fourth-power rate
gives

$$
 P=Bt/\gamma,\qquad H=B,\qquad
 R^4=R_i^4+\frac{2aB}{3\mu^2\gamma}t^2.
$$

[`Existence.lean`](Existence.lean#L32-L147) constructs the fields in both
cases. If $Q$ is the prescribed fourth-power profile, take
$R=\sqrt{\sqrt Q}$, $Z=3\mu(R-R_i)/a$ and $w=P/(\mu R^3)$ in the interior.
There $Q>0$, so the inverse differential of $r\mapsto r^4$ verifies the
volume budget. At zero initial volume the formal quotient has a
placeholder value at release. None of the derivative equations depend on
that value.

[`unique_state`](Existence.lean#L149-L179) proves uniqueness of $R,P,H,Z$
on the closed interval and $w$ on the open interval for given coefficients
and launch data. Positivity in the interior and continuity force the
nonnegative branch of the fourth root even at the endpoints.
[`ascent`](Balance.lean#L229-L243) proves strict increase of $Z$ through
the first stratified half cycle. The model does not describe entrainment
during descent.

## One formula for radius observations

Set $K=2aB/(3\mu^2\gamma)$ and define $\operatorname{sinc}x=\sin(x)/x$
for $x\ne0$, with $\operatorname{sinc}0=1$.
[`response`](Existence.lean#L188-L219) proves, including $N=0$ and $t=0$,

$$
 P=\frac{Bt}{\gamma}\operatorname{sinc}(\omega t),\qquad
 R^4=R_i^4+Kt^2\operatorname{sinc}^2(\omega t/2).
$$

## Realizing three measurements

Take samples at $\Delta,2\Delta,3\Delta$ after a known release, with
$\Delta>0$, $3\Delta\le T$ and $3\omega\Delta\le\pi$. Set
$I=R_i^4$, $\theta=\omega\Delta$ and

$$
 u=K\Delta^2\operatorname{sinc}^2(\theta/2),\qquad
 z=1+2\cos\theta.
$$

[`three_samples`](Sampling.lean#L72-L99) proves $I\ge0$, $u>0$,
$2\le z\le3$ and

$$
 (R(\Delta)^4,R(2\Delta)^4,R(3\Delta)^4)=
 (I+u,\ I+(z+1)u,\ I+z^2u).
$$

For fixed positive $\mu,a,\gamma,\Delta$ the
[calibration formulas](Sampling.lean#L103-L127) recover

$$
 \theta=\arccos((z-1)/2),\qquad R_i=I^{1/4},\qquad
 N=\frac{\sqrt{\gamma}\,\theta}{\Delta},\qquad
 B=\frac{3\mu^2\gamma u}{2a\Delta^2\operatorname{sinc}^2(\theta/2)}.
$$

Conversely, [`realize`](Sampling.lean#L131-L183) constructs a trajectory
for every such parameter triple, including $z=3$ for uniform fluid and
$z=2$ when the last reading coincides with the turning point.
[`measured_iff`](Sampling.lean#L185-L202) characterizes the possible
fourth-power observations by exactly the algebraic model used in
[Inversion.md](Inversion.md).

## Endpoint speeds

For $R_i>0$, [`launch`](Balance.lean#L285-L291) gives
$w\to0$ and $w/t\to B/(\gamma\mu R_i^3)$ as $t\downarrow0$. For
$\omega T=\pi$ and any $R_i\ge0$,
[`turnover`](Balance.lean#L295-L320) gives $P(T)=0$, $H(T)=-B$,
$w\to0$ and $w/(T-t)\to B/(\gamma\mu R(T)^3)$ as $t\uparrow T$.
The one-sided slopes follow by extending $P'=H/\gamma$ to the endpoint
and dividing by the nonzero volume.

At $R_i=0$, the [zero-volume limits](Existence.lean#L226-L311) for either
fluid are

$$
 \frac Pt\longrightarrow \frac B\gamma,\qquad
 \frac R{\sqrt t}\longrightarrow K^{1/4},\qquad
 \sqrt t\,w\longrightarrow C=\frac{B}{\gamma\mu K^{3/4}},\qquad
 t^2w^4\longrightarrow C^4=\frac{27\mu^2 B}{8\gamma a^3}.
$$

In particular $w\to+\infty$. The leading coefficient is independent of
$N$ at fixed $\gamma$. With $\gamma=3/2$ its fourth power becomes
$9\mu^2B/(4a^3)$, as in the uniform ATLAS law.

Check [Balance.lean](Balance.lean), [Existence.lean](Existence.lean) and
[Sampling.lean](Sampling.lean) in that order. Together the three files
contain 23 public theorems on the forward solutions, endpoint laws and
sampling. The separate inverse analysis treats data consistency and
uncertainty bounds.
