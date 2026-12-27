# Sharp stability for the normalized endpoint minimum

For each fixed $R>1$, the excess cost controls the signed transverse
error linearly and the two radial errors at square-root order. A second
feasible point, the reflection of the minimizer, determines the **best
global linear coefficient**. The minimum itself remains unique.

## Variables and statement

Use the definitions from `PhyslibExt.Mechanics.NormalizedTwoImpulse`.
Write

$$
a=1/R,\qquad B=\sqrt a,\qquad H=\sqrt{\frac{2}{1+a}},\qquad
r=1/H,\qquad \delta=y-H.
$$

For real $x,y$ the sole constraint is $w\ge 0$, where

$$
w=x^2+(1-a^2)y^2-2(1-a)=x^2+(1-a^2)(y^2-H^2).
$$

The two cost terms and their values at $(0,H)$ are

$$
p=\sqrt{x^2+(y-1)^2},\qquad q=\sqrt{w+(B-ay)^2},\qquad
p_0=H-1,\qquad q_0=B-aH.
$$

Here $H>1$ and $0<aH<B<1$, so both baseline terms are positive.
Set $\Delta=p+q-p_0-q_0$. Then

$$
\boxed{\Delta\ \ge\ (r+a)|\delta|}.
$$

Equality holds precisely at $(0,H)$ and $(0,-H)$. The latter has
$|\delta|=2H>0$ and forces optimality of the coefficient at every fixed
$R$. For example, $R=49$ gives $H=7/5$ and $r+a=36/49$. The reflected
point has excess $72/35$, exactly $(36/49)(14/5)$.

All statements concern the mathematical comparison of endpoint data.
They make no assertion about a trajectory between endpoints.

## Why the reflected point is decisive

Let $\lambda=H^2/4\in(1/4,1/2)$. Direct expansion using
$H^2(1+a)=2$ gives

$$
p^2-(H-ry)^2=(1-\lambda)x^2+\lambda w.
$$

For $\delta\le0$, feasibility now gives $p\ge H-ry=p_0-r\delta$,
while $q\ge B-ay=q_0-a\delta$. Equality of the sum forces the first
identity to have zero right-hand side, hence $x=w=0$ and $y=\pm H$.
Both choices attain equality.

For $\delta\ge0$, $p\ge y-1=p_0+\delta$. The second identity

$$
q^2-(q_0+\delta)^2=x^2+2K\delta,\qquad K=(1+a)(H-B)>0
$$

gives $q\ge q_0+\delta$. Consequently $\Delta\ge2\delta$, strictly
stronger than the global estimate if $\delta>0$. Here 2 is optimal
even though equality at a positive increment is impossible. Indeed,
$x=0$, $y=H+d$ is feasible for every $d>0$ and satisfies
$\Delta\le2d+K$ by squaring the upper bound $q\le q_0+d+K$.
Any proposed coefficient $c>2$ fails at $d=(K+1)/(c-2)$.

## Radial errors when the cost is nearly minimal

For $\Delta\le\varepsilon$, the following bounds hold simultaneously.

$$
\begin{aligned}
(1-\lambda)x^2+\lambda w+r^2\delta^2
  &\le \varepsilon(2p_0+\varepsilon),\\
w+a^2\delta^2
  &\le \varepsilon(2q_0+\varepsilon).
\end{aligned}
$$

To see this, for $u\ge b\ge0$ use the identity

$$
u^2-(b-z)^2+z^2=(u-b)^2+2b(u-b+z).
$$

The right side is at most $\varepsilon(2b+\varepsilon)$ if
$u-b\le\varepsilon$ and $u-b+z\le\varepsilon$. Apply this first with
$(u,b,z)=(p,p_0,r\delta)$ and then with $(q,q_0,a\delta)$.
The two branch estimates above give $p\ge p_0$, $q\ge q_0$,
$q-q_0\ge r\delta$ and $p-p_0\ge a\delta$, exactly what is required.
In particular $x^2\le 2\varepsilon(2p_0+\varepsilon)$ and
$w\le\varepsilon(2q_0+\varepsilon)$.

The exponent $1/2$ cannot be increased at fixed $R$. On $y=H$ one
has $w=x^2$ and

$$
\Delta\le\left(\frac1{2p_0}+\frac1{2q_0}\right)x^2=Cx^2.
$$

A local estimate $|x|\le D\Delta^\beta$ with $\beta>1/2$ would give
$1\le DC^\beta |x|^{2\beta-1}$ for arbitrarily small positive $x$.
The same argument applies to $\sqrt w$. This establishes the order
of radial control and leaves the best radial constants open.

## Verification

[Stability.lean](Stability.lean) proves the following in
`TwoImpulseStability` using the imported endpoint definitions.

| Result | Theorems |
| --- | --- |
| Weights and exact identity | `weight_bounds`, `weighted_identity` |
| Global bound, equality and largest coefficient | `stability`, `reflected`, `stability_eq_iff`, `sharp_coefficient` |
| Largest coefficient for $y\ge H$ | `right_bound`, `right_sharp_coefficient` |
| Joint and separate radial estimates | `near_minimum_radial`, `radial_errors` |
| Quadratic upper bound and failure of every positive linear radial lower bound | `radial_axis`, `no_linear_radial` |

The general exponent conclusion is the limiting argument above.
Run `python3 -IB stability.py` for an independent exact-arithmetic check.
The script selects rational $B$ and $1/H$ satisfying $2/H^2-B^2=1$.
It represents endpoints by $(x^2,y)$ and compares sums of two square
roots using rational arithmetic with sign checks before squaring.
It tests 2,460 feasible pairs across ten ratios, including both equality
points per ratio, points on the boundary and points close to it.
