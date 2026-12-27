# Which radius readings can one thermal produce?

[Observations.lean](Observations.lean) combines the [dimensional balances](Balance.md)
and [algebraic inverse](Inversion.md). Assume a known release time, zero
initial momentum and fixed positive shape, entrainment and inertia factors
$\mu,a,\gamma$. Let $p,q,r$ be the **fourth powers** of the radii at
$\Delta,2\Delta,3\Delta$, where $\Delta>0$. The last reading must be no
later than the first turn, so $3N\Delta/\sqrt\gamma\le\pi$.

## Exact readings

Put $d=q-p$ and $e=r-p$. A trajectory exists
[if and only if](Observations.lean#L21-L31)

$$
 p>0,\qquad d>0,\qquad 3d\le2e,\qquad 3e\le8d,\qquad d^2\le pr.
$$

Equality in the last condition [characterizes zero initial volume](Observations.lean#L42-L46).
For consistent readings define $s=e/d$, $z=(s+\sqrt{s^2+4})/2$,
$u=d/z$ and $\theta=\arccos((z-1)/2)$. The
[calibrated recovery](Observations.lean#L54-L72) is

$$
 R_i=(p-u)^{1/4},\qquad N=\frac{\sqrt\gamma}{\Delta}\theta,\qquad
 B=\frac{3\mu^2\gamma u}{2a\Delta^2\operatorname{sinc}^2(\theta/2)}.
$$

Here $\operatorname{sinc}(0)=1$, covering uniform fluid. The
[uniqueness theorem](Observations.lean#L76-L93) shows that any two such
solutions agree throughout their common model interval on radius,
momentum, total buoyancy and rise. The speeds agree at interior times.
The calibration matters. For example, without independent information on
$a$, the fourth-power profile determines the product $aB$ at fixed
$\mu,\gamma$.

## Independent measurement intervals

Convert each nonnegative radius interval to a fourth-power interval
$[L_j,H_j]$. Require $H_1>0$, $H_2>L_1$ and $H_3>\max(L_1,L_2)$.
Compute [the algebraic endpoints](Inversion.lean#L454-L465)
$z_-,z_+$ and reject reversed bounds. Set

$$
 F(z)=\frac{\sqrt\gamma}{\Delta}\arccos((z-1)/2).
$$

The [exact physical frequency interval](Observations.lean#L135-L147)
is $[F(z_+),F(z_-)]$. In particular the order reverses. Continuity of
$F$ gives a feasible $z$ for every intervening frequency. For each
such $z$, a [single trajectory](Observations.lean#L95-L123) meets all
three intervals. These bounds allow overlapping intervals and singletons.
Additional restrictions such as correlated measurement errors can shrink
the feasible set.

For a synthetic example set $\mu=a=\gamma=\Delta=1$, $p=1$, $q=3$ and
$4\le r\le19/3$. Then $r=1+2(z-1/z)$ runs from $4$ to $19/3$ as $z$
increases from $2$ to $3$. The frequency spans $[0,\pi/3]$. At $r=4$
the thermal starts with zero volume and the third reading is at the
turn. At $r=19/3$ the fluid is uniform and the initial fourth power is
$1/3$. This example illustrates the six general theorems in the joint
file.
