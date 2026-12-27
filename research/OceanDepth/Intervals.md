# When depth and wind are both uncertain

An observation gives a closed rectangle of possible depths and Ekman transports.
**Two linear inequalities per rectangle are sufficient and necessary** for the
existence of a consistent set of observations at common nonnegative coefficients.
This lets us bound each coefficient without searching over latent depths.

## The measurement model

Use the [four-term balance](../../library/PhyslibExt/EarthScience/PycnoclineVolumeBalance.lean#L77-L109)
and the conventions of [Identification.md](Identification.md). With fixed units,
let $x=(A,B,U)\ge0$ be common to a finite, nonempty collection of states. Set

$$
F_x(d)=A d^2+B d-U/d,\qquad
(d_i,W_i)\in[\ell_i,h_i]\times[L_i,H_i],\qquad \ell_i,L_i>0 .
$$

Each interval is closed and nonempty. The requirement is that **some** pair in
each rectangle satisfy $F_x(d_i)=W_i$. Choices are independent across states
and within a rectangle, in the sense that every combination is allowed.
There is no probability law or imposed ordering of the true depths. Shared
calibration constraints must be added separately.

The function $F_x$ is continuous and nondecreasing at positive depths since
$F_x'(d)=2Ad+B+U/d^2\ge0$. The attainable winds form the full interval
$[F_x(\ell_i),F_x(h_i)]$. Its intersection with $[L_i,H_i]$ is nonempty exactly when

$$
F_x(\ell_i)\le H_i,\qquad F_x(h_i)\ge L_i .
$$

This proves both directions, including single-point intervals. Positive winds
force at least one of $A,B$ to be positive. Thus $F_x$ increases strictly from
a nonpositive limit to infinity and attains every positive wind exactly once.
Write $q(d)=(d^3,d^2,-1)$. The two inequalities become

$$
H_i:\ q(\ell_i)\cdot x\le\ell_i H_i,\qquad
L_i:\ -q(h_i)\cdot x\le-h_i L_i .
$$

Each label names a wind endpoint. Together with $-x\le0$ these inequalities
define a closed convex polyhedron. If *every* wind in each interval must be
attainable, the conditions instead become
$F_x(\ell_i)\le L_i$ and $F_x(h_i)\ge H_i$.

### Exactly when the coefficients are bounded

Assume feasibility. The coefficient set is bounded **if and only if** the depth
intervals have no common point.

* If all contain $s$, add $t(1,1,s^3+s^2)$ to a feasible triple for any
  $t\ge0$. The increment in $F$ increases weakly with depth and vanishes at
  $s$. Both inequalities remain valid and every coefficient is unbounded above.
* Otherwise let $h_i=r$ be the least upper endpoint and $\ell_j=z$ the
  greatest lower endpoint, so $r<z$.
  Subtract the lower bound at $r$ from the upper bound at $z$ to obtain

$$
A(z^2-r^2)+B(z-r)+U(1/r-1/z)\le H_j-L_i .
$$

All three weights are positive, so each nonnegative coefficient is bounded.
Closedness then guarantees that all six coordinate extrema are attained.

### Sign and calibration limits

Nonnegative northern transport $Ad_i^2$ allows $A=0$ and rules out $A<0$ at
any positive depth. Strictly positive northern transport requires $A>0$.
Positive southern inflow $W_i-Bd_i$ is a separate
constraint, equivalent to $A d_i^3>U$. For a feasible $x$, the largest possible
depth in a rectangle is $\min(h_i,F_x^{-1}(H_i))$. Thus a strictly positive
southern inflow is attainable there exactly when **both** $A h_i^3>U$ and
$A H_i^3>B^3U$ hold, using the [southern sign test](Sensitivity.md).
This adds a nonlinear constraint. In particular, strict inflow implies
$B<H_i/\ell_i$, so the common-depth ray above need not preserve it.

The winds must be calibrated transports in the same units. For stress intervals
with an unknown common positive conversion $k$, keep $k$ as one variable,
replace $(L_i,H_i)$ by $(k\tau_i^-,k\tau_i^+)$ and impose the calibration bounds.
For example, at depths 1 and 2, equal stresses of 1 and a common $k\in[1,6]$
would require equal winds, impossible by strict monotonicity. Treating the two
wind intervals independently would admit $(1,1,1/2)$, with winds $3/2$ and $23/4$.
Without a scale anchor one can multiply $x$ and $k$ together by any positive
factor.

## Sharp bounds from three records

For three separated rectangles with $h_1<\ell_2$ and $h_2<\ell_3$, fit the
[exact inverse](Identification.md#exact-reconstruction) twice,

$$
x^+:\ (\ell_1,H_1),(h_2,L_2),(\ell_3,H_3),\qquad
x^-:\ (h_1,L_1),(\ell_2,H_2),(h_3,L_3).
$$

At any three increasing positive depths, the rows mapping winds to $A,B,U$
have signs $(+,-,+)$, $(-,+,-)$ and $(-,+,-)$. Indeed the determinant of the
matrix of $q$ rows is positive. For the two remaining depths $y<z$, deleting
columns $1,2,3$ in turn gives minors $z^2-y^2$, $z^3-y^3$ and $y^2z^2(y-z)$.
Apply the cofactor signs and multiply each column of the inverse by its
positive depth.

Now evaluate a feasible $F_x$ at the three depths used for $x^+$. Its winds
are bounded above, below and above by the three displayed endpoints.
The inverse signs give $A\le A^+$, $B\ge B^+$, $U\ge U^+$. Reversing the roles
gives the remaining bounds,

$$
 A^-\le A\le A^+,\qquad B^+\le B\le B^-,\qquad U^+\le U\le U^- .
$$

Each nonnegative endpoint fit realizes its three bounds simultaneously. If a
fit has a negative component, the surviving bounds may be loose. Optimize over
the original half-spaces to enforce all signs. This method also works when
depth intervals overlap.

### Synthetic SI example

Take the [synthetic data](Identification.md#an-si-example-and-reproducible-checks)
at depths $(200,250,400)$ m and winds $(2500000,5500000,16750000)$ m³/s.
The generating triple is $(100,5000,500000000)$. Use a wind radius of
10,000 m³/s and the stated depth radius at each observation. Each projected
interval below has exact attainable endpoints, displayed with outward rounding.

| Depth radius | $A$ (m/s) | $B$ (m²/s) | $U$ (m⁴/s) |
| ---: | ---: | ---: | ---: |
| 0.5 m | [92.708, 107.131] | [1793.10, 8292.50] | [421256054, 581358415] |
| 1 m | [86.982, 111.287] | [0, 10879.35] | [373245400, 645395305] |

Both rows satisfy $A_{\min}\ell_1^3>U_{\max}$, so every feasible observation
has positive southern inflow. The columns give marginal bounds. Arbitrary
combinations of their endpoints need not fit.

At 0.5 m both alternating fits are admissible. At 1 m the $x^+$ fit gives
$B\approx-580.33$. For example, adding rows $L_2,H_3$ and using $B\ge0$ gives

$$
 A\le\frac{399\cdot16760000-251\cdot5490000}{399^3-251^3}
 =\frac{1327312500}{11926987}.
$$

Set $A$ equal to this fraction, $B=0$ and $U=251^3 A-251\cdot5490000$.
This triple satisfies every row and attains the bound.

**Ambiguity.** Use depth radii $(1,1,4)$ m with the same wind intervals.
The generating triple fits at the central depths. The alternative
$(91,8050,550000000)$ fits at $(200,250,404)$ m. Its third wind is
$1691090456/101$ m³/s at 404 m but only 16,405,000 m³/s at 400 m, outside
the interval. Both choices have positive southern inflow.

**Infeasibility.** In fixed illustrative units take depths $(1,2,3)$, winds
$(1,6,15)$ and radius $1/100$ in both coordinates. Although the winds increase,
the $x^-$ bound gives $B\le-3452399/5205417$. Combining the supporting rows
with $-B\le0$ certifies a contradiction.

## What changes in the sampling problem?

### Widths at specified synthetic observations

Keep the SI generating triple and wind radius. For each integer $201\le m\le399$,
use nominal depths $(200,m,400)$ m and center the wind intervals at the
generating winds there. Minimize each feasible coordinate width, maximum minus
minimum, over these **199** designs subject to nonnegativity alone.

| Allowed true depths | Best $m$ for $A$ | Best $m$ for $B$ | Best $m$ for $U$ |
| --- | ---: | ---: | ---: |
| Exact nominal depths | 294 | 294 | 294 |
| Full intervals of radius 0.5 m | 286 | 286 | 286 |
| Same intervals intersected with [200,400] m | 286 | 287 | 287 |

All nine minima are unique. In the last row the two smallest $A$ widths differ
by about $0.00000816$ m/s, so ranking rounded values could obscure the result.
These widths are conditional on the stated synthetic observations. The wind
centers change with each design.

### Worst-case errors with unrestricted scale

The [absolute minimax bounds for exact depths](Sampling.md) rely on knowing
the sampled depths. Suppose instead that any reported $z\in[a,c]$, $0<a<c$,
admits every true depth within a fixed radius $\rho>0$, clipped to $[a,c]$.
With no upper bound on coefficient scale or reported winds, the worst-case
absolute error for each coefficient is infinite, even for exact wind readings.

Choose $0<s<1$ close enough to one that $a/s<c$, $a/s-a\le\rho$ and
$(1-s)c\le\rho$. Map the reported interval affinely onto $[a/s,c]$ by

$$
 d(z)=a/s+(c-a/s)\frac{z-a}{c-a}.
$$

Both $d=d(z)$ and $sd$ increase strictly with $z$ and lie in $[a,c]$. Each also
lies within the depth tolerance because
$d-z=(a/s-a)(c-z)/(c-a)$ and $z-sd=(1-s)c(z-a)/(c-a)$.
Take $x>0$ with $Aa^3>U$ and set

$$
 x_s=(A/s^2,B/s,sU),\qquad F_{x_s}(sd)=F_x(d).
$$

The eddy return and northern transport also agree, and both southern residuals
are positive. This constructs the same wind response for every reported depth,
including the endpoints, under two distinct triples. It works even for adaptive
queries. Multiplying both triples and their common wind readings by $t>0$ leaves
the data indistinguishable. For each coordinate, any deterministic estimator
must err by at least half the gap in one of the two cases. All three gaps grow
linearly in $t$. The readings vary with $t$, consistent with boundedness at
fixed separated records. Exactly known depth anchors or extra restrictions
on the measurement errors can invalidate this construction.

## Verification

[Boxes.lean](Boxes.lean) covers the endpoint equivalence, common-depth ray,
separated-pair bound and rescaling identity. The sampling argument here is
analytic. The rational certificates below cover the finite examples.

Run `python3 -IB intervals.py`. The [script](intervals.py) uses standard-library
fractions. For each maximum of $v\cdot x$ it checks a feasible point and
nonnegative weights on inequality rows whose normals sum with those weights
to $v$. The weighted right sides equal the attained objective, proving optimality.
Minima use the negative coordinate vector. The script prints all twelve SI
certificates and the infeasibility weights, verifies all $3\times199\times6=3582$
design certificates, and reports each exact gap to second place.
