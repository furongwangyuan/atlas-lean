# Sharp launch and amplitude bounds from three readings

Two boundary records suffice to calculate the exact marginal ranges of the
initial radius, first increment, frequency and amplitude. Sometimes a
boundary record is only a limit. On the side of small amplitudes, this
happens exactly when all three observation intervals share a point.

## Assumptions

Use the [three-reading model](Inversion.md) with known release time and
sample spacing $\Delta>0$. The data are independent closed intervals
$[L_i,H_i]$ for the fourth powers of three radii at times $i\Delta$,
$i=1,2,3$. For nonnegative radius intervals, raise both ends to the fourth
power before projecting. Define

$$
 a_1=1,\quad a_2=z+1,\quad a_3=z^2,\qquad
 L_i\le I+a_i u\le H_i,\quad I\ge0,\quad u>0,\quad 2\le z\le3.
$$

Here $I=R_{\rm init}^4$ uses the launch radius, $u$ is the increase in
the fourth power at the first sample, and $z=1+2\cos\theta$ with
$\theta=\omega\Delta\in[0,\pi/3]$. With $K$ the coefficient in
$R(t)^4=I+Kt^2\operatorname{sinc}^2(\omega t/2)$, put

$$
 A=K\Delta^2=uW(z),\qquad
 W(z)=\begin{cases}
 \displaystyle\frac{\arccos^2((z-1)/2)}{3-z},&2\le z<3,\\
 1,&z=3.
 \end{cases}
$$

First calculate the feasible interval $[x,y]$ for $z$ using the
[interval test](Inversion.md) or [its formal proof](Inversion.lean).
If the test fails, no model fits. Otherwise define $H_*=\min_i H_i$.
Feasibility implies every $H_i>0$ and $H_j>L_i$ for each $i<j$ because
the readings strictly increase.

## Four functions at a fixed transformed frequency

For each $i<j$ write $g_{ij}=a_j-a_i$ and $t_{ij}=a_i/g_{ij}$. Define

$$
 \begin{aligned}
 u_-(z)&=\max\left(0,\max_{i<j}\frac{L_j-H_i}{g_{ij}}\right),\\
 u_+(z)&=\min\left(\min_i\frac{H_i}{a_i},
                    \min_{i<j}\frac{H_j-L_i}{g_{ij}}\right),\\
 I_-(z)&=\max\left(0,\max_{i<j}(L_i-t_{ij}(H_j-L_i))\right),\\
 I_+(z)&=\min\left(H_*,\min_{i<j}(H_i-t_{ij}(L_j-H_i))\right).
 \end{aligned}
$$

At any feasible $z$ these give the extrema of the closed polygon obtained
by allowing $u=0$. The original strict model removes every point with
$u=0$. A fixed-$z$ feasible point has $u>0$, so every excluded point is
approached by segments from such a point.

To derive the first two formulas at fixed $u$, take the intersection

$$
 \max(0,\max_i(L_i-a_i u))\le I\le\min_i(H_i-a_i u).
$$

Comparing each lower bound against each upper bound gives exactly
$u_-\le u\le u_+$ for $u\ge0$. Conversely at fixed $I\ge0$ compare
the bounds on the increment,

$$
 \max(0,\max_i((L_i-I)/a_i))\le u\le\min_i((H_i-I)/a_i).
$$

Multiplying by the positive coefficients gives precisely
$I_-\le I\le I_+$. These comparisons also explain the pairing of extrema.
Both boundaries in the first display decrease strictly as $u$ increases,
except where the lower boundary is clipped to zero. Thus $(I_-,u_+)$
and $(I_+,u_-)$ are both feasible in the closed polygon.

## Global projection and attainment

Each $g_{ij}$ is positive and increasing. The numerators in the upper
bounds for $u$ are positive and negative lower bounds are redundant.
Both $u_-$ and $u_+$ therefore decrease weakly with $z$.
Every ratio $a_j/a_i$ increases, including
$z^2/(z+1)=z-1+1/(z+1)$. Hence $t_{ij}=1/(a_j/a_i-1)$ decreases.
Since $H_j-L_i>0$, $I_-$ increases weakly. Terms with $L_j\le H_i$
are redundant in $I_+$ and the remaining terms increase, so $I_+$
also increases weakly.

Finally $W(z)=1/\operatorname{sinc}^2(\theta/2)$ decreases strictly as
$z$ increases. Indeed $\sin b-b\cos b$ has derivative $b\sin b>0$ on
$0<b\le\pi/6$ and vanishes at zero. Thus $\sin b/b$ decreases there.
This proves that the following two records give all the indicated bounds.

| Quantity | Left record at $z=x$ | Right record at $z=y$ |
| --- | ---: | ---: |
| Initial fourth power | Minimum $I_-(x)$ | Supremum $I_+(y)$ |
| First increment | Maximum $u_+(x)$ | Infimum $u_-(y)$ |
| Scaled amplitude | Maximum $u_+(x)W(x)$ | Infimum $u_-(y)W(y)$ |
| Frequency | Maximum $\arccos((x-1)/2)/\Delta$ | Minimum $\arccos((y-1)/2)/\Delta$ |

Both frequency endpoints are attained. The left record is always
admissible. The right record is admissible if $u_-(y)>0$. When
$u_-(y)=0$, the first three entries of the right column are excluded.
In that case they are $H_*,0,0$. Every allowed record has $I<H_*$
and both $u$ and $A$ strictly positive.

In fact $u_-(y)=0$ iff the three intervals intersect. The lower formula
tests $L_j\le H_i$ for all $i<j$. The reverse comparisons hold by strict
increase of the observed quantities and the diagonal ones by ordered
endpoints. Together they say $\max L_i\le H_*$. In this case every
$z\in[2,3]$ is feasible, since $u_-=0$ and $u_+>0$ everywhere.
For fixed $z$ choose $u\downarrow0$ with $u\le u_+(z)$ and
$I=\min_i(H_i-a_i u)$. This approaches $(H_*,0)$.

### No gaps inside the marginal ranges

In observation coordinates $(p,q,r)$ let $d=q-p$ and $e=r-p$.
Besides linear inequalities, the [consistency test](Inversion.md)
requires only

$$
 \sqrt{e^2+4d^2}\le 2p+e.
$$

This is a convex constraint by the triangle inequality. Intersecting with
the box preserves convexity, and the reconstruction is continuous because
$d>0$. Every scalar quantity above takes all intermediate values along
segments of admissible data. The ranges are marginal. Arbitrarily combining
a launch value, an increment and a frequency from their separate intervals
can violate the measurement constraints.

### Requiring a positive launch radius

If the prior is $I>0$, a strict version of the same convex constraint
applies. No record survives when $I_+(y)=0$. Otherwise each admissible
record with $I=0$ is a limit of positive-launch records, by interpolating
its **observations** with those of a positive-launch record. Thus the
numerical infima and suprema stay the same, and the right column retains
its attainment rules.

The first three entries of the left column are now attained iff $I_-(x)>0$.
To prove the nontrivial direction let $U=u_+(x)$ and suppose $I_-(x)=0$.
The pair $(0,U)$ satisfies all the bounds. Some $a_j(x)U$ must equal
$H_j$, since otherwise increasing $U$ a little at $I=0$ would still
satisfy them. For all $z\ge x$, $a_j(z)\ge a_j(x)$. Consequently no
positive $I$ allows $u=U$ anywhere. The amplitude upper bound is then
also excluded. The maximum frequency has its own test and is attained
iff $I_+(x)>0$. The minimum frequency remains attainable.

## Physical units and numerical evaluation

Take fourth roots of the $I$ bounds for the launch radius. With fixed
positive shape $\mu$, inertia $\gamma$ and radial growth per rise
$\alpha$, apply $N=\sqrt\gamma\,\omega$ and
$B=\mu\gamma A/(2\alpha\Delta^2)$ to the corresponding frequency and
amplitude bounds. These transformations preserve which endpoints are
open. If $\alpha$ is inferred from noisy heights, or the inertia convention
changes with the branch, these calibrations require a separate joint model.

Near uniform fluid the quotient in $W$ can lose precision. Use
$\theta=2\arcsin(\sqrt{3-z}/2)$ and the positive series for
$F(3-z)=W(z)$ in [the inversion note](Inversion.md). The script uses
exact rational and quadratic arithmetic up to this last function.
It returns the algebraic factors $z,u$ specifying each amplitude and
can enclose the product to increasing precision with rational series
coefficients and a certified remainder. This also avoids deciding a
strict endpoint from a rounded decimal.

## Two examples

For fourth-power boxes $[1,2],[2,4],[7,9]$ the left endpoint is
$x=(7+\sqrt{161})/8$ and $y=3$. The left record has $I=0$ and
$u=4/(x+1)$, giving the readings $(u,4,7)$. The right record gives
$(2,31/8,7)$ with $I=11/8$ and $u=5/8$. The exact ranges are

$$
 I\in[0,11/8],\qquad u\in[5/8,4/(x+1)],\qquad
 A\in[5/8,4W(x)/(x+1)].
$$

The amplitude upper bound lies strictly between $1.211702$ and
$1.211703$. Requiring positive initial radius opens the left record for
all four quantities because $I_+(x)=0$.

For $[1,2],[1,3],[2,4]$ the common value $2$ permits arbitrarily small
positive increments. The complete ranges are $z\in[2,3]$, $I\in[0,2)$,
$u\in(0,1]$ and $A\in(0,\pi^2/9]$. Here the additional prior $I>0$
excludes the upper amplitude but still allows $z=2$, for instance
$I=1$ and $u=1/2$.

## Checks

Run `python3 -IB projections.py` alongside [inversion.py](inversion.py).
The [projection script](projections.py) compares both marginal
eliminations with independently enumerated vertices of each closed
two-dimensional polygon. It checks 5,704 endpoint and interior slices
from the 1,196 feasible boxes among all 3,375 triples of intervals with
integer endpoints in $[0,4]$. Of those boxes 860 permit an increment
tending to zero. Requiring positive launch radius eliminates 20 boxes.
Among the rest it opens 680 upper amplitude bounds and 96 upper frequency
bounds. These are exact checks of selected data and the general proof
above is analytical.
