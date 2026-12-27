# How much can an ocean depth change?

Suppose a steady balance has nonnegative coefficients and each side has an active term.
Allow each coefficient to vary independently from $1/K$ to $K$ times its initial value,
with $K\ge 1$. The balanced depth can change by a factor of at most **$K^2$** in either
direction. Positive northern transport can change by a factor of at most **$K^5$**.
Both exponents are sharp even if northern transport and net southern inflow must stay
strictly positive throughout the entire range.

These are worst-case bounds for the **effective coefficients** of a scalar model. With
a measured set of changes one can often do better, without solving a second cubic.
The calculations below give a trial-depth test, bounds for individual changes and a
criterion for preserving the sign of southern inflow. [Identification.md](Identification.md)
considers the inverse question of inferring coefficients from depth measurements.

## The physical domain

In fixed units write the steady volume balance as

$$
A d^2+B d=W+U/d,\qquad d>0,\qquad N=A d^2\ge 0.
$$

The four transports are in m³/s for depth in metres. $A$ (m/s) sets northern removal,
$B$ (m²/s) sets the magnitude of eddy return, $W$ (m³/s) supplies wind-driven inflow
and $U$ (m⁴/s) sets mixing-driven supply. In particular $W-Bd$ is the net southern
inflow. The eddy magnitude enters the left side with a plus sign.

* [Levermann and Griesel (2004), pp. 1–2, equations (1)–(5)](https://www.pik-potsdam.de/~anders/publications/levermann_griesel04.pdf)
  give $A=\gamma_n g\Delta\rho$, $B=\gamma_{gm}$, $W=2\gamma_e$ and $U=\gamma_u$.
  We prescribe the signed density contrast for each balance. Fixing a pressure
  difference instead would couple that contrast to depth.
* [Nikurashin and Vallis (2012), pp. 1660–1661, equations (4.4) and (4.8)](https://gkvallis.github.io/papers/Nikurashin_Vallis12.pdf#page=9)
  give the full scaling with $A=\Delta b/f_3$, $B=K_e L_x/\ell_s$,
  $W=\tau_0 L_x/(\rho_0 f_1)$ and $U=\kappa_v L_x L_y$, followed by a reduction
  setting $U=0$. The frequencies here are positive magnitudes. The
  [reduced middepth result](../../library/PhyslibExt/EarthScience/SouthernOceanMiddepth.lean#L77-L97)
  assumes $A,W>0$. [Balance.lean](Balance.lean#L26-L67) shows how the scalar equations
  match under explicit coefficient choices. The papers define their depths using
  different physical surfaces.

Assume $B,W,U\ge0$. The [balanced-depth classification](../../library/PhyslibExt/EarthScience/PycnoclineVolumeBalance.lean#L166-L179)
gives one admissible depth exactly when $A\ge0$, at least one of $A,B$ is positive
and at least one of $W,U$ is positive. We work on this domain. If all coefficients
vanish there is no selected depth, and in every remaining case there is no admissible
depth. In particular, $A<0$ violates $N\ge0$ at every positive root of the cubic.
With fixed $\gamma_n,g>0$ an interval of possible $\Delta\rho$ containing negative
values cannot certify admissibility throughout. If $\gamma_n=0$, the sign of the
contrast drops out and one needs $B>0$ for a unique depth.

The estimates compare equilibria with fixed coefficients in each instance. They do
not describe transient dynamics. If physical inputs are shared across terms, their
induced coefficient changes may be correlated. A box containing those changes still
gives valid upper bounds, though its extremal corners may be inaccessible.

## A finite change at the original depth

Use primes for the new coefficients, $e$ for the new depth, and $\Delta X=X'-X$.
Subtract the two balances and factor the depth terms to get

$$
(e-d)\left[A'(d+e)+B'+\frac{U'}{de}\right]
=\Delta W+\frac{\Delta U}{d}-\Delta A\,d^2-\Delta B\,d .
$$

The bracket is positive. In particular the right side gives the direction of change
exactly, including when a process switches on or off.

For a quantitative test set $P=A'd^2+B'd$, $Q=W'+U'/d$, $\lambda=Q/P$ and $r=e/d$.
These are positive. The new balance at $e$ gives two identities at any trial depth $d>0$,

$$
\begin{aligned}
dQ-eP &= (e-d)(A'de+U'/e),\\
e^3P-d^3Q &= (e-d)d(W'd+B'e^2).
\end{aligned}
$$

For $e\ge d$ they give $r\le\lambda\le r^3$. For $e\le d$ both inequalities reverse.
Equivalently,

$$
\min(\lambda,\lambda^{1/3})\le e/d\le\max(\lambda,\lambda^{1/3}).
$$

When $e\ne d$, we have $r=\lambda$ exactly when $A'=U'=0$ and $r^3=\lambda$
exactly when $B'=W'=0$. At $\lambda=1$ the depth is unchanged.

## Which terms control the exponent?

Now keep the set of positive coefficients fixed. Write $p,q,s,t$ for the positive
multipliers of $A,B,W,U$ respectively, omitting an entry when its coefficient vanishes.
The depth ratio is between the smallest and largest of the following **active** entries.
Use an entry only when both its row and its column are present.

| Removal | Wind $W$ | Mixing $U/d$ |
| --- | --- | --- |
| Northern $A d^2$ | $(s/p)^{1/2}$ | $(t/p)^{1/3}$ |
| Eddy $B d$ | $s/q$ | $(t/q)^{1/2}$ |

To prove the claim, let $a_i$ denote each initial removal and $b_j$ each initial
supply, both evaluated at $d$. Their respective totals equal the same $T>0$.
The depth exponents $\gamma_i$ for removal are $2,1$ and $\gamma_j$ for supply are
$0,-1$. Denote the corresponding multipliers by $p_i$ and $s_j$. Multiplying
the new balance by $T$ gives

$$
0=\sum_{i,j} a_i b_j\left(p_i r^{\gamma_i}-s_j r^{\gamma_j}\right).
$$

Each active summand has the sign of $r-(s_j/p_i)^{1/(\gamma_i-\gamma_j)}$.
The sum cannot vanish strictly outside the indicated range. It can vanish at an
endpoint only when **all** active entries agree, in which case that value is exact.
A single active pair realizes each table entry.

If all multipliers lie in $[1/K,K]$, the smallest active exponent gap
$\delta=\min_{i,j}(\gamma_i-\gamma_j)$ gives

$$
K^{-2/\delta}\le e/d\le K^{2/\delta}.
$$

The factor is $K^2$ when $B,W$ are both present, $K^{2/3}$ for northern removal
balanced only by mixing, and $K$ in the remaining cases. At $K>1$ the universal
upper factor $K^2$ is attained exactly by the eddy–wind pair alone with
$q=1/K$ and $s=K$. Reverse those multipliers for the lower endpoint.
Even the one-sided assumptions $A\le KA'$, $B\le KB'$, $W'\le KW$, $U'\le KU$
suffice for the upper bound, since they imply $\lambda\le K^2$ in the trial test.

For a single coefficient increased by $c\ge1$, the same table gives sharp bounds.

| Coefficient increased | Range of $e/d$ | Pair giving the largest change |
| --- | --- | --- |
| $A$ | $[c^{-1/2},1]$ | Northern and wind |
| $B$ | $[c^{-1},1]$ | Eddy and wind |
| $W$ | $[1,c]$ | Eddy and wind |
| $U$ | $[1,c^{1/2}]$ | Eddy and mixing |

The endpoint $1$ corresponds to $c=1$ or an unchanged zero coefficient.
For a fixed initial balance the deepest corner lowers both removal coefficients
and raises both supply coefficients. The shallowest corner does the reverse.
These order statements also follow directly from the finite change identity.

### An exact test for the smaller depth range

At a given baseline, even when all four coefficients are active, the whole
independent box stays within $[d/K,Kd]$ for $K>1$ **exactly when $AU\ge BW$**.

To see this, scale both removal coefficients by $1/z$ and both supply
coefficients by $z$, with $z>0$. The new removal minus supply at trial depth
$zd$ is

$$
z A d^2+B d-zW-U/d=(z-1)(A d^2-W).
$$

This residual increases strictly with depth. Apply the formula at $z=K$
for the deepest corner and $z=1/K$ for the shallowest. The identity
$AU-BW=(Ad+B)(Ad^2-W)$ from the balance fixes both signs.
For $AU>BW$ both corner depths are strictly inside the smaller interval.
For $AU<BW$ both extend beyond the corresponding ends. At equality the two
ends are attained.

The [rounded inputs from Nikurashin and Vallis, p. 1660](Balance.lean#L158-L166)
give $(A,B,W,U)=(100,5000,10^7,5\times10^8)$ in SI units. They have
$AU=BW$ and $d=\sqrt{100000}$ m. Thus $K=2$ gives the exact depth range
$[\sqrt{100000}/2,2\sqrt{100000}]$ m in the effective-coefficient box.
This example uses rounded scaling inputs, without estimating their uncertainty
or assuming the fluxes cancel in observations.

## Northern transport and the sign of southern inflow

For $N=A d^2>0$,

$$
\frac{N'}{N}=p\,r^2,\qquad K^{-5}\le\frac{N'}{N}\le K^5 .
$$

For $K>1$ the inequalities are strict because attaining the worst depth ratio
would require $A=0$. If $A=0$ initially, every multiplicative perturbation keeps
both northern transports zero. There is then no relative transport ratio.

An increase of $A$ alone gives a useful distinction between depth and transport.
The finite identity gives $e<d$, and subtraction of the two supply balances yields

$$
N'-N=(d-e)\left(B+\frac{U}{de}\right)\ge0.
$$

Thus a stronger northern coefficient shoals the equilibrium while increasing
northern transport, except that transport stays fixed at $W$ when $B=U=0$.
The other three coefficients affect $N$ through depth alone. The largest northern
transport in the independent box occurs at $(KA,B/K,KW,KU)$.

Positive **southern** inflow is a separate condition. Eliminating $U$ gives

$$
A W^3-B^3 U=(W-Bd)\left[A(W^2+WBd+B^2d^2)+B^3d\right].
$$

The second factor is positive unless $B=W=0$, when both sides and the residual
vanish. This avoids division by a possibly zero eddy or wind coefficient.
Consequently $W'-B'e>0$ holds throughout the independent box exactly when

$$
\boxed{A W^3>K^8 B^3 U.}
$$

Indeed, $A'W'^3\ge A W^3/K^4$ and $B'^3U'\le K^4 B^3 U$. The corner
$(A/K,KB,W/K,KU)$ attains both limits and has a unique admissible depth.
Equality in the boxed test gives zero southern residual at that corner.
The same criterion holds if only these adverse directions are bounded
and one quantifies over all admissible balances obeying those bounds.
For correlated changes the criterion can be conservative. The rounded inputs
above have $AW^3/(B^3U)=1600$, so the entire box has positive southern inflow
exactly for $K<40^{1/4}$.

For example, take $B=W=U=1$ and $K=2$ in fixed units. Each baseline in the table
has positive southern inflow. At the adverse corner the sign can change even
though northern transport remains positive.

| Baseline $A$ | Corner depth $e$ | Corner southern inflow $1/2-2e$ |
| ---: | ---: | ---: |
| $505$ | $1/5$ | $1/10$ |
| $256$ | $1/4$ | $0$ |
| $105$ | $1/3$ | $-1/6$ |

### A sharper mixing bound with positive southern inflow

Suppose only $U>0$ increases to $cU$ with $c>1$. If the new southern inflow
is positive, then $1<e/d<c^{1/3}$, improving the square-root bound. Indeed
$e>d$ by the finite change formula, so the old inflow is positive too. The
difference of the cubic balances after division by the cubed depths gives

$$
\frac{cU}{e^3}-\frac{U}{d^3}
=\frac{(e-d)[We+d(W-Be)]}{d^2e^2}>0 .
$$

The exponent is sharp even with every coefficient positive. Fix $c>1$, set
$A=d=1$, $W=\varepsilon$, $B=\varepsilon/(2c)$ and $U=1+B-W$ for
$0<\varepsilon<1$. The general bound $e\le\sqrt c$ ensures $W-Be>0$.
As $\varepsilon$ tends to zero, $e^3=cU+We-Be^2$ tends to $c$.
Thus the northern transport ratio also has the sharp upper limit $c^{2/3}$ in
this regime.

### A sharp family with positive inflow throughout

Fix $K>1$ and prescribe any $1<r<K^2$. Normalize the initial depth and total
flow to one, and put

$$
\eta=K^{-8},\qquad
c=\frac{1-r/K^2}{r^2-r/K^2+\eta(1-1/r)},\qquad
(A,B,W,U)=(c,1-c,1-\eta c,\eta c).
$$

The numerator is positive and the denominator exceeds it by
$r^2-1+\eta(1-1/r)>0$. Hence all four coefficients are positive.
Since $W>B$ and $K^8U=A$, the strict southern test holds over the whole box.
At the corner maximizing northern transport the balance at $e=r$ becomes

$$
c r^2+(1-c)r/K^2=1-\eta c+\eta c/r,
$$

which is the defining equation for $c$. Therefore $N'/N=Kr^2$. Letting
$r$ increase to $K^2$ proves that both upper factors are sharp suprema. Reversing
the pair gives the lower limits. The reversed baseline has the same $A/U$ and
a larger $W/B$, so its entire box still has positive southern inflow.

For $K=2$ and $r=399/100$ the northern ratio is $159201/5000=31.8402$.
This is a **relative** effect. Along the normalized family the initial fraction
of flow going north is $c$, which tends to zero.

## Local elasticities

Write $T=Ad^2+Bd=W+U/d$, and let $\xi=Ad^2/T$ and $\theta=(U/d)/T$.
Both shares lie in $[0,1]$. The derivative of the balance residual with respect
to depth is

$$
2Ad+B+U/d^2 = \frac{T}{d}(1+\xi+\theta)>0 .
$$

Implicit differentiation gives the gradient of $d$ in coefficient order $A,B,W,U$,

$$
\nabla d=\frac{(-d^2,-d,1,1/d)}{2Ad+B+U/d^2}.
$$

At a zero coefficient use the additive derivative from the admissible side.
A logarithmic derivative in that coordinate is undefined. In the table each
entry is an elasticity with respect to a positive coefficient. Set
$H=1+\xi+\theta$ and require $A>0$ for the northern row.

| Response | $A$ | $B$ | $W$ | $U$ |
| --- | ---: | ---: | ---: | ---: |
| Depth $d$ | $-\xi/H$ | $-(1-\xi)/H$ | $(1-\theta)/H$ | $\theta/H$ |
| Northern transport $N$ | $(1-\xi+\theta)/H$ | $-2(1-\xi)/H$ | $2(1-\theta)/H$ | $2\theta/H$ |

The absolute depth elasticities are bounded respectively by $1/2,1,1,1/2$.
The corresponding northern bounds are $1,2,2,1$. When $W-Bd>0$, the shares
obey $\theta<\xi$, giving $\theta/H<1/3$ in agreement with the sharper
mixing bound. Summing the signed entries over active coefficients gives zero
for depth and one for northern transport, as required by a common rescaling.

For independent log changes each bounded in magnitude by a small $\varepsilon$,
the largest absolute first-order log change is $\varepsilon$ times the sum of
absolute elasticities. Each term can be given the maximizing sign. These sums are

$$
\kappa_d=\frac{2}{H}\in[2/3,2],\qquad
\kappa_N=1+\frac{4(1-\xi)}{H}\in[1,5).
$$

The northern value approaches five when both the northern and mixing shares are
small. The finite bounds above hold without a small-change approximation.

## Verification

[Sensitivity.lean](Sensitivity.lean) imports the production balanced-depth
definition. It proves the finite change identity, the two trial identities and
ratio bounds, the one-sided depth factor and the consequent transport factor.
It also proves the comparison for an increase of $A$ alone, including equality,
and the southern sign test with its exact robust margin. The active-pair
table, smaller depth interval, sharper mixing bound, sharp family and elasticities
are derived in this note.

Run `python3 -IB ocean_sensitivity.py` from this directory.
The [standard-library script](ocean_sensitivity.py) constructs 150 exact balances,
checks all 22,500 ordered pairs and compares active pairs on the 4,356 cases with
matching sets of positive coefficients. Integer powers replace numerical roots.
The derivative check uses the cleared cubic. The script also checks the displayed
examples, the four single-coefficient extremes and positive families approaching
the limiting factors. These rational model examples in fixed units are independent
of any observational fit.
