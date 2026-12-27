# Conservation and quantile radii in the Theis model

For the ideal constant-rate line source, half the released storage lies
inside a disk of radius approximately $1.03425\sqrt{Tt/S}$. A disk of
radius approximately $2.25768\sqrt{Tt/S}$ contains 90%. These fractions
refer to cumulative storage release at a fixed time. They differ from
the instantaneous fraction of the withdrawal rate supplied by the disk.

Assume an infinite homogeneous, isotropic confined aquifer with positive
storativity $S$, transmissivity $T$, constant withdrawal rate $Q$ and
elapsed time $t$. Drawdown is positive for withdrawal. The model has no
leakage, recharge, finite boundaries or wellbore storage.

## Storage balance

Write $u=SR^2/(4Tt)$, $W(u)=\int_u^\infty e^{-y}\,dy/y$ and
$s(R,t)=QW(u)/(4\pi T)$. The volume-equivalent storage deficit in the
disk is

$$
 D(R,t)=\int_{(0,R]}2\pi S r\,s(r,t)\,dr
       =QtF(u),\qquad F(u)=1-e^{-u}+uW(u).
$$

[Storage.lean](Storage.lean) proves this by differentiating in $R$ and
taking the inner limit over annuli. The estimate
$0<W(u)+\gamma+\log u<u$ gives $uW(u)\to0$ as $u\downarrow0$. Thus the
integrated fraction extends continuously to zero even though pointwise
drawdown diverges at the center. For $y>u>0$ the factor $u/y$ is less
than one, giving $uW(u)\le e^{-u}$ and $F(u)\to1$ at infinity.

The theorems `disk_integral`, `exterior` and `total_integral` account
for both sides of any boundary. The exterior holds $Qt-D(R,t)$ and the
integral over all positive radii is $Qt$. At a **fixed** radius, `budget`
gives

$$
 \partial_t D=Q+2\pi TR\,\partial_R s
             =Q(1-e^{-u}).
$$

The second term is the outward signed discharge, negative for withdrawal.

## Uniqueness and scaling

For $u>0$, $F'(u)=W(u)>0$ and $W'(u)=-e^{-u}/u<0$.
Theorems `fraction_strictMono` and `fraction_strictConcave` establish
strict increase and strict concavity on the entire nonnegative axis.
Concavity here is in $u$, equivalently in squared radius at fixed time.
Theorem `normalized_integral` also proves $\int_0^\infty W(u)\,du=1$.

For each $0<p<1$ there is a unique $u_p>0$ with $F(u_p)=p$. Its unique
physical radius is

$$
 R_p=2\sqrt{u_p}\sqrt{Tt/S}.
$$

Theorems `unique_quantile`, `unique_radius` and `radius_shares` give
the exact partition into $Qtp$ inside and $Qt(1-p)$ outside. The radius
is independent of the withdrawal rate and scales as the square root of
time.

## Rational enclosures

Every interval below is open. The analytic results above and the
bracketing implication `quantile_bracket` are proved in Lean. The decimal
endpoints are certified separately by the exact rational arithmetic in
[storage.py](storage.py).

| Fraction $p$ | Dimensionless $u_p$ | Radius coefficient $R_p/\sqrt{Tt/S}$ |
| --- | --- | --- |
| $1/2$ | $(0.267418118018715848,0.267418118018715849)$ | $(1.034249714563588069,1.034249714563588070)$ |
| $9/10$ | $(1.274278247532246429,1.274278247532246430)$ | $(2.257678672913615871,2.257678672913615872)$ |

Run `python3 -IB storage.py` using the standard library. To reproduce
the bounds, take $M=64$ and define

$$
 P_n(x)=\sum_{j=0}^n\frac{(-x)^j}{j!},\qquad
 J_n(x)=\sum_{j=1}^n\frac{(-x)^j}{j\,j!}.
$$

For $0\le x\le M$, the omitted exponential terms are decreasing in
magnitude after degree 255. Hence $P_{255}\le e^{-x}\le P_{256}$.
Integrate after dividing by $x$ from $u>0$ to $M$. The omitted tail
satisfies $0<W(M)<e^{-M}/M$ by `well_upper`. Together these give

$$
\begin{aligned}
 W(u)&\ge \log(M/u)+J_{255}(M)-J_{255}(u),\\
 W(u)&\le \log(M/u)+J_{256}(M)-J_{256}(u)+P_{256}(M)/M.
\end{aligned}
$$

To bound the logarithm, write $M/u=2^k y$ with $1\le y\le2$ and take
$z=(y-1)/(y+1)$. The 42-term lower sum
$2\sum_{j=0}^{41}z^{2j+1}/(2j+1)$ leaves a nonnegative remainder at most
$2z^{85}/(85(1-z^2))$. The same rule at $y=2$ bounds $\log 2$.

The script bisects only when the entire enclosure for $F(u)$ lies on
one side of the target. At each displayed similarity endpoint its
enclosure width is below $10^{-28}$ and the separation from the target
exceeds $5\cdot10^{-20}$. Integer square roots then enclose $2\sqrt{u_p}$.
The script rechecks each displayed radius coefficient $c$ by evaluating
the bounds directly at $u=c^2/4$.
