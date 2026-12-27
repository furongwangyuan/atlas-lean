# Endpoint minima of an extended scalar cost

Fix a dimensionless ratio $R>1$ and a finite parameter $B\ge R$. Set $t=1/B$. The finite domain is $0<t\le1/R$. We use the continuous extension to $t=0$ to analyze

$$
 C_R(t)=(1-t)\sqrt{\frac{2}{1+t}}
       +\sqrt{\frac2R}\sqrt{1+Rt}-1-\frac1{\sqrt R}.
$$

This is a one-variable comparison for a prescribed scalar function. It makes no trajectory claim.

## Which costs are attainable?

Define $L_R=C_R(0)$ and $H_R=C_R(1/R)$. The [endpoint identities](Intermediate.lean#L45-L61) give

$$
 L_R=(\sqrt2-1)(1+1/\sqrt R),\qquad
 H_R=q-1+\sqrt{1/R}-q/R,\qquad q=\sqrt{2R/(1+R)}.
$$

The value $H_R$ is exactly `PhyslibExt.Mechanics.NormalizedTwoImpulse.minimumCost R` from the imported library. At $t=1/R$ the two terms containing $\sqrt R$ outside the first radical combine to $1/\sqrt R$.

The [strict comparison](Intermediate.lean#L223-L249) gives $C_R(t)>\min(L_R,H_R)$ for every $0<t<1/R$. Consequently

| Endpoint ordering | Minimizers on $[0,1/R]$ | Finite $B\ge R$ |
| --- | --- | --- |
| $H_R<L_R$ | $1/R$ only | Unique minimum $H_R$ at $B=R$ |
| $H_R=L_R$ | Both endpoints | Unique minimum $H_R$ at $B=R$ |
| $L_R<H_R$ | $0$ only | Unattained infimum $L_R$ |

The last row requires the limit as $B$ tends to infinity. The [greatest lower bound and equality statements](Intermediate.lean#L253-L335) treat the open end explicitly. Even in the tie case $t=0$ represents no finite $B$.

## Why no interval has an interior minimum

For $t\ge0$ define two strictly positive quantities

$$
 U=\frac{R\sqrt{2/R}}{\sqrt{1+Rt}},\qquad
 V=\frac{(3+t)\sqrt{2/(1+t)}}{1+t}.
$$

Differentiation gives $C_R'(t)=(U-V)/2$. Multiplying by the positive factor $(U+V)(1+Rt)(1+t)^3$ gives the [exact sign test](Intermediate.lean#L69-L131)

$$
 \begin{aligned}
 Q_R(t)&=R(1+t)^3-(3+t)^2(1+Rt)\\
       &=R-9-6(R+1)t-(3R+1)t^2.
 \end{aligned}
$$

For $0\le a<t<b$ the polynomial decreases strictly. If $Q_R(t)\ge0$, the derivative is positive on $(a,t)$, so $C_R(a)<C_R(t)$. If $Q_R(t)\le0$, it is negative on $(t,b)$, so $C_R(b)<C_R(t)$. At equality both conclusions hold. This proves strict comparison on every nonnegative subinterval and excludes even a non-strict local minimum in the interior.

## Monotonicity regimes

The endpoint signs come from $Q_R(0)=R-9$ and $Q_R(1/R)=T(R)/R^2$ with

$$
 T(R)=R^3-15R^2-9R-1 .
$$

| Condition | Shape as $t$ increases from $0$ to $1/R$ |
| --- | --- |
| $1<R\le9$ | Strictly decreasing |
| $R>9$ and $T(R)<0$ | Strictly increasing to one interior maximum, then strictly decreasing |
| $T(R)\ge0$ | Strictly increasing |

A horizontal tangent at $R=9$ occurs at $t=0$. At $T(R)=0$ it occurs at the finite right endpoint. These endpoint derivatives preserve strict monotonicity. The direction reverses when reading the graph in the coordinate $B$. The [stationary point and maximum](Intermediate.lean#L172-L220) and both [monotonicity equivalences](Intermediate.lean#L339-L366) hold at the stated boundary values.

Two further algebraic observations help interpret the regimes. First, $T(R)/R^2=R-15-9/R-1/R^2$ increases strictly on $R>0$, so it has just one positive zero. Substitution of rational endpoints brackets the zero in $(15.581718738763179213,15.581718738763179214)$. This threshold detects stationarity at the right endpoint. Comparing $H_R$ with $L_R$ is a separate test.

Second, solving the quadratic for $R>9$ and rationalizing its positive root gives

$$
 t_*=\frac{R-9}{3(R+1)+2\sqrt{R(3R-2)}}.
$$

The root lies in the interior exactly when $T(R)<0$. For instance $R=1250/111$ gives $\sqrt{R(3R-2)}=700/37$ and $t_*=1/33$. This point is a strict maximum. The explicit root formula and numerical bracket accompany the analytical discussion. The Lean proof uses the signs and strict decrease of $Q_R$ directly.

## Replay

Run `python3 -IB intermediate.py` in this directory. The [script](intermediate.py) checks 1,368 rational samples over 19 synthetic ratios. It uses rational arithmetic with integer square roots, returning exact rational roots when possible and enclosing other roots to width $10^{-80}$. It compares the original cost with the equivalent form $(1-t)\sqrt{2/(1+t)}+\sqrt{2(t+1/R)}-1-\sqrt{1/R}$. It checks both endpoint formulas, the derivative sign identity, neighboring values, the stationary root and the strict lower bound. These finite checks complement the [proof for all real parameters](Intermediate.lean).
