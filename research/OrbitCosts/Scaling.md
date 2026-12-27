# From four endpoint speeds to the reciprocal cost

Fix $R>1$ and $B\ge R$. All quantities below are dimensionless. In this idealized model the two pairs of apsidal radii are $(1,B)$ and $(R,B)$. At radius $x$ in a pair $(x,y)$ we take as input the squared-speed law

$$
 v(x,y)^2=\frac2x-\frac2{x+y}=\frac{2y}{x(x+y)},\qquad v(x,y)\ge0.
$$

For $x,y>0$ this [determines the positive root uniquely](Scaling.lean#L39-L58). Equal arguments give the circular value $c(x)=v(x,x)=1/\sqrt{x}$. The comparison uses absolute differences of scalar speeds at a shared radius under the same tangential direction convention. It assumes the stated endpoint law and concerns only those scalar values.

## The three signs

Write

$$
 p=v(1,B),\qquad q=v(B,1),\qquad u=v(B,R),\qquad w=v(R,B).
$$

The quantity of interest is

$$
 A_R(B)=|p-c(1)|+|u-q|+|c(R)-w|.
$$

For fixed $x>0$, the squared speed increases strictly with $y$ because $2/(x+y)$ decreases strictly. The square root preserves this ordering. Hence

* $p>c(1)$ because $B\ge R>1$.
* $u>q$ because $R>1$.
* $w\ge c(R)$ because $B\ge R$, with equality exactly when $B=R$.

The [sign proof](Scaling.lean#L96-L112) includes the equality case. The last absolute difference contributes $w-c(R)$.

## Grouping by endpoint pairs

The squared law gives $x^2v(x,y)^2=y^2v(y,x)^2$. Positivity fixes the sign, so

$$
 v(y,x)=\frac{x}{y}v(x,y),\qquad
 v(x,y)+v(y,x)=\sqrt{\frac2x}\sqrt{1+\frac xy}.
$$

For the first pair this gives $q=p/B$ and $p=\sqrt{2/(1+1/B)}$. For the second pair it gives $u+w=\sqrt{2/R}\sqrt{1+R/B}$. Grouping the three signed contributions now yields

$$
 \begin{aligned}
 A_R(B)&=(p-q)+(u+w)-1-1/\sqrt R\\
 &=\left(1-\frac1B\right)\sqrt{\frac2{1+1/B}}
   +\sqrt{\frac2R}\sqrt{1+\frac RB}-1-\frac1{\sqrt R}\\
 &=C_R(1/B).
 \end{aligned}
$$

[Scaling.lean](Scaling.lean#L115-L139) verifies this identity both for the defined square roots and for arbitrary nonnegative values satisfying the four squared equations.

## Boundary and finite domain

At $B=R$ the second pair has equal radii, so $u=w=c(R)$. The first pair gives $p=\sqrt{2R/(1+R)}$ and $q=p/R$. Thus

$$
 A_R(R)=p-1+\sqrt{1/R}-p/R.
$$

The [boundary theorem](Scaling.lean#L142-L157) identifies this with the imported `PhyslibExt.Mechanics.NormalizedTwoImpulse.minimumCost R`.

The reciprocal map takes $B\in[R,\infty)$ onto $0<t\le1/R$, with inverse $B=1/t$. By [equality of these two sets of costs](Scaling.lean#L161-L195), the [scalar comparison](Intermediate.md) transfers directly. The infimum is $\min(C_R(0),A_R(R))$. A finite minimizer exists exactly when $A_R(R)\le C_R(0)$ and then only $B=R$ minimizes. If the inequality is reversed strictly, the lower value is approached as $B$ grows without bound. The point $t=0$ is excluded for finite $B$.

## Independent checks

Run `python3 -IB scaling.py` in this directory. The [script](scaling.py) checks 756 synthetic rational pairs, including 36 exact boundary cases and ratios separated from equality by $2^{-100}$. It uses the original squared law for all four speeds and evaluates each absolute difference independently through

$$
 |\sqrt a-\sqrt b|=\frac{|a-b|}{\sqrt a+\sqrt b},\qquad a,b>0.
$$

This avoids selecting the sign in the numerical comparison. Exact rational inequalities check the signs separately. Integer square roots provide outward bounds. The direct sum and the reciprocal formula have overlapping enclosures of width below $10^{-65}$ in all samples. The continuous statements follow from the Lean proof.
