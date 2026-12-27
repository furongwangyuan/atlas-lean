# Where the optimal endpoint cost peaks

In the normalized two-impulse model, fix the outer-to-inner radius ratio
$R>1$. The imported theorem `minimum_two_impulse` minimizes the endpoint
cost over real departure components subject to a nonnegative arrival
radial square. Write $C(R)$ for the resulting minimum in units of the
inner circular speed.

[Maximum.lean](Maximum.lean) proves that $C$ has one global maximum.
Its ratio $p$ and value satisfy the strict rational bounds

$$
\begin{aligned}
15.581718738763179213 &< p < 15.581718738763179214,\\
0.53625830557040920 &< C(p) < 0.53625830557040921.
\end{aligned}
$$

The quantifiers matter. Theorem `TwoImpulseMaximum.common_bound_iff`
proves that every ratio admits some feasible endpoint pair costing at
most $b$ exactly when $C(p)\le b$. Each ratio may use a different pair.
This result concerns the dimensionless endpoint inequalities alone.
It makes no assertion about a trajectory connecting arbitrary endpoints.

## Sensitivity and uniqueness

Put $h=\sqrt{2R/(1+R)}$ and $g=\sqrt{1/R}$. The imported definition is
$C=h-1+g-h/R$. Differentiating gives

$$
C'(R)=\frac{(3R+1)h-R(1+R)g}{2R^2(1+R)}.
$$

Define $P(R)=R^3-15R^2-9R-1$. Multiplying the derivative by a positive
factor gives the exact identity

$$
2R(1+R)^2\big((3R+1)h+R(1+R)g\big)\,C'(R)=-P(R).
$$

Positivity of the factor ensures that the polynomial test retains both
the sign and the zero set. The cubic changes sign across the stated
ratio interval, so continuity gives a root $p$ there. Now

$$
p^2 P(R)=(R-p)\big(R^2p^2+9Rp+R+p\big).
$$

The second factor is positive for every $R>0$. Consequently $p$ is the
only positive root, $C$ is strictly increasing on $[1,p]$ and strictly
decreasing on $[p,\infty)$. These statements are formalized in
`cubic_signs`, `derivative_signs`, `rising`, `falling` and `peak_max`.

## Certifying the maximum value

At the root, $(3p+1)h=p(1+p)g$. Substitution gives

$$
C(p)+1=\frac{p(p+3)\sqrt{1/p}}{3p+1}>0,\qquad
(C(p)+1)^2=\frac{p(p+3)^2}{(3p+1)^2}.
$$

For the rational endpoints $a<p<b$ above, replace the numerator by its
value at $a$ and the denominator by its value at $b$ for a lower bound.
Reverse the choices for an upper bound. Theorems `peak_square` and
`cost_bracket` use exact comparisons of rational squares.

## Endpoints

The continuous extension satisfies $C(1)=0$ and $C'(1)=1/2$. As the
ratio increases without bound,

$$
 C(R)\longrightarrow\sqrt{2}-1,\qquad
 C'(R)\longrightarrow0,\qquad
 R\sqrt R\,C'(R)\longrightarrow-\tfrac12.
$$

The last limit follows by rewriting the scaled derivative as
$\big((3+1/R)h g/(1+1/R)-1\big)/2$.

## Reproduction

The Lean file imports `PhyslibExt.Mechanics.NormalizedTwoImpulse` and
uses its definitions of `hohmannSpeed`, `minimumCost`, `cost` and
`arrivalRadialSq`. Run `python3 -IB maximum.py` for an independent check.
The [script](maximum.py) bisects the cubic and bounds both original
radicals by integer square roots before checking the squared-value
formula. It also compares the sensitivity against central differences
at 500 synthetic ratios using rational enclosures. These sample checks
complement the general derivative proof.
