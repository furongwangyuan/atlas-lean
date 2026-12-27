# Where to put a third measurement

In a synthetic experiment with access to the depth range 200–400 m, use
**200, 294.39345… and 400 m**. If only whole metres are available, use
**200, 294 and 400 m**. With exact depths and an absolute bound on each
wind-transport error, these choices give the smallest possible worst-case
error in each of three unknown transport coefficients, even compared with
estimators that see every allowed depth.

The numbers are a design calculation for a balance model. They do not
give an instrument placement for the ocean. An observation here is an
entire steady state at a chosen depth. A physical experiment that sets
wind and then observes depth has a different error model.

## Assumptions and objective

In fixed units, the calibrated wind transport at depth $d$ is

$$
 W(d)=A d^2+B d-U/d .
$$

The [model comparison](Balance.md) gives the units and the physical
interpretation. All measurements share the same $(A,B,U)$. Each query
returns $W(d)+e$ with $|e|\le\varepsilon$. The errors can be correlated,
adversarial and of different signs. No distribution is specified.
We seek a bound on each absolute coefficient error that holds for all
allowed parameters and errors. The parameter class includes the
strictly positive triples with $U<Aa^3$ and no upper bounds. This
subclass already gives the lower bound. Its wind and residual inflow
$W(d)-Bd$ are positive for all $d\in[a,c]$.

The [inverse formulas](Identification.md) apply at any three positive
depths $a<x<c$. With $s=a+c$, $p=ac$, define

$$
 N(x)=(x+a)(x+c),\qquad D(x)=(x-a)(c-x)(sx+p),\qquad q(x)=N(x)/D(x).
$$

The sharp absolute errors from the linear inverse are
$\varepsilon C_A$, $\varepsilon C_B$, $\varepsilon C_U$, where

$$
 C_A=q(x),\qquad C_B=\frac{(s^2-p)q(x)-1}{s},\qquad
 C_U=\frac{p+p^2 q(x)}{s}.
$$

All three gains are positive. The same pattern of transport errors
$(+\varepsilon,-\varepsilon,+\varepsilon)$ attains all three upper bounds,
with coefficient signs $(+,-,-)$. [ErrorFactors.lean](ErrorFactors.lean)
checks the formulas and their simultaneous attainment. Since $s^2-p>0$
and $p>0$, it suffices to minimize $q$.

## A unique optimum in the open interval

Let $F(x)=2(x^2-p)(sx+p)-N(x)(x-a)(c-x)$ and $m=s/2$.
Then $F(\sqrt p)<0$ and $F(m)=(m^2-p)(m^2+p)>0$.
Continuity gives a zero $b$ between the geometric and arithmetic means.
For any such zero, polynomial division gives

$$
 b^2 \big(N(x)D(b)-N(b)D(x)\big)
 =(x-b)^2\big(s b^2 x N(b)+p(D(b)+pN(b))\big).
$$

The factor in parentheses on the right is positive. Division by the
positive $b^2D(x)D(b)$ proves $q(x)>q(b)$ whenever $a<x<c$ and $x\ne b$.
Any interior zero has this property, so there can be only one.
[Design.lean](Design.lean) proves existence, the factorization and the
strict inequality over the reals.

## Why more depths cannot reduce the uniform error

At the optimal $b$ consider the wind response with signed coefficient
changes $(C_A,-C_B,-C_U)$,

$$
 P(d)=C_A d^2-C_B d+C_U/d
     =\frac{d^2+p-q(b)D(d)}{sd}.
$$

It takes values $(1,-1,1)$ at $(a,b,c)$. In the interior,
$P(d)+1=D(d)(q(d)-q(b))/(sd)\ge0$ and
$1-P(d)=((d-a)(c-d)+q(b)D(d))/(sd)>0$.
Thus $|P|\le1$ on the entire interval. A response that attains the
error limit at the chosen depths fits the same error band at all other
depths as well.

For $\varepsilon>0$, start at
$\theta_0=\varepsilon(2C_A+4C_U/a^3,2C_B,2C_U)$
and form two different admissible parameter vectors
$\theta_\pm=\theta_0\pm\varepsilon(C_A,-C_B,-C_U)$.
Their wind responses differ from the midpoint response by
$\pm\varepsilon P(d)$. Returning the midpoint response at every query
therefore gives identical data for both parameter vectors. In each
coordinate an estimate must miss at least one of the two values by
at least half their separation. Which vector is worse may depend on
the coordinate.

The resulting lower bounds are exactly the three error radii above.
[Minimax.lean](Minimax.lean) proves the upper bound for arbitrary true
coefficients and the lower bound on the strict subclass, allowing an
estimator to see the whole observed curve. An adaptive procedure can
also be answered with that one curve. See [the sampling argument](Sampling.md)
for the two-query case, extra depths, feasible estimates and an independent
calculation using interpolation weights. With zero error, any distinct
triple gives exact reconstruction.

## Continuous range and a grid in metres

For endpoints 200 and 400 m the exact root lies between 294.393452 and
294.393453 m. With $\varepsilon=10000$ m³/s the optimal uniform error
radii lie in these outward-rounded intervals.

| Coefficient | Error radius | Units |
| --- | ---: | --- |
| $A$ | [1.3419239, 1.3419240] | m/s |
| $B$ | [609.5645233, 609.5645234] | m²/s |
| $U$ | [15647189.1045466, 15647189.1045467] | m⁴/s |

To compare other triples with those same endpoints, the final column is
$100(q(x)/q(b)-1)$. Each percentage uses the continuous optimum in the
denominator.

| Middle depth in m | Excess worst-case error in $A$ |
| ---: | ---: |
| 250 | [26.359779, 26.359780]% |
| 294 | [0.001558, 0.001559]% |
| 295 | [0.003698, 0.003699]% |
| 300 | [0.315209, 0.315210]% |

For the 201 whole-metre depths, the exact three gains at 294 m are

$$
 \left(\frac{85709}{638692400},\frac{19466523}{319346200},
       \frac{2498470800}{1596731}\right).
$$

[Grid.lean](Grid.lean) checks that the perturbation for this triple lies
in the band throughout $[200,294]\cup[295,400]$.
[IntegerMinimax.lean](IntegerMinimax.lean) applies the same two-model
argument on the grid and checks all three rational constants. The grid
certificate does not hold everywhere in the omitted open gap.

## Reproduction and limitations

Run `python3 -IB design.py`. The [script](design.py) uses 128 rational
bisections or an exact zero. Each step preserves the sign bracket, and
the uniqueness proof identifies the root. Positive numerator and
denominator factors are bounded separately to enclose the gains, with
the factor $c-x$ decreasing. The code also checks all 199 candidate
middle depths and the perturbation at all 201 integer depths. Rescaling
the depths by $k>0$ scales the gains by $(k^{-2},k^{-1},k)$.

The lower bound allows arbitrary errors within the prescribed interval.
A stochastic noise law, informative parameter bounds, a known $U=0$,
a fixed wind experiment or errors in depth are separate questions.
[Intervals.md](Intervals.md) treats uncertainty in both coordinates of
each observed state.
