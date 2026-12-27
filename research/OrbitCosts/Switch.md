# The finite crossover

Fix a dimensionless ratio $R>1$. Let $C(R)$ be the minimum of the
normalized endpoint model and let $F_R(t)$ denote the scalar cost from
[Intermediate.lean](Intermediate.lean), with $0<t\le 1/R$. Its continuous
extension to $t=0$ gives a limiting value. At the finite right endpoint
$F_R(1/R)=C(R)$ for every $R$.

[Switch.lean](Switch.lean) proves that **a second equality occurs strictly
inside the interval if and only if**

$$
 F_R(0)<C(R),\qquad R^3-15R^2-9R-1<0.
$$

This interior equality is unique. Write $s$ for its location. The
comparison for all finite interior parameters is

| Reciprocal coordinate $t$ | Dimensionless parameter $B=1/t$ | Comparison |
| --- | --- | --- |
| $0<t<s$ | $B>1/s$ | $F_R(t)<C(R)$ |
| $t=s$ | $B=1/s$ | $F_R(t)=C(R)$ |
| $s<t<1/R$ | $R<B<1/s$ | $F_R(t)>C(R)$ |

The separate endpoint $B=R$ remains an equality. These are comparisons
within the normalized scalar model.

## Why the comparison is strict

The first condition forces $R>9$. Otherwise the cost would decrease
strictly to the right endpoint, contradicting the lower value at zero.
With $R>9$ and negative transition polynomial, the cost has an interior
maximum strictly above its value at the right endpoint. Continuity now
gives an equality between zero and the maximum.

The imported result `strict_endpoint` says that every interior point of
a nonnegative subinterval has higher cost than the cheaper endpoint.
For $t<s$, apply it at $s$ in $[t,1/R]$. The cost at $t$ must be below
$C(R)$. For $s<t<1/R$, apply it at $t$ in $[s,1/R]$ to get the opposite
strict inequality. This proves uniqueness. It also forces the strict
gap at zero. A nonnegative transition polynomial would make the cost
strictly increasing throughout, ruling out the interior equality.

The main Lean results are `OrbitSwitch.switch_iff`, `comparison`,
`reciprocal_comparison` and `finite_equalities`. Theorem `crossing_rate`
also proves $F_R'(s)>0$.

## Rational certificate for a synthetic ratio

At $R=12$, the Lean proofs `switch_twelve`, `twelve_bracket` and
`twelve_reciprocal` give

$$
\begin{aligned}
0.0012257602081063973707&<s<0.0012257602081063973708,\\
815.8202504752861664&<1/s<815.8202504752861666.
\end{aligned}
$$

The proof brackets each of the two positive radical terms within
$10^{-25}$ at the two test points and at $1/12$. The common additive
constant cancels. Exact comparisons of rational squares certify opposite
cost signs at the test points.

Run `python3 -IB switch.py` for independent checks. The [script](switch.py)
squares the nonnegative sums, leaving a sign test of the form
$a+\sqrt b-\sqrt c$. If $a<0$, exchange the two radicals and reverse the
sign. For $a\ge0$, the comparison reduces to $2a\sqrt b$ versus
$c-a^2-b$. Only a nonnegative right side needs a second squaring. The
script bisects with these rational tests and checks 768 comparisons
against integer square-root enclosures across six synthetic examples.
