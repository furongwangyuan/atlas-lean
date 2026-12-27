# Two distinct thresholds for normalized circular orbit costs

For which radius ratios can a bi-elliptic comparison improve on the
minimum two-impulse cost? There are two thresholds because **some**
intermediate radii can improve the value before **all** larger ones do.
The first also marks the loss of a finite minimizer. The second is where
the optimal two-impulse cost reaches its global maximum.

This AI-assisted study extends [ATLAS #61785](https://github.com/facebookresearch/atlas-lean/pull/61785)
on the contributor's fork. The [original theorem](../../library/PhyslibExt/Mechanics/NormalizedTwoImpulse.lean#L170-L175)
concerns numerical endpoint data. Here all radii and costs use the
same dimensionless convention. The calculations assume the prescribed
endpoint speed laws and compare only the stated families. They do not
establish the existence of trajectories through arbitrary endpoint data.

## Which comparison wins?

Let $R>1$ be the outer radius divided by the inner radius and $B\ge R$
the intermediate radius in units of the inner radius. The case $B=R$
reduces to the reference cost $C(R)$. Write $J(R,B)$ for the sum of the
three absolute differences of endpoint speeds.
[Scaling.md](Scaling.md) derives it from the squared-speed identities.

The first transition $R_0$ and the second transition $R_p$ satisfy

$$
 11.9387654726458707<R_0<11.9387654726458708,\qquad
 15.581718738763179213<R_p<15.581718738763179214.
$$

| Ratio | Comparison for finite $B>R$ | Minimum over finite $B\ge R$ |
| --- | --- | --- |
| $1<R\le R_0$ | Every value exceeds $C(R)$ | Only $B=R$ attains it |
| $R_0<R<R_p$ | A unique $B_*>R$ ties $C(R)$. Larger values of $B$ improve on it, smaller ones cost more | No minimum |
| $R_p\le R$ | Every value is below $C(R)$ | No minimum |

These statements include both boundary ratios.
[Classification.lean](Classification.lean) proves the classification for
the original sum $J$. For $R=12$, [the finite switch](Switch.md) satisfies
$815.8202504752861664<B_*<815.8202504752861666$. This example illustrates
why testing a few small intermediate radii can miss the switch.

Above $R_0$ the infimum is $L(R)=(\sqrt2-1)(1+1/\sqrt R)$.
The [rate of approach](LimitRate.md) obeys the sharp bound

$$
 0<J(R,B)-L(R)<\frac{\sqrt2(\sqrt R-3)}{2B}
 \qquad (B\ge R>R_0).
$$

The coefficient on the right is the limit of $B(J-L)$ as $B$ increases
without bound. The first-order term vanishes at $R=9$ outside that regime.

## Why two different numbers appear

- [Intermediate.md](Intermediate.md) uses $t=1/B$ to add a limiting endpoint
  at zero. Every interior stationary point is a strict maximum. The
  smallest extended cost is therefore at one of the two endpoints.
- [Crossing.md](Crossing.md) compares their values, preserving the sign
  through two rationalizations. A shifted sextic gives $R_0$.
- [Maximum.md](Maximum.md) proves that $C$ has a unique peak at $R_p$.
  The polynomial $R^3-15R^2-9R-1$ also governs the endpoint derivative
  of the intermediate family. [Regimes.lean](Regimes.lean) connects
  the two uses of this polynomial.

## How much can a nearly minimizing pair differ?

Write $x,y$ for the signed radial and transverse departure components
in the original two-impulse problem and $H=\sqrt{2R/(1+R)}$.
For every feasible pair the excess cost satisfies

$$
 \operatorname{cost}(R,x,y)-C(R)\ge(1/H+1/R)|y-H|.
$$

[Stability.md](Stability.md) proves the coefficient is sharp. Equality
holds at $(0,H)$ and $(0,-H)$. Only the former minimizes the cost. The
same note bounds both radial errors and explains the square-root scale
near the optimum. In that note alone the symbol $B$ denotes the outer
circular speed in inner speed units.

## Sources and scope

The [two-impulse formulation of Xie, Zhang and Xu](https://doi.org/10.48550/arXiv.1712.01512)
is the source used in the original ATLAS module.
The abstract of [Hoelker and Silber (1961)](https://doi.org/10.1016/0032-0633%2861%2990297-5)
reports the two approximate transitions and the intermediate regime.
The proofs here derive the inequalities and exact boundary cases from
the given scalar model. They use no measured data.

## Reproduce the checks

From this branch's repository root use the pinned Lean toolchain,
Lake dependencies and Python 3.11 or later.

```sh
python3 -IB research/OrbitCosts/verify.py
python3 -IB research/OrbitCosts/stability.py
python3 -IB research/OrbitCosts/maximum.py
python3 -IB research/OrbitCosts/intermediate.py
python3 -IB research/OrbitCosts/scaling.py
python3 -IB research/OrbitCosts/crossing.py
python3 -IB research/OrbitCosts/switch.py
python3 -IB research/OrbitCosts/limit_rate.py
```

[The driver](verify.py) builds the exact original module and its regression
tests, checks each supplement with warnings treated as errors and repeats
every listed axiom report in a joint import. The scripts independently
check synthetic cases, polynomial signs and rational enclosures. The
library inputs and original pull request remain unchanged.
