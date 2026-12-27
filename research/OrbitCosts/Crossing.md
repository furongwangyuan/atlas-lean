# Isolating the first transition without root ambiguity

The [intermediate family](Intermediate.md) has two endpoint costs

$$
 C(R)=\sqrt{\frac{2R}{1+R}}\left(1-\frac1R\right)-1+\frac1{\sqrt R},
 \qquad L(R)=(\sqrt2-1)\left(1+\frac1{\sqrt R}\right)
$$

for $R>1$. Here $C$ is the attained minimum from the
[two-impulse theorem](../../library/PhyslibExt/Mechanics/NormalizedTwoImpulse.lean#L170-L175),
and $L$ is the limit as the intermediate radius grows without bound.

## A sign-preserving polynomial reduction

Set $s=\sqrt R>1$, $x=s-1$, $A=s^2-1$ and
$B=(s+1-\sqrt2)\sqrt{1+s^2}$. Then

$$
 s\sqrt{1+s^2}\,(C-L)=\sqrt2(A-B).
$$

Both $A$ and $B$ are positive. Put $U=s^3-s^2+s+1$, also positive.
Direct expansion gives

$$
 (A-B)(A+B)=2(\sqrt2-1)(U-2\sqrt2\,s^2).
$$

Multiplying the final factor by $U+2\sqrt2\,s^2$ preserves its sign.
With the shift $s=1+x$ the result becomes

$$
 Q(x)=x^6+4x^5-20x^3-36x^2-24x-4.
$$

The quotient $Q(x)/x^3=x^3+4x^2-20-36/x-24/x^2-4/x^3$ increases
strictly for $x>0$. A sign check at $2.455251868192226405$ and
$2.455251868192226406$ isolates its only positive root $x_0$.
Hence the ratio $R_0=(1+x_0)^2$ satisfies

$$
 11.9387654726458707<R_0<11.9387654726458708.
$$

[Crossing.lean](Crossing.lean) proves this enclosure and the three
sign equivalences for $C-L$ and $R-R_0$. The positive multipliers
in both rationalizations rule out extraneous roots.

## Comparison at finite intermediate radii

[Regimes.lean](Regimes.lean) relates the sign test to attainable values.
If $R\le R_0$, every $B>R$ costs strictly more than $C(R)$.
At $R=R_0$ the extended endpoint at infinity ties $C(R)$, so only
$B=R$ attains the finite minimum. For $R>R_0$, $L(R)$ is the greatest
lower bound over finite $B\ge R$. Each member has strictly greater
cost, and some finite members have cost strictly below $C(R)$.

The second transition is the [peak ratio](Maximum.md) $R_p$.
At and above $R_p$, every $B>R$ improves strictly on $C(R)$.
The polynomial controlling the derivative of the intermediate cost
at $1/R$ equals the cubic for the peak, with the sign reversed when
testing the derivative of the optimized two-impulse cost.

## Independent enclosures

[crossing.py](crossing.py) brackets each square root with integer
arithmetic at 45 decimal places. A 100-step bisection of the original
radical difference on $[11,12]$ gives the same rational endpoints as
a second bisection of the unshifted sextic
$s^6-2s^5-5s^4-s^2+2s+1$. The two signs agree at 622 further ratios,
including ratios within $10^{-28}$ of the transition bracket.
