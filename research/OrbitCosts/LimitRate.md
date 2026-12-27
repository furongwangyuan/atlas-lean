# Rate of approach to the open endpoint

For $R>1$, write $C_R(t)$ for `OrbitIntermediate.cost R t` and
$L_R$ for `OrbitCrossing.limitCost R`. The finite family has
$B\ge R$ and $t=1/B$. The extended endpoint $t=0$ has cost $L_R$.

Define

$$
A_R=\frac{\sqrt2}{2}(\sqrt R-3),\qquad
D_R=\frac{\sqrt2}{8}(7-R\sqrt R).
$$

The first two limits at each fixed $R>1$ are

$$
\begin{aligned}
B\big(C_R(1/B)-L_R\big)&\longrightarrow A_R,\\
B^2\big(C_R(1/B)-L_R-A_R/B\big)&\longrightarrow D_R.
\end{aligned}
$$

The first coefficient changes sign at $R=9$. At that ratio the gap
is negative to leading order and $B^2(C_9(1/B)-L_9)$ tends to
$-5\sqrt2/2$.

## Sharp upper bound above the crossover

For $R$ strictly above `OrbitCrossing.crossover`, $L_R$ is the
unattained infimum of the costs indexed by $B\in[R,\infty)$.
For every such finite $B$,

$$
0<C_R(1/B)-L_R<\frac{A_R}{B}.
$$

The ratio of the gap to $A_R/B$ tends to one. Consequently a bound
$C_R(1/B)-L_R\le c/B$ holds throughout this domain **if and only if**
$c\ge A_R$. No finite member attains the sharp upper bound.

A quantitative estimate covers the larger range $B\ge R\ge9$.

$$
\frac{13\sqrt2}{16B^2}
\le \frac{A_R}{B}-\big(C_R(1/B)-L_R\big)
\le \frac{\sqrt2 R\sqrt R}{8B^2}.
$$

Thus the missing endpoint can be approached from below when $R=9$,
even though it is approached from above in the unattained regime.

## Exact identity and signed remainders

Let $s=\sqrt{1+t}$, $z=\sqrt{1+Rt}$, and define

$$
f(s)=\frac{3s+4}{2s(s+1)^2},\qquad
g(z)=\frac1{2(z+1)^2}.
$$

Using $t=s^2-1$ and $Rt=z^2-1$ gives

$$
\frac{1-t}{s}=1-\frac32t+t^2 f(s),\qquad
z=1+\frac{Rt}{2}-(Rt)^2 g(z).
$$

Substitution into the original scalar cost yields the exact formula

$$
C_R(t)-L_R=A_Rt+\sqrt2\,t^2\big(f(s)-R\sqrt R\, g(z)\big).
$$

At zero the coefficient of $t^2$ is $D_R$. Continuity gives the two
limits. For all $u\ge1$,

$$
0\le\frac78-f(u)\le\frac{11}{16}(u^2-1),\qquad
0\le\frac18-g(u)\le\frac{u^2-1}{16}.
$$

For example, subtracting $7/8-11(u^2-1)/16$ from $f(u)$ and multiplying
by $16u(u+1)^2$ gives $(u-1)^2(11u^3+44u^2+63u+32)$. The analogous
numerator for $g$ with denominator $16(u+1)^2$ is
$(u-1)^2(u^2+4u+5)$. Both are nonnegative.

Write $E_R(t)=C_R(t)-L_R-A_Rt$. Since both weights are positive, the
following signed bounds hold uniformly for all $t\ge0$ at fixed $R$.

$$
-\frac{\sqrt2 R\sqrt R}{8}t^2
\le E_R(t) \le \frac{7\sqrt2}{8}t^2,
$$

$$
-\frac{11\sqrt2}{16}t^3
\le E_R(t)-D_Rt^2 \le \frac{\sqrt2 R^2\sqrt R}{16}t^3.
$$

On $0\le t\le1/R$, $g(z)\ge1/16$. For $R\ge9$ this gives
$f(s)-R\sqrt R\,g(z)\le 7/8-27/16=-13/16$, proving the stronger
finite bound. The estimates with $R$-dependent constants do not assert
uniformity as $R$ varies.

## Verification

[LimitRate.lean](LimitRate.lean) imports `Intermediate` and `Crossing`.
All results concern the idealized scalar cost. Its public theorems in
`OrbitLimitRate` are grouped below.

| Result | Theorems |
| --- | --- |
| Exact formula and endpoint | `expansion`, `correction_zero` |
| Remainders for $t\ge0$ | `quadratic_bounds`, `cubic_bounds` |
| Large-parameter limits | `first_limit`, `second_limit`, `nine_limit` |
| Uniform finite bounds | `finite_sandwich`, `finite_gap` |
| Unattained infimum and optimal coefficient | `linear_pos`, `relative_limit`, `unattained`, `optimal_coefficient` |

Run `python3 -IB limit_rate.py`. The script evaluates proposed bounds
against the original cost by comparing signed sums of square roots.
It checks signs before squaring and uses exact fractions throughout.
The test includes 2,110 parameter pairs over 88 ratios, both endpoints
of the certified crossover bracket and values as small as $Rt=10^{-64}$.
