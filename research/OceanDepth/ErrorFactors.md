# One wind perturbation attains all three error bounds

Use the [inverse balance](Identification.md) at exact depths $0<a<b<c$.
The three measured quantities are calibrated wind transports $W_1,W_2,W_3$.
Allow additive errors $e_i$ with $|e_i|\le\varepsilon$ independently.
The changes below equal the coefficients recovered from perturbed data
minus those recovered from the original data. The bounds apply to the
algebraic inverse before any restriction on the signs of the fitted values.

Write $S=a+c$, $P=ac$ and

$$
 C_A=\frac{(a+b)(b+c)}{(b-a)(c-b)(Sb+P)},\qquad
 C_B=\frac{(S^2-P)C_A-1}{S},\qquad
 C_U=\frac{P+P^2C_A}{S}.
$$

For every permitted perturbation,

$$
 |\delta A|\le\varepsilon C_A,\qquad
 |\delta B|\le\varepsilon C_B,\qquad
 |\delta U|\le\varepsilon C_U.
$$

All three factors are positive. For **any real** $t$, wind errors $(t,-t,t)$
give exactly $(\delta A,\delta B,\delta U)=t(C_A,-C_B,-C_U)$.
Thus $t=\varepsilon$ and $t=-\varepsilon$ both attain the three absolute
bounds. If a fit must also remain physically admissible, the inequalities
still apply but a corner attaining them may be excluded.

## Why the same corner works

The divided differences in [Identification.lean](Identification.lean)
give $|\delta m_{12}|\le\varepsilon/(b-a)$ and
$|\delta m_{23}|\le\varepsilon/(c-b)$. In particular
$\delta A=(\delta m_{23}-\delta m_{12})/(k_{23}-k_{12})$.
The first pair also gives

$$
 \delta B=\delta m_{12}-k_{12}\delta A,\qquad
 \delta U=a^2\delta m_{12}-a e_1-a^2(k_{12}-a)\delta A.
$$

Here $k_{12}-a=b^2/(a+b)>0$. At the positive alternating corner
$\delta m_{12}=-\varepsilon/(b-a)$ and
$\delta m_{23}=\varepsilon/(c-b)$. Hence $\delta A$ is maximal and
the terms in each of the last two expressions are all nonpositive.
This gives the equivalent positive formulas

$$
 C_B=\frac{1}{b-a}+k_{12}C_A,\qquad
 C_U=\frac{ab}{b-a}+\frac{a^2b^2}{a+b}C_A .
$$

The outer pair has $\delta m_{13}=t/S$ for the alternating perturbation.
Using this pair instead yields the endpoint expressions above.

## Consequence for the choice of depth

At fixed $a,c$, the endpoint expressions are strictly increasing affine
functions of $C_A$. The unique minimizer of $C_A$ from
[Design.lean](Design.lean) therefore minimizes $C_B$ and $C_U$ as well.
For any positive trial depth $x$ the change in predicted wind is

$$
 \delta W(x)=\delta A\,x^2+\delta B\,x-\delta U/x
            =t\big(C_Ax^2-C_Bx+C_U/x\big)
$$

for alternating errors. The positive sign of the last term reflects
the decrease in the mixing numerator when $t>0$.
The expression in parentheses is exactly `OceanDesign.perturbation a c b x`.

[ErrorFactors.lean](ErrorFactors.lean) proves the identities and inequalities
above in `OceanDesign`. Its main results are `identification_bounds`,
`identification_corner`, `perturbation_eq` and `gains_strict_min`.
The functions `gain`, `eddyGain` and `mixingGain` take the endpoints
first, in the order $a,c,b$. The inverse functions take the depths in
increasing order $a,b,c$.
