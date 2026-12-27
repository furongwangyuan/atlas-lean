# Recovering three ocean transport coefficients from three depths

Suppose three steady states have **distinct positive depths** and known
Ekman transports. If only the wind forcing changes, the four-term volume
balance determines all three remaining effective coefficients. The inverse
also tests their signs. With only two states, the same data can support
both zero mixing and strictly positive mixing.

## Measurements and scope

Use the [pycnocline volume balance](../../library/PhyslibExt/EarthScience/PycnoclineVolumeBalance.lean#L77-L109)
in fixed units,

$$
 A d^2+B d=W+\frac{U}{d},\qquad d>0 .
$$

For the Levermann–Griesel coefficients, $A=\gamma_n g\Delta\rho$,
$B=\gamma_{gm}$, $W=2\gamma_e$ and $U=\gamma_u$. The four terms are
volume transports. In SI units $d$ is in m, $W$ in m³/s, and $A,B,U$ in
m/s, m²/s and m⁴/s, respectively. In particular, each $W$ is a calibrated
transport. If the inputs are wind stresses, first use the specified
conversion $W=L_x\tau/(\rho f_*)$ with a positive Coriolis magnitude.

The [comparison of the two balances](Balance.lean#L26-L67) explains how the
full Nikurashin–Vallis scaling can also be read in these effective variables.
The [reduced middepth theorem](../../library/PhyslibExt/EarthScience/SouthernOceanMiddepth.lean#L77-L97)
sets $U=0$ and uses $A=\Delta b/f_3>0$, $B=K_eL_x/\ell_s\ge0$ and
$W=L_x\tau_0/(\rho_0 f_1)>0$. We use the reduced model only with those
conditions. Matching the depth coordinate across the papers is a modelling
choice.

The inverse adds a multi-state assumption. The same $A,B,U$ must apply
to all observations, even if a density contrast is sampled at different
depths. If the northern coefficient varies with depth, the inverse no longer applies.
The inverse identifies the effective products, leaving their individual
factors undetermined. If all wind transports are known only up to a
common multiplier, the same scale ambiguity affects $A,B,U$.

## Exact reconstruction

Write $0<a<b<c$ for the ordered depths $d_1,d_2,d_3$ and $W_i$ for
their corresponding wind transports. Preserve the pairs when sorting.
For $i<j$ define

$$
 m_{ij}=\frac{W_jd_j-W_id_i}{d_j^2-d_i^2},\qquad
 k_{ij}=\frac{d_j^3-d_i^3}{d_j^2-d_i^2}
       =\frac{d_i^2+d_id_j+d_j^2}{d_i+d_j}.
$$

Multiplying the balance by $d_i$ gives $W_i d_i=A d_i^3+B d_i^2-U$.
Subtracting two rows eliminates $U$, leaving $m_{ij}=A k_{ij}+B$.
The two adjacent pairs have distinct values of $k$,

$$
 D=k_{23}-k_{12}=
 \frac{(c-a)(ab+ac+bc)}{(a+b)(b+c)}>0 .
$$

Consequently the unique real solution is

$$
 A=\frac{m_{23}-m_{12}}{D},\qquad
 B=m_{12}-A k_{12},\qquad
 U=Aa^3+Ba^2-W_1a .
$$

For the converse, the formulas make the two adjacent divided-difference
equations hold. The three numbers $A d_i^3+B d_i^2-W_i d_i$ are therefore
equal and the first is $U$. Dividing each row by its positive depth
recovers every original balance.

The determinant of the matrix with rows $(d_i^3,d_i^2,-1)$ is
$(b-a)(c-a)(c-b)(ab+ac+bc)$. Repeating a depth with the same wind
duplicates an equation. Repeating it with a different wind is inconsistent.
For more than three states, fit one distinct triple and check every extra
row by substitution.

## Admissibility

1. The bare library predicate `IsBalanced` checks positive depth, conservation
   and nonnegative northern transport. With the reconstructed solution it
   holds at all three observations exactly when $A\ge0$.
2. The physical pycnocline signs additionally require $B,U,W_i\ge0$.
   For the regime with strictly positive northern removal and wind, require
   $A>0$, every $W_i>0$, and $B,U\ge0$. The examples of ambiguity use these signs.
   The reduced middepth case also requires $U=0$.
3. If positive residual inflow from the south is required, test it separately.
   Since $W_i-Bd_i=(A d_i^3-U)/d_i$, the three residuals are positive
   exactly when $A a^3>U$ in this regime.

For $A>0$ and $B,U\ge0$, $W(d)=Ad^2+Bd-U/d$ has positive derivative
$2Ad+B+U/d^2$ on $d>0$.
Wind must therefore increase with depth. This quick check is insufficient.
At depths $(1,2,3)$, winds $(5,8,9)$ give $(A,B,U)=(-1,6,0)$,
$(1,6,15)$ give $(2,-1,0)$, and $(2,9/2,28/3)$ give $(1,0,-1)$.
Each set fails a different sign test.

## Why two observations leave a free parameter

For two depths $a<b$ set $R_{12}=a^2b^2/(a+b)$. The two equations reduce to

$$
 B=m_{12}-A k_{12},\qquad U=a^2m_{12}-a W_1-R_{12} A .
$$

For $A,B,U\ge0$ the full set of possible northern coefficients is

$$
 0\le A\le A_{\max},\qquad
 A_{\max}=\min\left\{\frac{m_{12}}{k_{12}},
            \frac{a^2m_{12}-aW_1}{R_{12}}\right\},
$$

because $k_{12},R_{12}>0$. This set is empty if $A_{\max}<0$. It reduces to $A=0$
when $A_{\max}=0$, for instance at $(d,W)=(1,1),(2,2)$. In the regime requiring
$A>0$, every feasible pair admits a continuum of alternatives.
For any $0<t<A$ replace the coefficients by

$$
 (A-t,\ B+t k_{12},\ U+t R_{12}).
$$

Both balances are unchanged. The northern coefficient stays positive and
the other two increase strictly. A strict residual inflow constraint also
persists for sufficiently small $t$ if it holds initially.

For example, both triples in this table fit $(d,W)=(1,9),(2,34)$ in
fixed units. All four residual inflows are positive.

| $(A,B,U)$ | $W_1-Ba$ | $W_2-Bb$ | Predicted $W$ at $d=3$ |
| --- | ---: | ---: | ---: |
| $(8,1,0)$ | 8 | 32 | 75 |
| $(5,8,4)$ | 1 | 18 | $203/3$ |

If $U=0$ is known independently, two distinct depths suffice. Fit the
line $W_i/d_i=A d_i+B$ and check the signs. The example explains why
two observations alone cannot establish that the mixing term vanishes.

## Sharp sensitivity to errors in the wind transports

Hold the depths fixed and allow independent additive wind errors
$|e_i|\le\varepsilon$. The following are exact bounds for the algebraic
inverse, before discarding any result that fails a sign test. Since

$$
 \delta m_{ij}=\frac{d_j e_j-d_i e_i}{d_j^2-d_i^2},\qquad
 |\delta m_{ij}|\le\frac{\varepsilon}{d_j-d_i},
$$

we have $\delta A=(\delta m_{23}-\delta m_{12})/D$,
$\delta B=\delta m_{12}-k_{12}\delta A$ and
$\delta U=a^2\delta m_{12}-a e_1-R_{12}\delta A$.
The triangle inequality gives

$$
 |\delta A|\le C_A\varepsilon,\quad
 |\delta B|\le C_B\varepsilon,\quad
 |\delta U|\le C_U\varepsilon,
$$

$$
 C_A=\frac{1/(b-a)+1/(c-b)}{D}
 =\frac{(a+b)(b+c)}{(b-a)(c-b)(ab+ac+bc)},
$$

$$
 C_B=\frac{1}{b-a}+k_{12}C_A,\qquad
 C_U=\frac{ab}{b-a}+R_{12} C_A.
$$

These bounds are attained **simultaneously**. The corner
$(e_1,e_2,e_3)=(+\varepsilon,-\varepsilon,+\varepsilon)$ gives
$\delta m_{12}=-\varepsilon/(b-a)$ and
$\delta m_{23}=+\varepsilon/(c-b)$. Substitution gives
$(\delta A,\delta B,\delta U)=\varepsilon(C_A,-C_B,-C_U)$.
The opposite corner reverses the signs. Near a physical boundary, one
or both corners may fail an admissibility test.

At that same corner $\delta m_{13}=\varepsilon/(a+c)$. Computing the
last two changes from the outer pair instead, with $S=a+c$ and $P=ac$,
gives

$$
 C_B=\frac{S^2-P}{S}C_A-\frac{1}{S},\qquad
 C_U=\frac{P}{S}+\frac{P^2}{S}C_A .
$$

Thus for fixed endpoints any middle depth minimizing $C_A$ also minimizes
both other factors. Tight spacing has a cost. When $a=b-h$ and $c=b+h$
with $0<h<b$,

$$
 h^2 C_A=\frac{4b^2-h^2}{3b^2-h^2}\longrightarrow\frac{4}{3}
 \qquad(h\downarrow0).
$$

This calculation holds the depths exact. See [Sensitivity.md](Sensitivity.md)
for the separate problem of changes in a balanced depth.

## An SI example and reproducible checks

Retain the coefficients of the [rounded example](Balance.lean#L156-L167) with
$A=100$, $B=5000$, $U=5\times10^8$ in SI units and vary the wind.
The following are synthetic data generated by the balance. For the stress
conversion take $L_x=5\times10^6$ m, $\rho=1000$ kg/m³ and $f_*=10^{-4}$ s⁻¹.

| Depth (m) | Wind transport (m³/s) | Stress (Pa) if $W=5\times10^7\tau$ in SI units |
| ---: | ---: | ---: |
| 200 | 2,500,000 | 0.05 |
| 250 | 5,500,000 | 0.11 |
| 400 | 16,750,000 | 0.335 |

The first two observations also admit $(91,8050,550000000)$, with all
three coefficients strictly positive. At 400 m this alternative requires
16,405,000 m³/s, so the third observation rules it out. These numbers
illustrate identifiability and do not estimate an ocean parameter from
measured data.

Run `python3 -IB identification.py`. The [script](identification.py)
checks the divided differences against Cramer's rule using rational
arithmetic. It tests the strict and boundary signs, repeated depths,
both examples and all eight wind-error corners on eight configurations.

[Identification.lean](Identification.lean) covers the algebraic equivalence,
the library predicate, the coefficient sign test with winds checked separately,
the two-depth family and example, and the sharp northern error bound.
The simultaneous bounds for $B,U$ and the design implication are analytic
consequences proved above.
