# Two strip heights for the Euclidean travelling salesman problem

**The choice $h=26/15$ gives a strictly smaller strip coefficient than $h=\sqrt 3$.** Both values round to $0.92116$ at five decimal places. The difference first becomes apparent at higher precision.

| Quantity | Strict lower bound | Strict upper bound |
| --- | ---: | ---: |
| $C(\sqrt 3)$ | 0.921160265971474 | 0.921160265971489 |
| $C(26/15)$ | 0.921159349248753 | 0.921159349248768 |
| $C(\sqrt 3)-C(26/15)$ | 0.000000916722707 | 0.000000916722736 |

The sentence after [Eq. (1) in Yu and Carlsson, §2, p. 3](https://optimization-online.org/wp-content/uploads/2023/06/A-new-upper-bound-of-the-Euclidean-TSP-constant.pdf#page=3) identifies $\sqrt 3$ as a minimizing height. The comparison rules out that exact assertion for the displayed expression. Their numerical value at $\sqrt 3$ is correct to the stated precision. This note leaves the optimal height open. It makes no claim about the authors' separate Theorem 2, supplies no proof of a bound on the optimal tour constant, and claims no priority. This independent calculation was developed with Codex.

## Which coefficient?

[Page 2](https://optimization-online.org/wp-content/uploads/2023/06/A-new-upper-bound-of-the-Euclidean-TSP-constant.pdf#page=2) uses strips of height $h/\sqrt n$. In the limiting model, the horizontal gap multiplied by $h\sqrt n$ has the unit exponential law. Let $Z$ have this law and let $D$ be the absolute difference of two independent uniform variables on $[0,1]$, independent of $Z$. Its density is $2(1-d)$. In units of $1/\sqrt n$, the two displacements are $Z/h$ and $hD$. Thus, for $A=h^2$,

$$
C(h)=\frac{1}{h}\int_0^\infty e^{-z} F(z)\,dz,\qquad
F(z)=2\int_0^1 (1-d)\sqrt{z^2+A^2d^2}\,dd.
$$

The exponential gap is a limiting assumption. This calculation compares two instances of Eq. (1) directly. Substituting $x=z/h$ and $y=hd$ also recovers [Steinerberger's integral on p. 28](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/AD15E7186A22C238FE475443980FEDEE/S0001867800007680a.pdf/new-bounds-for-the-traveling-salesman-constant.pdf#page=2) at $h=\sqrt 3$.

For $z>0$ put $R=\sqrt{z^2+A^2}$. Integrate the two terms with weights $1$ and $d$ separately. The first doubled integral is $R+(z^2/A)\log((A+R)/z)$. The second is $2(R^3-z^3)/(3A^2)$. Their difference is

$$
F(z)=\frac{(A^2-2z^2)R+2z^3+3Az^2\log((A+R)/z)}{3A^2}.
$$

## Error bounds

Since $0\le F(z)\le z+A/3$, the omitted integrals before division by $h$ are bounded by $\delta(\delta+A/3)$ on $[0,\delta]$ with $\delta=2^{-64}$ and by $e^{-64}(65+A/3)$ on $[64,\infty)$.

On each panel $[L,2L]$ for $L=2^j$, $-64\le j\le5$, use composite Simpson quadrature with 4096 equal steps of length $s=L/4096$. Write $r=\sqrt{z^2+b^2}$ for $b=Ad$. The first four derivatives of $r$ in $z$ are

$$
z/r,\quad b^2/r^3,\quad -3zb^2/r^5,\quad 3b^2(4z^2-b^2)/r^7.
$$

Their magnitudes are bounded uniformly in $d$ by $1,1/L,3/L^2,12/L^3$. Averaging against the probability density preserves these bounds. The product rule bounds the fourth derivative of $e^{-z}F(z)$ in magnitude by

$$
B_L=e^{-L}\left(2L+A/3+4+6/L+12/L^2+12/L^3\right).
$$

The absolute Simpson error on this panel is at most $Ls^4 B_L/180$. Both endpoint omissions are nonnegative. Only the Simpson bound must be added on both sides.

## Reproduction

Run `python3 -IB strip.py` in this directory with Python 3.8 or later. [The script](strip.py) uses integers and fractions throughout. It brackets the final factor $1/h$ by reciprocating bounds for $h$, obtained with integer square roots. It checks the strict printed inequalities, ordering and rounding.

One fixed-point unit is $1/S$, with $S=225\cdot2^{120}$. Both squared heights and every grid point lie on this grid.

- Bound $e^{-s}$ by its degree 27 and 28 Maclaurin sums. Repeated squaring gives $e^{-L}$. Advance one step by multiplication. Round every lower product down and every upper product up.
- Round $R$ down and up using integer square root. Reverse the endpoints for a negative coefficient of $R$. Using the lower root in the logarithm costs at most one unit, since $A+R$ stays above one.
- Reduce the logarithm to $k\log 2+\log u$ with $1\le u\le2$. For $t=(u-1)/(u+1)$ use $2\sum_{i=0}^{47}t^{2i+1}/(2i+1)$. The remaining positive tail is at most $2(1/3)^{97}/(97(1-1/9))<1/S$.
- Round $t$ downward and square it, again rounding down. The square loses less than two units. Each successive odd power loses less than two units by induction, since $2/9+2/3+1<2$. Each rounded term then loses less than five units. The script allows $48\cdot5+1$ units per reduced logarithm, including each copy of $\log 2$.

For either height the single-sided Simpson error is below $7.117\cdot10^{-15}$ after scaling. The width from numerical enclosures, including the final scaling, is at most $10^{-27}$. The origin and tail contribute at most $3.133\cdot10^{-20}$ and $7\cdot10^{-27}$ respectively. The script checks that the internal width equals twice the Simpson radius plus those three widths. Rounding the displayed endpoints outward adds less than $10^{-15}$ on each side.

The comparison concerns the 14-page [Optimization Online preprint](https://optimization-online.org/wp-content/uploads/2023/06/A-new-upper-bound-of-the-Euclidean-TSP-constant.pdf) by Julien Yu and John Gunnar Carlsson. The PDF checked has SHA-256 `61f08bc66a4b7d3324448b686a966fa1ae1743c8b273623601f15b360a3b5bd8`.
