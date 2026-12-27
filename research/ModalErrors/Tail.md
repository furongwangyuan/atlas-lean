# How many odd modes suffice?

Retaining 21 odd harmonics, through mode 41, puts three relative losses
below 1%. Retaining 20 fails. The same criterion applies to the missing
bending energy of the parabolic beam, the missing slope energy of the
plucked string and the loss of string displacement at the midpoint.
A 1% bound on the relative $L^2$ error in the string slope or beam
curvature requires 2,027 odd harmonics.

## The common tail

Retain $m$ odd modes $n=1,3,\ldots,2m-1$. Put

$$
 T_m=\sum_{j=m}^\infty\frac{1}{(2j+1)^2},\qquad
 E_m=\frac{8T_m}{\pi^2}.
$$

The [odd part of the Basel sum](Normalization.lean) is $T_0=\pi^2/8$.
For the unit beam $f(x)=x(x-1)/10$ and the length-two string
$g(x)=\min(x,2-x)/10$, the sine coefficients at each positive odd index $n$ are

$$
 b_n=-\frac{4}{5(n\pi)^3},\qquad
 c_n=\frac{4\sin(n\pi/2)}{5(n\pi)^2}.
$$

The even coefficients vanish. Use $f_m,g_m$ for the retained profiles.
The beam sine modes have squared norm $1/2$. The string sine and
positive cosine modes have squared norm $1$. Integrating by parts gives
the coefficients $-(n\pi)^2 b_n$ for $f''$ in the sine basis and
$(n\pi/2)c_n$ for the weak derivative $g'$ in the cosine basis.
The two linear pieces of the string agree at the corner, so the interior
boundary terms cancel. Finite projection and direct integration give

| Quantity | Full value | Omitted part |
| --- | ---: | ---: |
| Beam squared curvature norm | $1/25$ | $8T_m/(25\pi^2)$ |
| String squared slope norm | $1/50$ | $4T_m/(25\pi^2)$ |
| String midpoint displacement | $1/10$ | $4T_m/(5\pi^2)$ |

The first two omissions equal the squared norms of the derivative errors.
Energy prefactors such as half the bending stiffness or half the tension
cancel from the ratios when positive and constant. The last row uses
$\sin^2(n\pi/2)=1$ for every retained mode. Each relative omission is
$E_m$, whereas the two relative derivative errors in $L^2$ are
$\sqrt{E_m}$. These statements concern the given initial profiles.

## A rational bound of arbitrary order

For $x>0$ start from $(P_{-1},Q_{-1})=(0,1)$ and $(P_0,Q_0)=(2,2x)$.
For either polynomial sequence $X=P,Q$ set

$$
 X_n(x)=2(2n+1)x X_{n-1}(x)+n^4 X_{n-2}(x),\qquad
 R_n(x)=\frac{P_n(x)}{4Q_n(x)}.
$$

The recurrence applies for $n\ge1$. For **every** integer $m\ge1$ and
$k\ge0$,

$$
 R_{2k+1}(m)<T_m<R_{2k}(m),\qquad
 R_{2k}(m)-R_{2k+1}(m)=
 \frac{((2k+1)!)^4}{2Q_{2k}(m)Q_{2k+1}(m)}.
$$

Only the cutoff and the chosen approximation order enter the computation.
No sum over retained modes is required.

### Why the signs hold

The key identity is the exact one-step residual

$$
 R_n(x)-R_n(x+1)-\frac{1}{(2x+1)^2}
 =\frac{(-1)^n((n+1)!)^4}{(2x+1)^2 Q_n(x)Q_n(x+1)}.
$$

Here is a direct polynomial proof. Let $U_n(x)$ be the column $(P_n,Q_n)$,
$M_n(x)=[U_n(x),U_{n-1}(x)]$ and $d_n=(-1)^n(n!)^4$. Write

$$
 C(x)=\begin{pmatrix}0&(2x+1)^2\\-(2x+1)^2&-4\end{pmatrix}.
$$

The following four scalar identities propagate together,

$$
 M_n(x)^{\mathsf T}C(x)M_n(x+1)=d_n
 \begin{pmatrix}
 4(n+1)^4 & 2((2x-n)^2+(n+1)^2)\\
 -2((2x+n+2)^2+(n+1)^2) & -4
 \end{pmatrix}.
$$

The seeds give the case $n=0$. For the induction step multiply the
previous identity on the left by $D_n(x)^{\mathsf T}$ and on the right
by $D_n(x+1)$, where

$$
 D_n(x)=\begin{pmatrix}2(2n+1)x&1\\n^4&0\end{pmatrix}.
$$

Expanding the entries with $d_n=-n^4d_{n-1}$ gives the displayed matrix.
Its upper left entry is the residual after clearing denominators.
The determinant $\det M_n(x)=2d_n$ follows by the same recurrence and
yields the exact width.

Positive coefficients give $Q_n(x)>0$ and $0\le xP_n(x)\le Q_n(x)$.
Thus $R_n(x)\to0$ as $x\to\infty$ for every fixed order. The series
defining $T_m$ converges by comparison with a telescoping difference.
Consequently $(-1)^n(R_n(m)-T_m)$ decreases strictly to zero as $m$
increases. This proves both strict bounds.

### A small fixed cost and a signed expansion

The script uses orders 4 and 5. Since their positive denominator
polynomials have leading terms $30240x^5$ and $665280x^6$, the width
is strictly less than $25/(4851m^{11})$. For more precision at a small
cutoff, include a short exact prefix of $r$ omitted terms and bound
$T_{m+r}$. This reduces the width to below $25/(4851(m+r)^{11})$.

There is also a simpler expression with a signed remainder. Let

$$
 S(m)=\frac1{4m}-\frac1{48m^3}+\frac7{960m^5}
      -\frac{31}{5376m^7}+\frac{127}{15360m^9}.
$$

Then for every $m\ge1$,

$$
 0<S(m)-T_m<\frac{2555}{135168m^{11}}.
$$

Indeed $S-R_4$ multiplied by $107520m^9\cdot4Q_4$ equals
$43418760m+178812000m^3$. The difference
$R_5-(S-2555/(135168m^{11}))$ multiplied by $4730880m^{11}\cdot4Q_5$
equals $18108562500+436921884000m^2+649248160320m^4$.
Both certificates are positive.

## Minimum counts for a prescribed tolerance

For $0<\varepsilon<1$ seek the smallest $m$ with $E_m\le\varepsilon$.
Orders 0 and 1 give

$$
 \frac{2}{\pi^2(m+1/(12m))}<E_m<\frac{2}{\pi^2 m}.
$$

Set $s=2/(\pi^2\varepsilon)$. The ceiling of $s$ passes, and every
positive integer $m\le s-1$ fails. The zero-mode approximation also
fails. Thus only the positive floor or the ceiling can be minimal.
For instance at a tolerance of $0.1$ the floor 2 already passes.

| Relative loss allowed | Minimum retained odd modes | Highest retained index |
| --- | ---: | ---: |
| $10^{-1}$ | 2 | 3 |
| $5\cdot10^{-2}$ | 5 | 9 |
| $10^{-2}$ | 21 | 41 |
| $10^{-3}$ | 203 | 405 |
| $10^{-4}$ | 2,027 | 4,053 |
| $10^{-6}$ | 202,643 | 405,285 |
| $10^{-9}$ | 202,642,368 | 405,284,735 |
| $10^{-12}$ | 202,642,367,285 | 405,284,734,569 |

[tail.py](tail.py) brackets $\pi$ by consecutive alternating sums for
$\pi/4=\arctan(1/2)+\arctan(1/3)$. The addition formula and the acute
angle range give this identity. All subsequent comparisons use rational
arithmetic. Each entry passes at the stated count and fails at its
predecessor. If the configured precision cannot separate a threshold,
the script reports the failure.

## Verification

[Tail.lean](Tail.lean) proves summability, strict decrease, convergence
to zero, the recurrence identities, all-order strict enclosures, the
exact width and the signed five-term expansion. The order-4 width
corollary, physical interpretation and floor-or-ceiling decision rule
are derived above. The displayed counts use the exact script.

Run `python3 -IB tail.py`. It checks the polynomial identities through
order 32 at $2n+4$ distinct positive integers per order. This exceeds their
degree bound $2n+3$. It independently checks the first 256 enclosures by
subtracting retained terms from an interval for $\pi^2/8$. It also tests
both sides of 32 narrow thresholds and counts up to a tolerance of
$10^{-24}$.
