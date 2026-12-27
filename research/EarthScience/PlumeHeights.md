# Enclosing the neutral and maximum plume heights

For the rising branch in [Plume.md](Plume.md), the neutral level occurs
when the signed buoyancy flux vanishes. At the maximum height the speed
tends to zero. These criteria differ because the plume retains positive
vertical momentum at the neutral level.

Set $L=(F/N^3)^{1/4}$. For $\alpha=1/8$, the outward-rounded calculation
in [plume_heights.py](plume_heights.py) gives the following intervals.

| Quantity | Lower bound | Upper bound |
| --- | ---: | ---: |
| Neutral height divided by $L$ | 2.935238721132541766 | 2.935238721132541767 |
| Height above neutral divided by $L$ | 0.928738236701235166 | 0.928738236701235167 |
| Maximum height divided by $L$ | 3.863976957833776933 | 3.863976957833776934 |
| Fraction of the rise above neutral | 0.240358119842905189 | 0.240358119842905190 |

The intervals describe this idealized system with a constant entrainment
parameter. Their widths quantify numerical uncertainty in the integrals.
They say nothing about uncertainty in a measured flow or the suitability
of this model for a particular plume. The calculation below is analytic
and uses integer interval arithmetic. The separate Lean scaling result
in [Entrainment.lean](Entrainment.lean) compares supplied rising branches.

## Two nonsingular integrals

In terms of normalized buoyancy flux $f=B/F$, the dimensionless
height reached on the way from 1 to $f$ is

$$
 \frac{z(f)}{L}=\int_f^1\frac{dy}{\sqrt{4\alpha\sqrt\pi\,J(y)}},
 \qquad J(y)=\int_y^1(1-s^2)^{1/4}\,ds.
$$

Thus $z(0)$ is the neutral height and $z(-1)$ is the maximum height.
For $0\le x\le1$ set

$$
 C=\frac45\,2^{1/4},\qquad
 J(1-x)=C x^{5/4}(1-B_*(x)),\qquad R=1-B_*(1).
$$

Here $B_*$ denotes a power series and is distinct from the buoyancy flux.
Expanding $(1-x/2)^{1/4}=1-\sum_{j\ge1}c_jx^j$ in the integrand
$(2x)^{1/4}(1-x/2)^{1/4}$ gives

$$
 c_1=\tfrac18,\qquad c_j=c_{j-1}\frac{4j-5}{8j}\quad(j\ge2),
 \qquad B_*(x)=\sum_{j\ge1}\frac{5 c_j}{4j+5}x^j.
$$

These series converge absolutely on $[0,1]$ by the ratio test. Reflection
gives $J(-1+x)=2CR-J(1-x)$. Use $x=t^8$ on the way to neutral and
$x=t^4$ above neutral. Write $P=\sqrt{4\sqrt\pi\,C}$. The two
dimensionless quantities, multiplied by $\sqrt\alpha$, become

$$
 h_+=\frac8P\int_0^1\frac{t^2\,dt}{\sqrt{1-D_+(t)}},
 \qquad D_+(t)=B_*(t^8),
$$

$$
 h_-=\frac4{P\sqrt{2R}}\int_0^1\frac{t^3\,dt}{\sqrt{1-D_-(t)}},
 \qquad D_-(t)=\frac{t^5}{2R}(1-B_*(t^4)).
$$

The factor $t^2$ in $h_+$ absorbs the original source singularity.
The upper endpoint in $h_-$ needs no truncation.

## Coefficients and tail control

For $D=\sum_{j\ge1}d_jt^j$, write
$G=(1-D)^{-1/2}=\sum_{k\ge0}g_k t^k$. From
$2(1-D)G'=D'G$ we obtain

$$
 g_0=1,\qquad
 g_k=\frac1{2k}\sum_{j=1}^k(2k-j)d_j g_{k-j}.
$$

Only the coefficients $d_j$ with $j\le k$ enter this expression.
For the constant $R$, omitting the terms of $B_*(1)$ above degree
$J_0$ incurs an error at most $2^{-J_0}$ because
$0<5c_j/(4j+5)<2^{-j}$. The code rounds that uncertainty outwards.

For a series $D$ let $\|D\|_\rho=\sum|d_j|\rho^j$ at
$\rho=21/20$. Positivity gives
$B_*(x)\le 1-(1-x/2)^{1/4}$ for $0\le x<2$. Consequently

$$
 R>5/6,\quad \|D_+\|_\rho=B_*(\rho^8)<1/3,\quad
 \|D_-\|_\rho=\frac{\rho^5(1+B_*(\rho^4))}{2R}
 <\frac{\rho^5(5/4)}{2(5/6)}<24/25.
$$

The plus sign in this last numerator accounts for all negative
coefficients of the overshoot series. The inequalities follow by taking
fourth powers of positive rationals and are checked by the script.
The binomial series of $(1-z)^{-1/2}$ has nonnegative coefficients.
Absolute convergence and the product inequality for the norm therefore
give $\|G\|_\rho\le (1-\|D\|_\rho)^{-1/2}\le5$. In particular, for
$p=3$ or $p=4$,

$$
 \left|\int_0^1 t^{p-1}G(t)\,dt-\sum_{k=0}^m\frac{g_k}{k+p}\right|
 \le\frac{5}{(m+1+p)\rho^{m+1}}.
$$

Run `python3 -IB plume_heights.py`. The script uses the integer intervals
and bound on $\pi$ from [enclosures.md](enclosures.md). It evaluates
degrees 512 and 1024 independently, checks nesting and reports the
higher-degree result. At any other positive $\alpha$, the maximum height
is $(h_++h_-)L/\sqrt\alpha$, where

$$
 1.366122154616415038\le h_++h_-\le1.366122154616415039 .
$$
