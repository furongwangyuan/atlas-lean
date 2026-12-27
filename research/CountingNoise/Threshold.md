# A sharp efficiency cutoff for integer counts

Suppose a detector independently records each event with probability $0<p\le1$. Write $M>0,V$ for the measured mean and variance and $m,v$ for the source moments. The source is allowed to be any finitely supported distribution on nonnegative integers. The question is whether some such law can reproduce the two measured moments. There is no assumption of Poisson noise.

## One observed law, many explanations

Take the observed probabilities on counts $0,1,2$ to be $1/6,2/3,1/6$. The mean is 1 and the variance is $1/3$. The [variance-only test](Bounds.md) permits every $p\ge 2/3$. At $p=3/4$ the reconstructed mean is $4/3$ and the variance is $4/27$, below the integer minimum $2/9$. No source count distribution can have those moments.

[Histogram.lean](Histogram.lean) proves a stronger statement. Even if the entire observed generating polynomial is known, the exact compatible range is

$$
 \frac{1+\sqrt{1/3}}{2}\le p\le 1.
$$

The lower endpoint lies strictly between 0.788675134594812882 and 0.788675134594812883. For every efficiency in this interval, the following three probabilities give a source law with exactly the same recorded histogram.

$$
 w_0=1-\frac1p+\frac{1}{6p^2},\qquad
 w_1=\frac1p-\frac{1}{3p^2},\qquad
 w_2=\frac{1}{6p^2}.
$$

| Efficiency | Source probabilities at 0, 1 and 2 | Outcome |
| --- | --- | --- |
| $3/4$ | The constant coefficient is $-1/27$ | Impossible |
| $4/5$ | $1/96,\ 35/48,\ 25/96$ | All three probabilities are positive |
| $1$ | $1/6,\ 2/3,\ 1/6$ | The source and observation agree |

For necessity, write the observed polynomial as $G$ and a proposed finite source polynomial as $F$. The equality $F(1+p(z-1))=G(z)$ determines $F(x)=G(1+(x-1)/p)$ for every real $x$. Every finite probability law satisfies $0\le F(0)\le F(1/2)$. The second inequality gives $p\ge1/4$ and the first requires $6p^2-6p+1\ge0$, leaving exactly the upper interval. This argument places no prior degree limit on $F$. For sufficiency, direct substitution of the three coefficients above recovers $G$. Agreement of the moment cutoff and the full polynomial cutoff is specific to this example.

## General criterion using two measured moments

For each fixed $p$, [thinning](Thinning.md) gives $M=pm$ and $V=p^2v+p(1-p)m$. Two useful coordinates are

$$
 c=\frac{V-M+M^2}{M^2}=\frac{v-m+m^2}{m^2},\qquad t=\frac{p}{M}=\frac1m.
$$

Thus $c$ is invariant and only $t$ changes when efficiency varies. The [finite-law criterion](Lattice.md) gives the following necessary and sufficient inequalities in [Model.lean](Model.lean).

$$
 t\ge 1-c,\qquad
 T_j(t)=2jt-j(j+1)t^2\le c\quad\text{for every integer }j\ge0.
$$

The first inequality is exactly $v\ge0$. The others enforce integer-valued support. Three cases settle the question.

1. If $c<0$, the inequality for $j=0$ is violated.
2. If $c\ge1$, every positive efficiency through 1 works for the two moments. Each parabola is bounded above by $j/(j+1)$.
3. For $0\le c<1$, put $n=\lfloor1/(1-c)\rfloor$. The feasible efficiencies in a calibration window $[\ell,h]\subset(0,1]$ are exactly $[\max(\ell,Mt_*),h]$, empty if the lower endpoint exceeds $h$, where

$$
 t_*=\frac{n+\sqrt{n^2-n(n+1)c}}{n(n+1)}.
$$

The formula includes $c=0$. It requires $t_*=1$ there, as expected when only zero and one can occur. The case of zero measured mean is discussed in [Bounds.md](Bounds.md) separately.

### Why one integer suffices

[Cutoff.lean](Cutoff.lean) proves the reduction. The definition of $n$ gives $1/(n+1)\le 1-c\le 1/n$. The displayed $t_*$ is the larger root of $T_n(t)=c$ and lies in $[1/(n+1),1/n]$. On $t\ge 1-c$, the parabola is on its decreasing side. Its inequality requires $t\ge t_*$. Conversely,

$$
 t_*-(1-c)=(1-nt_*)((n+1)t_*-1)\ge0.
$$

For $j<n$, the global maximum $j/(j+1)$ is at most $(n-1)/n\le c$. For $j>n$ and $t\ge t_*$ use

$$
 T_n(t)-T_j(t)=(j-n)t((j+n+1)t-2)\ge0.
$$

This leaves no additional constraint. The gain over the nonnegative-variance test is strict whenever $1/(1-c)$ is not an integer. At an integer it is zero. A prior calibration interval can mask this improvement if its own lower limit is already high enough.

### Independent arithmetic checks

Run `python3 -IB threshold.py` in this directory. The [program](threshold.py) tests the radical inequality by checking its sign before squaring. It compares that criterion with direct reconstruction and the adjacent-integer floor. Of 45,264 rational candidates in the deterministic grid, 34,079 were feasible and 598 were ruled out by the integer constraint alone. These counts describe this grid only. Pass integer, fraction or exact decimal string inputs to preserve rational endpoints. A separate regression checks $M=3,V=1,p=7/10$ with mixed input types. Probabilities $5/7,2/7$ on counts 4 and 5 produce these two measured moments exactly. The program also checks 460 exact boundaries for deterministic sources and inverts the example histogram at 1,000 candidate efficiencies using exact fractions.
