# What a single positive Theis reading determines

Fix $Q,r,t>0$ and one exact positive drawdown $a$. Write $S$ for
storativity, $T$ for transmissivity and

$$
W(u)=\int_u^\infty \frac{e^{-y}}{y}\,dy,\qquad
u=\frac{r^2 S}{4Tt},\qquad a=\frac{Q}{4\pi T}W(u).
$$

Every $T>0$ is compatible with the reading for exactly one $S>0$.
Storativity has a finite, attained upper bound. With
$K=Qt/(\pi r^2a)$ the bound is

$$
\boxed{0<S\le S_{\max}=K\,p e^{-p}},
\qquad W(p)=e^{-p},\quad 0<p<1.
$$

The universal factor $p e^{-p}$ is approximately $0.2814936299569167$.
These statements concern only the exact scalar model with positive
coefficients. No additional restrictions on the coefficients are imposed.

| Fixed storativity | Number of compatible positive transmissivities |
| --- | ---: |
| $0<S<S_{\max}$ | 2 |
| $S=S_{\max}$ | 1 |
| $S>S_{\max}$ | 0 |

## Parameterization and peak

Solving the two equations at fixed $u>0$ gives

$$
T(u)=\frac{Q W(u)}{4\pi a},\qquad
S(u)=K\phi(u),\qquad \phi(u)=uW(u).
$$

Substitution recovers the same reading and similarity argument. Conversely,
every positive pair giving the reading has these coordinates. This is a
bijection from the positive half-line to all compatible pairs. Since
$W'(u)=-e^{-u}/u<0$ and $W$ decreases from infinity to zero,
$T(u)$ takes every positive value exactly once.

The derivative $\phi'(u)=W(u)-e^{-u}$ has the sign of
$e^u W(u)-1$. The comparison $0<W(u)<e^{-u}/u$ yields

$$
\frac{d}{du}\big(e^u W(u)\big)=e^u\left(W(u)-\frac{e^{-u}}{u}\right)<0.
$$

This decreasing function tends to infinity at zero and is less than
one at $u=1$. Thus $\phi$ rises strictly to its unique peak at $p$
and falls strictly afterwards. At zero the logarithmic estimate
$W(u)<-\gamma-\log u+u$ gives $uW(u)\to0$. At infinity,
$0<uW(u)<e^{-u}$ gives the same limit. Continuity and strict monotonicity
on the two branches now give the exact counts in the table.

For example, at $S=K/4$ the two similarity arguments are approximately
$0.2143487765342702284$ and $0.7889733733643988695$. The smaller
argument gives the larger transmissivity because $T=r^2 S/(4tu)$.

## Numerical enclosures

Run `python3 -IB envelope.py`. The independent rational calculation in
[envelope.py](envelope.py) gives these strict intervals.

| Quantity | Lower endpoint | Upper endpoint |
| --- | ---: | ---: |
| $p$ | 0.434818204384903760292659470139772024 | 0.434818204384903760292659470139772025 |
| $p e^{-p}$ | 0.281493629956916738147288566056610787 | 0.281493629956916738147288566056610788 |
| Smaller root at level $1/4$ | 0.214348776534270228418568 | 0.214348776534270228418569 |
| Larger root at level $1/4$ | 0.788973373364398869537970 | 0.788973373364398869537971 |

For positive $y$, Taylor's theorem bounds $e^{-y}$ below by each odd
partial sum and above by the next even sum. After division by $y$, the
integral of a degree-$n$ polynomial approximation on $[b,c]$ is

$$
\log(c/b)+\sum_{k=1}^n\frac{(-1)^k(c^k-b^k)}{k\,k!}.
$$

The script uses orders 43 and 44 on $[u,1]$, then 445 and 446 on
$[1,100]$. The remaining tail is strictly between zero and
$(3/8)^{100}/100$ by the upper comparison and $e>8/3$.
Logarithm arguments are reduced by powers of two to $v\in[1,2]$.
With $z=(v-1)/(v+1)$, truncating the series for $2\operatorname{atanh}z$
after $N$ terms has error at most
$2z^{2N+1}/((2N+1)(1-z^2))$. All arithmetic is rational.

Bisection proceeds only when the enclosures prove a strict sign.
The decimal endpoints are rounded outward. At stationarity the height
is $p e^{-p}$, so monotonicity of $u e^{-u}$ on $(0,1)$ bounds the
height directly from the bracket for $p$.

## Formal scope

[Envelope.lean](Envelope.lean) uses the original `wellFunction`,
`theisVariable` and `theisDrawdown` definitions. It imports `Ratio`
for strict function bounds and divergence at zero.

| Result in `TheisEnvelope` | Theorems |
| --- | --- |
| Derivative and peak | `profile_pos`, `profile_rate`, `peak_mem`, `peak_equation`, `derivative_signs` |
| Shape and limits | `increasing`, `decreasing`, `peak_bound`, `profile_at_zero`, `profile_at_top`, `two_roots` |
| `Reading` positivity and representation | `scale_pos`, `transmissivity_pos`, `maximum_pos`, `generate`, `recover`, `parametrization` |
| `Reading` maximum and exact projections | `bound`, `unique_maximum`, `sharp_bound`, `transmissivity_decreasing`, `two_transmissivities`, `storativity_range`, `any_transmissivity` |

The Lean results use the exact stationary argument and peak. The decimal
intervals come from the separate numerical certificate.
