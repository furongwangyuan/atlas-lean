# Recovering the Theis argument from two readings

In the constant-rate similarity model, a positive drawdown is a common positive factor times the well function

$$
 W(u)=\int_u^\infty \frac{e^{-y}}{y}\,dy,\qquad u>0.
$$

For two readings with the same model parameters, order them by increasing $r^2/t$. The ratio of the larger similarity argument to the smaller is the known factor $k=(r_2^2/t_2)/(r_1^2/t_1)>1$. If the arguments are $u,ku$ and the corresponding drawdowns are $a,b$, then

$$
 q=\frac ba=G_k(u),\qquad G_k(u)=\frac{W(ku)}{W(u)}.
$$

The drawdowns have units of length. The quantities $u,k,q$ are dimensionless. [Ratio.lean](Ratio.lean#L235-L245) proves that for fixed $k>1$ there is exactly one $u>0$ for every $0<q<1$. At equal arguments the ratio is identically one and cannot identify $u$.

## Two bounds and strict decrease

The imported well function has derivative $W'(u)=-e^{-u}/u$ and tends to zero at infinity. Differentiate two comparison functions,

$$
 \begin{aligned}
 \left(W(u)-\frac{e^{-u}}u\right)' &= \frac{e^{-u}}{u^2},\\
 \left(\frac{e^{-u}}{u+1}-W(u)\right)' &=\frac{e^{-u}}{u(u+1)^2}.
 \end{aligned}
$$

Both derivatives are positive. Both functions tend to zero, so both are negative on the positive axis. Hence [the strict bounds](Ratio.lean#L63-L91) are

$$
 \frac{e^{-u}}{u+1}<W(u)<\frac{e^{-u}}u .
$$

Write $A(u)=e^u W(u)$. The upper bound gives $A'(u)=A(u)-1/u<0$, and the lower one gives $(uA(u))'=(1+u)A(u)-1>0$. Comparing $u$ with $ku$ in each inequality yields

$$
 \frac{e^{-(k-1)u}}k < G_k(u)<e^{-(k-1)u}<1.
$$

The upper bound also fixes the sign in the [quotient derivative](Ratio.lean#L155-L183),

$$
 G_k'(u)=\frac{W(ku)e^{-u}-e^{-ku}W(u)}{uW(u)^2}<0 .
$$

Thus $G_k$ is continuous and strictly decreasing. Its limit at infinity is zero. At the other end, $W(u)+\log u$ has positive derivative $(1-e^{-u})/u$. Consequently

$$
 0<W(u)-W(ku)<\log k,\qquad 1-\frac{\log k}{W(u)}<G_k(u)<1 .
$$

The imported estimate $W(u)>-\gamma-\log u$, with $\gamma$ the Euler–Mascheroni constant, gives $W(u)\to\infty$ as $u\downarrow0$. The [limit at zero](Ratio.lean#L195-L233) is therefore one. Neither limit occurs at a positive finite argument.

## A positive bracket for inversion

For $q=G_k(u)$ the bounds above imply the [strict bracket](Ratio.lean#L249-L274)

$$
 \max\left\{
 \exp\left(-\gamma-\frac{\log k}{1-q}\right),
 -\frac{\log(kq)}{k-1}
 \right\}<u<-\frac{\log q}{k-1}.
$$

The exponential lower bound follows from $(1-q)W(u)<\log k$ and $W(u)>-\gamma-\log u$. It remains positive even when $kq\ge1$. Both endpoints can therefore be used in bisection on the logarithmic argument. For a trial value $m$, a ratio above $q$ places the solution to the right of $m$.

For $k=2$ the following synthetic examples illustrate the bracket. Displayed values are rounded.

| Generating $u$ | Ratio $q$ | Lower bound | Upper bound |
| ---: | ---: | ---: | ---: |
| 0.01 | 0.830799 | 0.009337 | 0.185367 |
| 0.5 | 0.391915 | 0.243562 | 0.936709 |
| 4 | 0.009966 | 3.915413 | 4.608560 |

## Sharp conditioning in the logarithm of the ratio

[Conditioning.lean](Conditioning.lean#L191-L217) gives a uniform absolute error bound on the recovered argument,

$$
 |u-v|\le\frac{|\log G_k(u)-\log G_k(v)|}{k-1}.
$$

Equality holds only for identical arguments. No smaller nonnegative constant works, even if the first argument is fixed. For example, if both pairs of readings yield valid ratios at the same $k$, changes in their two log readings bounded by $\eta_1,\eta_2$ imply an argument change at most $(\eta_1+\eta_2)/(k-1)$ by the triangle inequality. The deterioration as $k$ approaches one is explicit. This controls absolute error in $u$ and uses logarithmic measurement errors.

### Proof of the slope estimate

Define $b_*(u)=(\sqrt{1+4/u}-1)/2$. This positive root satisfies $b_*(1+b_*)=1/u$. Implicit differentiation gives $b_*'=-1/[u^2(2b_*+1)]$. Substitution shows

$$
 \left(W-e^{-u}b_*\right)'=\frac{e^{-u}b_*^4}{2b_*+1}>0.
$$

The difference tends to zero at infinity. Thus $A<b_*$ and $uA(1+A)<1$. The [quadratic comparison](Conditioning.lean#L28-L100) allows a sign test for $J(u)=e^{-u}/W(u)-u$,

$$
 J'(u)=\frac{e^{-2u}-uW(u)(e^{-u}+W(u))}{uW(u)^2}>0.
$$

Now the [shifted log ratio](Conditioning.lean#L127-L165) decreases strictly because

$$
 \frac{d}{du}\left(\log G_k(u)+(k-1)u\right)
 =\frac{J(u)-J(ku)}u<0.
$$

For $v>u$ this gives the left side of the following inequality. The two exponential ratio bounds give the right side.

$$
 (k-1)(v-u)<\log G_k(u)-\log G_k(v)<(k-1)(v-u)+\log k .
$$

Dividing by $v-u$ and letting $v$ grow proves sharpness. [The finite witness](Conditioning.lean#L168-L217) for any proposed constant $0<c<1/(k-1)$ takes $v=u+\log k/(1/c-(k-1))$. The upper bound then implies $c(\log G_k(u)-\log G_k(v))<v-u$.

## Independent numerical replay

Run `python3 -IB ratio.py` in this directory. The [standard-library script](ratio.py) evaluates the convergent expansion using decimal arithmetic. It estimates $\gamma$ from that same expansion at 400, where the omitted $W(400)$ is below $10^{-176}$. For an independent check it substitutes $y=u e^s$ in the integral to obtain

$$
 e^u W(u)=\int_0^\infty \exp(-u(e^s-1))\,ds .
$$

Two resolutions of composite Simpson quadrature with extrapolation check 39 arguments to relative tolerance $10^{-11}$. Truncating the transformed interval at $\log(1+70/u)$ omits less than $e^{-70}/(u+70)$. The script recovers 35 synthetic inputs by geometric bisection, checks 105 ordered secants and tests four witnesses against smaller inverse constants. The reported bracket widths refer to numerical bisection in decimal arithmetic. The formal proofs establish the analytic inequalities independently of these checks.
