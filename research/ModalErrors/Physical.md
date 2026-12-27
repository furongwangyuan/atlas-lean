# The same relative squared error on two physical intervals

Let $P_M$ and $B_M$ be the [signed partial sums](Profile.md) for the string and beam. For $M\ge0$ let

$$
 k_j=\frac{(2j+1)\pi}{2},\qquad
 S_M(y)=\sum_{j=0}^{M-1}\frac{2\sin k_j}{k_j}\cos(k_jy),\qquad
 D_M=\int_0^1(1-S_M(y))^2\,dy .
$$

Here $S_M$ and $D_M$ are [the optimal projection and its squared error](Loss.lean) for the first $M$ odd modes. The [coefficient identities](Coefficients.lean) fix the signs of the partial sums. The full physical errors are

$$
 \int_0^2\left(g'(x)-P_M'(x)\right)^2\,dx=\frac{D_M}{50},
 \qquad
 \int_0^1\left(f''(t)-B_M''(t)\right)^2\,dt=\frac{D_M}{25}.
$$

The two initial profiles are $g(x)=\min(x,2-x)/10$ and $f(t)=t(t-1)/10$ on their respective intervals.

## Derivative identities

For $0\le y\le1$, [differentiating the finite sums](Physical.lean#L35-L92) gives

$$
 S_M(y)
 =10P_M'(y)=-10P_M'(2-y)
 =5B_M''\left(\frac{1-y}{2}\right)
 =5B_M''\left(\frac{1+y}{2}\right).
$$

Each string derivative supplies a factor $k_j$ to its sine amplitude. Reflection changes the sign because $\cos(k_j(2-y))=-\cos(k_jy)$. For the beam, the quarter-period identity gives $B_M'(t)=-P_M(1+2t)$. The chain rule contributes the factor two in $B_M''(t)=-2P_M'(1+2t)$. Reflection and evenness of $S_M$ now give both beam identities. These equalities of trigonometric polynomials hold for every real $y$.

## Integration and normalization

On the left and right open halves of the string, $g'$ is $1/10$ and $-1/10$, respectively. Use $x=y$ on the left and $x=2-y$ on the right. Each squared error integral is $D_M/100$. The [integral proof](Physical.lean#L119-L177) compares values on the open intervals, so it needs no derivative of $g$ at the corner. The piecewise slope also represents the weak first derivative since the two profiles meet continuously.

On the unit beam, $f''=1/5$. Using $t=(1-y)/2$ and $t=(1+y)/2$, each half contributes $D_M/50$ after the factor $1/2$ from the length change. This gives the [full beam integral](Physical.lean#L181-L201) including both halves.

The exact derivative norms squared are $1/50$ for the string and $1/25$ for the beam. Dividing each error integral by its own reference norm squared yields the [common relative squared error](Physical.lean#L205-L221)

$$
 D_M=10A_M=1-\frac8{\pi^2}\sum_{j=0}^{M-1}\frac1{(2j+1)^2},
 \qquad A_M=g(1)-P_M(1).
$$

Here $A_M$ is the absolute displacement error at the pluck point. Dividing by the target height $1/10$ gives the relative error $D_M$, denoted by $E_m$ in the overview for $m=M$. The relative $L^2$ errors are $\sqrt{D_M}$. The empty sum gives $D_0=1$, and one retained mode gives $D_1=1-8/\pi^2$.

These identities concern squared derivative norms of the initial shapes. In a linear model with fixed positive tension or flexural rigidity, a common multiplicative energy prefactor cancels in the corresponding ratio for each system. The formulas make no assumptions about subsequent dynamics or boundary compatibility of the initial curvature.
