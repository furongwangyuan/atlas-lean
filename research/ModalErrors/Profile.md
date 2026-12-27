# The largest pluck error and its beam counterpart

Keeping the first $M$ odd sine modes gives the **largest string displacement error only at the midpoint**. Its value is also the largest slope error for the unit beam, reached **at both supports and nowhere else**. The result holds for every finite $M\ge0$. The proof uses orthogonality of a finite set of cosines and positivity of two integrals. It requires no convergence theorem for the sine series.

## Profiles and coordinates

The beam has coordinate $t\in[0,1]$ and deflection $f(t)=t(t-1)/10$. The string has physical coordinate $x\in[0,2]$ and displacement $g(x)=\min(x,2-x)/10$. Write $k_j=(2j+1)\pi/2$. With the sine coefficient normalization $2/L$ on an interval of length $L$, the [signed polynomials](Profile.lean#L27-L50) are

$$
 B_M(t)=-\sum_{j=0}^{M-1}\frac{\sin(2k_jt)}{10k_j^3},
 \qquad
 P_M(x)=\sum_{j=0}^{M-1}\frac{\sin k_j\sin(k_jx)}{5k_j^2}.
$$

The two coefficient formulas are inputs to this analysis. For $n=2j+1$ they give $-4/[5(n\pi)^3]$ and $4(-1)^j/[5(n\pi)^2]$. All even modes vanish in both series. A cutoff at mode number $N$ therefore keeps $M=\lfloor(N+1)/2\rfloor$ odd modes.

The beam sine polynomial has period two. Shift by a quarter of this period after mapping the physical string to unit length. The [termwise identity](Profile.lean#L68-L84) is

$$
 P_M(x)=-B_M'\big((x-1)/2\big),
 \qquad
 \cos(k_jx-k_j)=\sin k_j\sin(k_jx).
$$

The sign follows from the negative beam deflection. The beam derivative here uses its own coordinate $t$. The odd continuation $f_o(t)=t(|t|-1)/10$ agrees with the beam on $[0,1]$. Its derivative $(2|t|-1)/10$ exists even at zero, directly from the difference quotient. Thus $g(x)=-f_o'((x-1)/2)$. By the [chain rule for the residual](Profile.lean#L119-L136),

$$
 \frac{d}{dx}\left[(f_o-B_M)\big((x-1)/2\big)\right]
 =-\frac12(g(x)-P_M(x)).
$$

The length factor matters when assigning units. More generally let $F_M(y)=H_B B_M(y/L_B)$ and $G_M(X)=H_S P_M(2X/L_S)$ for positive horizontal lengths $L_B,L_S$ and displacement scales $H_B,H_S$. Restoring the physical units gives

$$
 G_M(X)=-\frac{H_S L_B}{H_B}
 F_M'\left(L_B\left(\frac{X}{L_S}-\frac12\right)\right).
$$

The same relation holds for the residuals after odd continuation of the exact beam. This rescaling is an analytical consequence of the displayed derivative identity. The Lean statements use the original lengths one and two and the given numerical profiles. They describe initial data only.

## A finite projection inequality

Let $0<u\le1$ and set

$$
 a_j=\frac{\sin(k_ju)}{k_j},\qquad Q(y)=\sum_{j<M}a_j\cos(k_jy).
$$

The [cosine Gram matrix](Profile.lean#L170-L184) on $[0,1]$ has diagonal $1/2$ and vanishing off-diagonal entries. Integration gives

$$
 \int_0^u Q\,dy=\sum_{j<M}a_j^2,\qquad
 \int_0^1 Q^2\,dy=\frac12\sum_{j<M}a_j^2.
$$

Consider the squared error of $Q$ against half the indicator of $[0,u]$. Expanding it yields

$$
 0<\int_0^u(1/2-Q)^2\,dy+\int_u^1 Q^2\,dy
 =\frac u4-\frac12\sum_{j<M}a_j^2.
$$

For $0<u<1$, the two integrands cannot both vanish at $u$. The one positive there has a positive integral by continuity. For $u=1$, all cosines vanish at one, so the first integrand is positive there. This proves the [strict finite inequality](Profile.lean#L236-L270)

$$
 2\sum_{j<M}\frac{\sin^2(k_ju)}{k_j^2}<u.
$$

## From the projection to the sharp error

Define the centered polynomial and the absolute midpoint error by

$$
 C_M(d)=\sum_{j<M}\frac{\cos(k_jd)}{5k_j^2},
 \qquad
 A_M=\frac1{10}-C_M(0).
$$

At $d=|x-1|$, the polynomial $C_M(d)$ equals $P_M(x)$. Since every mode is odd, $C_M(2-d)=-C_M(d)$. For $0<d\le2$, choose $u=d/2$ in the projection inequality and use $1-\cos(2v)=2\sin^2v$. This gives

$$
 C_M(0)-C_M(d)=\frac25\sum_{j<M}\frac{\sin^2(k_jd/2)}{k_j^2}<\frac d{10}.
$$

Taking $d=2$ proves $A_M>0$. For $0<d<2$, applying the inequality at both $d$ and $2-d$ gives

$$
 -A_M<\frac{1-d}{10}-C_M(d)<A_M.
$$

At $d=0$ the middle expression is $A_M$, and at $d=2$ it is $-A_M$. These two values settle both extremum questions.

* On the [physical string](Profile.lean#L309-L349), $d=|x-1|\le1$. The maximum of $|g-P_M|$ is $A_M$, only at $x=1$.
* On the [unit beam](Profile.lean#L351-L391), take $d=2t$. The slope error $f'(t)-B_M'(t)$ is the negative of the middle expression. The maximum of its absolute value is $A_M$, only at $t=0,1$.

Here $A_M=1/10-\frac4{5\pi^2}\sum_{j<M}(2j+1)^{-2}$. The exact finite formula includes $A_0=1/10$. Its strict decrease follows by subtracting the next positive term.

## Independent numerical checks

Run `python3 -IB profile.py` in this directory. The [standard-library script](profile.py) integrates the original physical profiles at 8,192 and 16,384 equal subintervals using composite Simpson quadrature. It tests the first 64 modes including the even ones. The sampled reconstructions use these integrals, with the separate normalization factors two and one. For eight cutoffs through $M=32$ the script checks the sign, derivative scaling and two error maxima on 513-point grids. A separate finite difference in the string coordinate checks the factor $1/2$. These floating-point tests check conventions. The proof above gives the continuous extrema.

For the finite expression $A_M$, exact rational arithmetic and alternating arctangent bounds for $\pi=16\arctan(1/5)-4\arctan(1/239)$ enclose all 513 values from $M=0$ to $512$. Representative outward bounds are

| Odd modes kept | Lower endpoint | Upper endpoint |
| ---: | ---: | ---: |
| 1 | 0.018943053086129 | 0.018943053086130 |
| 8 | 0.002529749194509 | 0.002529749194510 |
| 32 | 0.000633205880746 | 0.000633205880747 |
| 512 | 0.000039578574778 | 0.000039578574779 |
