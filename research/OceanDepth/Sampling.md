# What more observations can tell us

The [three chosen depths](Design.md) attain the exact absolute minimax error for each effective coefficient, even against adaptive sampling. This is an analytic consequence of the [inverse](Identification.md) and [band](Design.lean#L120-L167). The latter proves the uniform inequality. The argument below gives an independent interpretation of the full-curve estimator and indistinguishable pair in [Minimax.lean](Minimax.lean).

Fix $0<a<c$ and use fixed numerical units. One common unknown $\theta=(A,B,U)$ determines $W_\theta(d)=Ad^2+Bd-U/d$. Each query chooses an exact $d\in[a,c]$ and receives $W_\theta(d)+e$ with $|e|\le\varepsilon$. Here $\varepsilon\ge0$ and errors are arbitrary within the bound. The parameter class includes all strictly positive triples with $U<Aa^3$, with no upper bounds. With at least three queries available,

$$
 \inf_{\text{deterministic schemes}}\ \sup_{\theta,\text{errors}}
 |\widehat\theta_i-\theta_i|=\varepsilon C_i(b),\quad i=A,B,U .
$$

## Independent interpolation and optimality check

At any ordered triple, the cardinal response for one node $t$ and the other two $y,z$ is

$$
 \ell_t(d)=T(d-y)(d-z)(d+r)/d,\qquad
 r=yz/(y+z),\qquad T=t/((t-y)(t-z)(t+r)).
$$

Its coefficient column is $T(1,r-y-z,-yzr)$. The inverse row signs are therefore $(+,-,+)$ for $A$ and $(-,+,-)$ for both $B,U$. The absolute row sums are attained simultaneously by alternating errors.

For nodes $a,x,c$ write $s=a+c$, $p=ac$, $N(d)=(d+a)(d+c)$, $D(d)=(d-a)(c-d)(sd+p)$ and $g=N/D$ in the interior. The alternating interpolant is

$$
 P_x(d)=\frac{d^2+p-g(x)D(d)}{sd}=W_{(C_A,-C_B,-C_U)}(d),\qquad
 (C_A,C_B,C_U)=\left(g(x),\frac{(s^2-p)g(x)-1}{s},\frac{p+p^2g(x)}s\right).
$$

This verifies all three gains and the signs directly. The inverse at $x=b$ gives the simultaneous upper bounds.

By differentiation, $D^2g'=s$ times [equation](Design.lean#L33-L35). The equation is negative at $\sqrt p$ and positive at $s/2$. For any interior root $b$, the identity

$$
 P_b(d)+1=D(d)(g(d)-g(b))/(sd)
$$

gives $P_b'(b)=0$. Since $P_b''(d)=2C_A+2C_U/d^3>0$, its unique minimum is $-1$ at $b$ and it is strictly below $1$ between the endpoint contacts. Hence $g$ has its unique minimum at $b$ and no other stationary point.

## Two admissible models that give identical data

For $\varepsilon>0$ evaluate the gains at $b$. Set

$$
 \delta=(C_A,-C_B,-C_U),\qquad
 \theta_0=\varepsilon(2C_A+4C_U/a^3,2C_B,2C_U),\qquad
 \theta_\pm=\theta_0\pm\varepsilon\delta.
$$

All coefficients are positive and $A_\pm a^3-U_\pm\ge\varepsilon(a^3C_A+C_U)>0$. Thus both true winds and the midpoint wind are positive and strictly increasing on the whole interval, even with strictly positive residual inflow $W-Bd$. Returning $W_{\theta_0}$ everywhere requires errors $\mp\varepsilon P_b$ in the two worlds. This one smooth response gives identical transcripts for any adaptive queries, repeated depths or even full-curve access. The two parameter vectors differ by $2\varepsilon C_i$ in each coordinate. At least one vector forces error $\ge\varepsilon C_i$ for that coordinate. The worse vector can depend on the coordinate. A one-coordinate procedure also yields a joint estimator by using the ordinary inverse for the other two coordinates.

For a fixed finite design and positive error, all three contacts are necessary. If contact $t$ is missing, replace $P_b$ by $P_b+\eta P_b(t)\ell_t$ using the optimal triple's cardinal response. Small $\eta>0$ preserves the other contacts, all finitely many strict off-contact slacks and the physical margins. Every coefficient magnitude increases by the row signs. The same argument applies along the particular finite midpoint transcript of an adaptive scheme. With zero noise any distinct triple works.

Even two adaptive queries have unbounded worst-case error. Answer from $M(2+2c^3/a^3,3c,c^3)$ for arbitrary $M>0$. Once the depths $x,y$ are known, shift this center by $\pm M(-1,k,r)$ with $k=(x^2+xy+y^2)/(x+y)$ and $r=x^2y^2/(x+y)$. Both observations stay exact, even for $x=y$. Bounds $a\le k\le2c$ and $a^4/(2c)\le r\le c^3/2$ preserve strict feasibility and give unbounded separation in every coordinate.

## Scope and reproducible evidence

Nonnegative wind is imposed on $[a,c]$. It is impossible on all $d>0$ for $U>0$. The upper bound uses real-valued estimates. If only nonnegative coefficients and wind are required of estimates, clip negative observations to zero, invert, then clip negative coefficients to zero. Neither clipping increases the corresponding absolute errors. The first fitted observation implies $U\le a^3A+a^2B$, preserved by coefficient clipping. No joint data-consistency guarantee follows. A known $U=0$, bounded priors, uncertain depths or wind-controlled experiments change the problem.

The [exact calculations](witness.py) cover 60 rational triples. Run `python3 -IB witness.py` from this directory. For unit error take $(103,1,1)$ and $(97,11,3)$. Half their wind difference is $P=3d^2-5d+1/d$. The two positive solutions of $P=1$ lie in $(1/3,1/2)$ and $(5/3,2)$. Since $d(P+1)=(d-1)^2(3d+1)$ and $d^2P'=(d-1)(6d^2+d+1)$, the optimal middle depth is exactly $1$ and the risks are $(3,5,1)$.

For the [integer grid](design.py) from 200 to 400 m, $N(d)D(294)-N(294)D(d)$ factors as $(d-294)(205701600d^2-32963040000d-8158272000000)$. The quadratic's unique positive root lies between 294 and 295. This proves the grid optimum at 294 m and also explains why its certificate fails between grid points.

[Grid.lean](Grid.lean) proves the bound for every real $x\in[200,294]\cup[295,400]$, its natural-number specialization and the exact northern gain $85709/638692400$. It imports only [Design.lean](Design.lean). The arithmetic check also expands both nonnegative cubic forms independently.
