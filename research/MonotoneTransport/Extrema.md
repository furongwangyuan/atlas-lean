# How much negative weight buys cubic accuracy?

Quadratic evaluation at an off-grid target always has a three-node rule of least negative
mass, provided there are at least three distinct nodes. A tie can make a four-node rule
equally cheap. **In interpolation, precisely such ties let us reproduce every cubic for
free.** Extrapolation still has a cubic error of fixed sign.

## All quadratic minimizers on real nodes

Let $S$ be a finite set of distinct real nodes. Choose real weights $c_i$ to reproduce
evaluation at $\mu$ on all polynomials through degree two. Write

$$
 N=\sum_{i\in S}\max(-c_i,0),\qquad D_j=\sum_{i\in S} c_i(i-\mu)^j.
$$

Thus $\sum c_i=1$ and $D_1=D_2=0$. The error on $x^3$, numerical minus exact, is $D_3$.
For offsets measured in grid cells, the error on a physical cubic with leading coefficient
$a$ and mesh $h$ is $ah^3D_3$. In the transport convention $\mu=-\nu$.

If $\mu$ is a node, the unique minimum is unit mass there. Indeed $N=0$ makes the
terms of $D_2$ nonnegative. Otherwise at least three nodes are necessary since the product
of the available linear factors for fewer than three nodes vanishes on $S$ but not at $\mu$.

Assume $\mu\notin S$ and $|S|\ge3$. Define $p(x)=(x-L)(x-R)$ with $L<R$.

* For interpolation choose the consecutive nodes bracketing $\mu$ and set $\sigma=1$.
* For extrapolation take the two outermost nodes and set $\sigma=-1$.

Let $G=\max_{i\in S}\sigma p(i)>0$, $q=\sigma p/G$ and $J=\{i\in S:q(i)=1\}$.
Then $0\le q(i)\le1$ on the nodes and $q(\mu)<0$. Set $N_*=-q(\mu)$ and
$c_i^\pm=\max(\pm c_i,0)$. Quadratic exactness gives the exact slack

$$
 N-N_*=\sum_i c_i^+q(i)+\sum_i c_i^-(1-q(i)).
$$

Hence equality allows positive weights only at $L,R$ and negative ones only in $J$.
For each $j\in J$, the three-point formula has weights

$$
 c_L=\frac{(\mu-R)(\mu-j)}{(L-R)(L-j)},\qquad
 c_R=\frac{(\mu-L)(\mu-j)}{(R-L)(R-j)},\qquad
 c_j=\frac{p(\mu)}{p(j)}=-N_*.
$$

The first two weights are positive in both cases by the ordering of the nodes. These
Lagrange rules attain the bound. Every minimizer is a convex mixture of them. Indeed its
negative weights fix the mixture proportions $\alpha_j=-c_j/N_*$, and the mass and first
moment then determine the remaining two weights uniquely.

There are at most two maximizing nodes. For interpolation they are the outermost nodes
farthest from $(L+R)/2$. For extrapolation they are the interior nodes closest to that
midpoint. A tie consists of two symmetric nodes in the relevant extremal position. This
follows from $p(x)=(x-(L+R)/2)^2-(R-L)^2/4$.

## Best cubic error at minimum mass

Put $\bar j=\sum_{j\in J}\alpha_j j$. Evaluate the monic cubic $(x-\mu)p(x)$.
Its error is $D_3$ since its lower terms are reproduced. Only the negative nodes contribute,
so

$$
 D_3=p(\mu)(\bar j-\mu),\qquad
 \min_{N=N_*}|D_3|=|p(\mu)|\,\operatorname{dist}(\mu,[\min J,\max J]).
$$

Every point of this interval is attainable as $\bar j$. The closest point gives a unique
mixture. A single maximizer never cancels the error. In an extrapolation tie choose the
nearer maximizer. For an interpolation tie $u<v$, both outer nodes are needed, with

$$
 \alpha_u=(v-\mu)/(v-u),\qquad \alpha_v=(\mu-u)/(v-u).
$$

This four-node rule reproduces all cubics. Its fourth defect is
$-p(\mu)(\mu-u)(\mu-v)$, obtained by testing the monic polynomial vanishing at all four
nodes. For $S=(-1,0,1,2)$ and $\mu=1/4$ the weights are $(-7,105,35,-5)/128$.
They give $N_*=3/32$, $D_3=0$ and $D_4=-105/256$. On the same stencil with $\mu=3$,
the negative nodes can be $0,1$ and $D_3$ ranges from $-12$ to $-8$.

Here $N$ measures the worst undershoot over arbitrary input values in $[0,1]$ at one
output site. For a tie with left and right negative masses $a,b$ in interpolation, the
range over **nondecreasing** inputs is instead $[-b,1+a]$. Its endpoints follow by
checking upper-tail steps, whose convex hull gives every such input. Minimizing the larger
of the two excursions splits the mass evenly, which also cancels $D_3$ only at the midpoint.

## The entire cubic frontier on a symmetric integer stencil

Take $S=\{-R,\ldots,R\}$ with integer $R\ge1$ and $-1<\mu<0$. Write
$P=-\mu(\mu+1)>0$. The unique quadratic minimizer uses $-1,0,R$ with

$$
 N_2=\frac{P}{R(R+1)},\qquad D_3=-P(R-\mu).
$$

When $R=1$ these three weights are the only quadratic rule. No larger budget can
make it cubic. For $R\ge2$ put $C=R^2(R^2-1)$ and
$N_3=P(R^2-\mu)/C$. Then for a cap $b\ge N_2$ among quadratic-exact rules,

$$
 \boxed{\min_{N\le b}|D_3|=C\max(0,N_3-b).}
$$

There is no feasible rule for $b<N_2$. For the lower bound use the cubic

$$
 q_3(x)=\frac{(R^2-x)x(x+1)}{C},\qquad
 1-q_3(x)=\frac{(R^2-x^2)(R^2-1-x)}{C}.
$$

Both are nonnegative on the available integers. The leading coefficient of $q_3$ is
$-1/C$, so $-N\le\sum_i c_i q_3(i)=-N_3-D_3/C$. In particular
$D_3\le C(b-N_3)$, with the sign fixed below $N_3$.

The cubic Lagrange rule on $(-R,-1,0,R)$ has signs $(-,+,+,-)$. Its positive nodes
are the zeros of $q_3$ and its negative nodes are exactly where $q_3=1$. Hence $N=N_3$.
Mixing it with the quadratic minimizer varies the mass linearly because no coefficient
reverses sign. Since $C(N_3-N_2)=P(R-\mu)$, the signed defect is exactly $C(b-N_3)$
throughout $[N_2,N_3]$. Equality in the polynomial bound forces support on those four
nodes. The three prescribed moments and the value of $D_3$ determine their four weights,
so the minimizing rule is unique throughout that interval. Above $N_3$ the same cubic
rule still suffices.

At $\mu=-1/2$, $N_2=1/[4R(R+1)]$, $N_3=(2R^2+1)/(8C)$ for $R\ge2$, and the
quadratic minimizer has $D_3=-(2R+1)/8$. Its negative mass tends to zero while its
cubic error grows. The extra mass for cancellation is just $(2R+1)/(8C)$.
Alternatively, adding only the node $-R-1$ creates an interpolation tie without changing
$N_2$. Splitting the negative mass equally reproduces cubics, now with
$D_4=-(2R+1)^2/16$. These last comparisons hold in cell coordinates.

## Reproduction

Run `python3 -IB extrema.py`. The [standalone checks](extrema.py) solve the moment
equations by exact rational elimination. They compare optimal supports and signs, test
both types of tie, verify cubic cancellation and probe the tradeoff against independent
four-node formulas. The general proofs above require no rationality assumption.
