# The cost of composing monotone transport steps

A one-cell translation can be exact. Two normalized monotone half-cell stencils in the
same direction have **variance at least $1/2$ in squared grid units**. Each step must have its
own prescribed mean at every preceding history. If only the separate marginal means are
specified, coordinated rounding can recover the exact integer translation.

## Conventions and error

The [linear Godunov barrier](https://github.com/facebookresearch/atlas-lean/blob/6962a748487daa9a6e47a9c14fb3e1cced229a83/library/MathlibExt/Analysis/Numerical/GodunovOrderBarrier.lean)
uses the update
$T_i u(j)=\sum_m c_{i,m}u(j+m)$.
Consider $n\ge1$ steps on a common grid with finite integer stencils, nonnegative active weights
summing to one at each step, and signed first moments

$$
 \mu_i=\sum_m m c_{i,m}=-\nu_i=k_i+t_i,\qquad
 k_i=\lfloor\mu_i\rfloor,\qquad 0\le t_i<1 .
$$

Here $\nu_i$ is the Courant number. In particular $\nu_i=1/2$ reads offsets $-1,0$ under
adjacent interpolation. Extend each row by zero outside its stencil. Monotonicity alone does not
imply normalization or the first-moment condition.

Expanding successive translation-invariant linear updates gives product weights on paths of
offsets. Write $X_i$ for the offset in the $i$-th nested sum, $S_n=\sum_i X_i$ and
$\mu=\sum_i\mu_i$. All expectations below are finite weighted sums. For $q(y)=a+b y+c y^2$ and
grid spacing $h>0$, the numerical value minus the target is exactly

$$
 E q(x+hS_n)-q(x+h\mu)=c h^2 V,\qquad V=E[(S_n-\mu)^2].
$$

For $q(y)=y^2$ the error is $h^2 V$. A negative $c$ reverses the sign.

## The sharp composition bound

Allow the nonnegative unit-mass row at step $i$ to depend on the earlier offsets. Require its
mean to be the same prescribed $\mu_i$ at **every positive-weight history**. Fixed rows give the
product case. The expanded operator is a convolution when the path weights are independent of
the starting index and the input data. The variance argument itself is pointwise and needs only
the finite tree and its conditional means.

For example, start with equally likely offsets $-1,0$. After $-1$ use the fair pair $0,1$ and
after $0$ use the fair pair $-1,2$. The second conditional mean is always $1/2$, though the rows
differ. The net mean is zero and $V=3/2$.

Spatially varying rows need a separate monotonicity check. Choosing offsets $\pm2$ equally at
site zero and offset zero at site one gives both rows mean zero. Yet the increasing step at
index two has outputs $1/2,0$ at these sites.

Put $\phi(t)=t(1-t)$, $V_i=E[(X_i-\mu_i)^2]$, and let $d_i$ be the distance from $X_i$ to
$\{k_i,k_i+1\}$. Let $M_i=P(d_i>0)$. Then

$$
 \boxed{V=\sum_i V_i=\sum_i\phi(t_i)+\Delta,\qquad
 \Delta=E\sum_i d_i(d_i+1)\ \ge\ 2\sum_i M_i.}
$$

Indeed $e_i=X_i-\mu_i$ has conditional mean zero. Multiplying by the known past sum
$Z_i=\sum_{j<i} e_j$ and averaging gives $E[Z_i e_i]=0$. Successive differences of squared
partial sums therefore telescope. For the single-step calculation put $Y_i=X_i-k_i$. Since
$E Y_i=t_i$,

$$
 V_i-\phi(t_i)=E[Y_i(Y_i-1)]=E[d_i(d_i+1)].
$$

The single-step equality is `LatticeVariance.identity` in `Quantitative.lean`. In fact the
composition identity needs only the stated marginal means and zero past cross terms. The
conditional assumption has additional consequences.

* **Equality at the minimum** holds exactly when every reachable row uses offsets $k_i,k_i+1$
  with weights $1-t_i,t_i$. Indeed zero excess forces this support, and the conditional mean
  fixes the weights independently of history. The optimal path law is their product. At the
  minimum, integer means use deterministic shifts. Exact quadratic reproduction holds if and
  only if every mean is integral and every step is its exact shift.
* **Equality in the strengthened inequality** $\Delta\ge2\sum_i M_i$ holds exactly when all
  reachable offsets lie between $k_i-1$ and $k_i+2$. For any integer $r\ge1$,
  $P(\max_i d_i\ge r)\le\Delta/[r(r+1)]$.
  A single equal-weight choice of $-r,r+1$ with mean $1/2$ attains this bound. Take $r=1$ for
  sharpness of the factor two.
* **Prescribed supports** may exclude a required offset. For a fixed allowed set at each step,
  feasibility requires its convex hull to contain the mean. Take the closest allowed brackets
  $l_i\le\mu_i\le u_i$, coincident if the mean itself is allowed. The exact replacement for
  $V_i$ is
  $(\mu_i-l_i)(u_i-\mu_i)+E[(X_i-l_i)(X_i-u_i)]$.
  The product inside the expectation is nonnegative. Interpolation on these brackets attains the
  resulting bound. For history-dependent restrictions, attaining a rowwise bound may change
  which future rows are available.

### Stability of the path law

Let $P$ be the actual path law and $Q$ the optimal product of adjacent rows. With total
variation defined as half the sum of absolute probability differences,

$$
 \|P-Q\|_{\mathrm{TV}}\le\min(1,\Delta).
$$

For a conditional row of mean $k+t$, its difference from the ideal row is the sum over off-pair
atoms $m$ of their weights times the following signed measure, where $\delta_m$ is point mass at
$m$,

$$
 \delta_m-(k+1-m)\delta_k-(m-k)\delta_{k+1}.
$$

This follows from equal mass and mean. Each displayed signed measure has half absolute mass
$1+d$ for distance $d\ge1$, at most $d(d+1)$. Compare laws using the actual first $i$ steps and
ideal independent remaining steps, then telescope in $i$. Each distance is bounded by the
corresponding row distance averaged over actual pasts. The same bound holds for the final offset
by grouping paths.

The path and tail constants are sharp even with prescribed means when the stencils can be chosen
freely. For any integer $r\ge1$, at one step use weights

$$
 (p,1-t-(r+1)p,t+rp)\quad\text{on}\quad(k-r,k,k+1),
 \qquad 0<p\le(1-t)/(r+1)
$$

and keep every other step ideal. The mean remains $k+t$. The tail probability at $r$ is $p$ and
$\Delta=r(r+1)p$. For $r=1$ the path distance is exactly $2p=\Delta$.

Small total variation need not imply small excess. Total mass $1/m$ split equally at
$\pm m$ and the rest at zero gives distance $1/m$ but excess $m$.

### Beyond quadratics

For every grid profile with nondecreasing first differences, the ideal product minimizes
expected terminal value under the conditional-mean assumption. To see this, fix a past and
average the profile over the remaining ideal steps. This preserves discrete convexity. The line
through its values at the two adjacent offsets lies at or below the graph at every integer, so
replacing the next actual row by its ideal row cannot increase the expectation. Telescope as
above. Strictly increasing first differences force equality only at the ideal product. If every
second difference is at least $\lambda\ge0$, subtracting $\lambda j^2/2$ first gives the lower
bound $\lambda\Delta/2$ on the excess over that product.

## Direct remapping and the choice of steps

With the net mean alone prescribed, one adjacent interpolation has variance $\phi(\{\mu\})$,
where braces denote fractional part. For $0\le s,t<1$ the variance saved by merging two adjacent
interpolations is

$$
 \phi(s)+\phi(t)-\phi(\{s+t\})=2\min\{st,(1-s)(1-t)\}.
$$

Expand separately at $s+t\le1$ and $s+t\ge1$. The saving is strictly positive exactly when both
steps have fractional means. Iterating proves

$$
 V-\phi(\{\mu\})=\Delta+\sum_i\phi(t_i)-\phi(\{\mu\})\ge\Delta .
$$

Equality on the right holds exactly when at most one step is fractional. If two are fractional,
merge those first to see the strict saving. Matching the direct optimum also requires
$\Delta=0$. A quantitative converse follows by merging the two steps farthest from integer
shifts first. Both products in the minimum are at least the product of those two distances.
If $\rho_1\ge\rho_2$ are the two largest distances of the means to integers,
padding with zero if necessary, then

$$
 V-\phi(\{\mu\})\ge\Delta+2\rho_1\rho_2 .
$$

The factor two is sharp for two optimal same-direction shifts of magnitudes at most $1/2$.
Within $\varepsilon$ of the direct optimum, all but at most one mean must lie within
$\sqrt{\varepsilon/2}$ of an integer.

For $n$ half-cell steps of either sign the best composed variance is $n/4$. Direct remapping
costs zero for even $n$ and $1/4$ for odd $n$. Two positive half Courant numbers give weights
$(1/4,1/2,1/4)$ on $(-2,-1,0)$ versus unit mass at $-1$ directly. Opposite half steps instead
spread a zero displacement over $(-1,0,1)$.

For a fixed total Courant number $C=\sum_i\nu_i$ with $0\le\nu_i\le1$, the best variance at a
given schedule is $C-\sum_i\nu_i^2$. Its minimum over schedules is $\phi(\{C\})$, achieved using
unit steps, at most one fractional step and any needed zeros. Its maximum is $C(1-C/n)$,
achieved by equal substeps since $\sum_i(\nu_i-C/n)^2\ge0$. This compares best rows at each
schedule. Arbitrarily wide nonoptimal rows have no such upper bound.

## Why marginal means change the answer

With only $E X_i=\mu_i$, the missing term is $2\sum_{j<i} E[e_j e_i]$. Two equal-probability
paths $(-1,0)$ and $(0,-1)$ have both means $-1/2$ but produce the exact shift $-1$. Using
$(-1,-1)$ and $(0,0)$ instead gives variance one. Neither is a composition of two fixed
half-step averaging operators. Even zero terminal variance need not control off-pair mass. Take
$(X,-X)$ with $X=\pm m$ equally likely and $m\ge2$. Both steps miss the bracketing pair.

In fact the sharp minimum under marginal means alone is the direct value, attained **at all
prefixes simultaneously**. Put $b_i=\sum_{j\le i}\mu_j$, $b_0=0$. For one common uniform $R$ on
$[0,1)$ set

$$
 X_i=\lfloor R+b_i\rfloor-\lfloor R+b_{i-1}\rfloor .
$$

Each increment is $k_i+\lfloor\{R+b_{i-1}\}+t_i\rfloor$, hence an adjacent rounding of its own
mean. Since $E\lfloor R+b\rfloor=b$ by splitting at $1-\{b\}$, the
means are correct, and the sum telescopes to an adjacent rounding of $b_i$ at each prefix. This
is a finite path construction by splitting $[0,1)$ at the finitely many rounding thresholds and
weighting each interval by its length. The one-row lower bound on the total proves optimality.
Equality only forces total-offset support on its adjacent pair.

Even pairwise independence need not recover the equality characterization on paths. For fair
independent bits $A,B$, take the three offsets $(A,B,A\mathbin{\mathrm{xor}}B)$. All cross terms
vanish and $V=3/4$, yet the third bit is determined by the first two. The convex profile
$\max(S_3-2,0)$ has expectation zero here and $1/8$ under independent fair bits. Neither the
product characterization nor the convex comparison follows from pairwise independence.

## Exact checks

Run `python3 -IB composition.py`. The [standalone checks](composition.py) use rational weights,
direct path sums, exact rounding partitions and convex hinge functions. They cover 343 signed
triples, including 208 with a strict gain from direct remapping, 27 nonproduct trees with
history-dependent support, and 625 quarter-grid schedules. The multistep results above are
derived here and are separate from the one-step statement in
[PR #61772](https://github.com/facebookresearch/atlas-lean/pull/61772).
