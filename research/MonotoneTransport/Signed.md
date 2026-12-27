# What quadratic accuracy costs in overshoot

A monotone linear transport step cannot reproduce every quadratic at a
noninteger displacement. If we allow negative coefficients, how much
can the update leave the range of its data?

Consider the [ATLAS update](../../library/MathlibExt/Analysis/Numerical/GodunovOrderBarrier.lean#L48-L71)
with finite integer offsets $i\in S$, weights $c_i$, and signed Courant
number $\nu$. Impose the constant and affine moments

$$
 \sum_i c_i=1,\qquad \sum_i i c_i=\mu=-\nu=k+t,\qquad k\in\mathbb Z,\quad 0\le t\le1.
$$

In particular, both signs of the displacement use the floor convention
when $\mu$ is nonintegral. Define

$$
 \eta=\sum_i\max(-c_i,0),\qquad V=\sum_i c_i(i-\mu)^2 .
$$

For a monic centered quadratic on a mesh of spacing $h$, the signed error is
$h^2V$. With signed coefficients $V$ can be negative. The three
moment conditions for reproducing all quadratics reduce to $V=0$.

## The exact one-step range

If every input lies in $[0,1]$, the output lies in $[-\eta,1+\eta]$.
Both bounds are attained at a selected output site. To reach the lower
one, give value 1 to the sites carrying negative weights and 0 elsewhere.
The complementary binary input attains the upper one. Equivalently, the
absolute coefficient sum is $1+2\eta$. Scaling to an input interval of
length $L$ multiplies the maximal overshoot distance by $L$.

These extrema allow arbitrary bounded input. A nondecreasing input
can impose a smaller bound. Within an ordered finite stencil, its
extremes on the unit interval occur among upper-tail step functions,
because successive increments give a convex combination of these steps
and the zero function. A one-step range bound alone gives no long-time
stability guarantee.

## Prescribing an error budget

Assume the stencil contains $k,k+1$ and at least one other node. Write
$D=t(1-t)$, $q_i=(i-k)(i-k-1)$ and $Q=\max_{i\in S}q_i>0$.
The [variance identity](Quantitative.md) uses only the first two moment
equations, so it continues to hold for signed weights. Since $0\le q_i\le Q$,

$$
 V=D+\sum_i c_i q_i\ \ge\ D-Q\eta .
$$

For a cap $B\ge0$ on $\eta$, the sharp minimum of $|V|$ is therefore

$$
 \boxed{\min_{\eta\le B}|V|=\max(0,D-QB)} .
$$

To attain it, choose $j$ with $q_j=Q$, write $r=j-k$, and use
$e=\min(B,D/Q)$. The only possibly nonzero weights are

$$
 c_k=1-t-e(r-1),\qquad c_{k+1}=t+er,\qquad c_j=-e.
$$

They satisfy both affine moments. The inequalities $r-1\le Q$ and
$-r\le Q$ follow from $(r-1)^2,r^2\ge0$. Consequently $c_k\ge(1-t)^2$
and $c_{k+1}\ge t^2$. This gives $\eta=e$ and $V=D-eQ$ as required.
The smallest negative mass for full quadratic reproduction is $D/Q$.
With just the two adjacent nodes, $V=D$ is fixed regardless of the budget.

[Signed.lean](Signed.lean) proves the signed lower bound, exactness
threshold and budget formula, as well as the output bounds and attainment
of the lower endpoint. The quadratic criterion uses the original
[ATLAS library theorem](../../library/MathlibExt/Analysis/Numerical/GodunovOrderBarrier.lean#L103-L105).

## Small overshoot and large cubic error

For $\mu=-1/2$ on the symmetric integer stencil $[-R,R]$, $R\in\mathbb Z,\ R\ge1$,
the farthest factor occurs at $R$, with $Q=R(R+1)$.
The minimizing formula uses $-1,0,R$. Its negative mass and its centered
cubic error in grid units are

$$
 \eta_*=\frac{1}{4R(R+1)},\qquad
 \sum_i c_i(i+1/2)^3=-\frac{2R+1}{8}.
$$

The magnitude of the cubic error grows as the minimum overshoot shrinks.
For a monic centered cubic in physical coordinates the signed error must still be multiplied
by $h^3$. See [symmetric pairs](Pairing.md) for the effect of adding
the missing partner $-R-1$.

Run `python3 -IB signed.py`. The [exact script](signed.py) checks 2,970
signed budget examples, enumerates the binary extrema on the constructed
support and checks 2,475 stencil–target pairs, including 978 extrapolations.
It compares 14,000 three-node formulas with their polynomial lower bounds.
The proof for arbitrary node sets requires the separate argument in
[the classification of optimal rules](Extrema.md).
