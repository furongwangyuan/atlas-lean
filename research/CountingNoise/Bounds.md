# What two measured moments identify under thinning

Let $M$ and $V$ be the measured mean and variance. Write $m$ and $v$
for the source moments. Independent thinning with an unknown fixed
efficiency $p\in[l,h]$, where $0<l\le h\le1$, gives

$$
 M=pm,\qquad V=p^2v+p(1-p)m.
$$

[Bounds.lean](Bounds.lean) treats these equations and $m,v\ge0$ as
constraints on real numbers. The resulting intervals are sharp for this
moment problem. Integer-valued counts can impose further restrictions.
For instance, $v=0$ would require a deterministic count and hence an
integer mean. No family of source distributions is assumed here.

## Feasible efficiency and source mean

For $M>0$, fixing the efficiency determines both source moments,

$$
 m=\frac M p,\qquad
 v=\frac{V-(1-p)M}{p^2}.
$$

Nonnegative variance gives the corrected lower endpoint
$a=\max(l,1-V/M)$. A solution exists exactly when $V\ge(1-h)M$.
When this holds, the exact intervals are

$$
 p\in[a,h],\qquad m\in[M/h,M/a].
$$

The first interval is a singleton precisely when $l=h$ or
$V=(1-h)M$. Both mean bounds are attained. Any intermediate mean gives
a valid witness by taking $p=M/m$ and the variance above. These are the
results `fixed_iff`, `efficiency_iff`, `consistent_iff`, `mean_range_iff`
and `unique_efficiency_iff` in namespace `CountingBounds`.

## The Fano factor and the joint set

Write $G(p)=1+(V/M-1)/p$. For consistent positive-mean data, the source
Fano factor $v/m$ has the following closed ranges.

| Measured moments | Lower endpoint | Upper endpoint |
| --- | --- | --- |
| $V<M$ | $G(a)$ | $G(h)$ |
| $V=M$ | $1$ | $1$ |
| $V>M$ | $G(h)$ | $G(l)$ |

Every intermediate value is attained. In particular, two distinct
efficiencies give the same Fano factor exactly at $V=M$. The mean and
Fano factor are linked by the affine equation

$$
 \frac v m=1+\frac{V-M}{M^2}m,\qquad M/h\le m\le M/a.
$$

This line segment is the complete joint set. Choosing marginal endpoints
independently can produce incompatible pairs. The proofs are `joint_iff`,
`fano_range_iff`, `fano_above`, `fano_below`, `equidispersed` and
`equal_fano_iff`.

## Boundary cases

* For $M>0$, zero source variance is possible exactly when
  $(1-h)M\le V\le(1-l)M$. If $V=0$, then $p=h=1$, $m=M$ and $v=0$.
* At $M=0$, the equations alone force $m=0$ and $v=V/p^2$. Any
  nonnegative $V$ satisfies this relaxation. A nonnegative count with
  zero mean must vanish almost surely. Adding the corresponding
  implication $m=0\Rightarrow v=0$ forces $V=0$, leaving all efficiencies
  in the window possible. The Fano factor is undefined at zero mean.
* Negative measured moments are inconsistent. The single criterion for
  the relaxed problem over all data is $M\ge0$ and $V\ge(1-h)M$.

These distinctions are proved by `zero_variance_iff`,
`measured_zero_variance`, `zero_mean_iff`, `zero_counts_iff` and
`all_data_iff`.

## Exact examples

For $M=6$ and $[l,h]=[1/4,3/4]$, the corrected efficiency floor can
materially change the result.

| $V$ | Feasible $p$ | Source mean | Source Fano factor |
| --- | --- | --- | --- |
| $1$ | Empty | Empty | Empty |
| $3/2$ | $3/4$ | $8$ | $0$ |
| $3$ | $[1/2,3/4]$ | $[8,12]$ | $[0,1/3]$ |
| $6$ | $[1/4,3/4]$ | $[8,24]$ | $1$ |
| $9$ | $[1/4,3/4]$ | $[8,24]$ | $[5/3,3]$ |

For $V=3$, the mean $8$ occurs with Fano factor $1/3$, while the mean
$12$ occurs with Fano factor zero. Run `python3 -IB bounds.py` for the
[exact rational checks](bounds.py). They cover 2,592 data and window
combinations, 8,640 efficiency tests and 6,140 joint witnesses.
Reconstruction uses the alternative identity $V-M=p^2(v-m)$, followed
by substitution in both original equations.
