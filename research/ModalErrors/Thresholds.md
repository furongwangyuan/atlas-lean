# Exact counts of retained odd modes

Let $m$ count the retained harmonics $1,3,\ldots,2m-1$ and set

$$
T_m=\sum_{j=m}^{\infty}\frac{1}{(2j+1)^2},\qquad
E_m=\frac{8}{\pi^2}T_m.
$$

[Thresholds.lean](Thresholds.lean) proves all eight cutoffs below. Each
row means **both** $E_m<t\iff m\ge M$ and $E_m\le t\iff m\ge M$ for
every natural number $m$, including zero. In particular the preceding
count strictly exceeds the tolerance.

| Tolerance $t$ | Minimum $M$ | Theorem in `OddTail` |
| ---: | ---: | --- |
| $10^{-1}$ | 2 | `cutoff_tenth` |
| $5\cdot 10^{-2}$ | 5 | `cutoff_twentieth` |
| $10^{-2}$ | 21 | `cutoff_percent` |
| $10^{-3}$ | 203 | `cutoff_per_mille` |
| $10^{-4}$ | 2,027 | `cutoff_basis_point` |
| $10^{-6}$ | 202,643 | `cutoff_millionth` |
| $10^{-9}$ | 202,642,368 | `cutoff_billionth` |
| $10^{-12}$ | 202,642,367,285 | `cutoff_trillionth` |

For the given beam and string, $E_m$ measures the omitted fraction of
the respective squared derivative norm and the relative string midpoint
error. The relative $L^2$ error in the string slope or beam curvature
is $\sqrt{E_m}$. A 1% tolerance on this error therefore sets a threshold
of $10^{-4}$ on $E_m$, which requires 2,027 odd modes. A 1% tolerance
on the energy loss requires 21. The theorem
`cutoff_norm_percent` establishes the strict and weak tests for the
square root. The physical identifications are separate from these
scalar cutoff proofs.

## How to certify a count

Let $p=3.14159265358979323846$ and $q=3.14159265358979323847$.
Mathlib proves $p<\pi<q$. For a positive tolerance $t$ and positive
integer $k=M-1$, `cutoff_certificate` accepts two rational tests

$$
tq^2 < 8\frac{3k}{12k^2+1},
\qquad
8\frac{1}{4(k+1)} < tp^2 .
$$

The first-order lower bound for $T_k$ gives $E_k>t$. The zeroth-order
upper bound for $T_{k+1}$ gives $E_{k+1}<t$. Strict decrease extends
the two comparisons to every count. These tests suffice for the final
seven rows. At $t=1/10$ the crude upper bound at $m=2$ is too large.
The signed five-term expansion from `Tail` gives the stronger upper
bound needed there. Lean checks the arithmetic without summing up to
the proposed cutoff.
