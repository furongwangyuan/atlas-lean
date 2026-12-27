# How much error does monotone transport force?

A linear transport rule approximates a shift by a prescribed number
of grid cells. On the integer line the [ATLAS result](../../library/MathlibExt/Analysis/Numerical/GodunovOrderBarrier.lean)
shows that a monotone rule cannot reproduce every quadratic unless it
takes an exact integer step. This study quantifies the error and asks
what happens when we permit negative weights.

Write the mean offset as $\mu=k+t$ with integer $k$ and $0\le t\le1$.
The signed Courant number is $-\mu$. One step with nonnegative weights
and unit sum has quadratic error at least $t(1-t)h^2$ on a monic
quadratic sampled at spacing $h$. At a half step the minimum is $h^2/4$.
Two consecutive half steps cost at least $h^2/2$ if every conditional
row has that same mean, even when one full step could be exact.

## From a single step to a wave

* [One step](Quantitative.md) gives the exact excess variance and a sharp
  penalty for mass outside the two adjacent grid points.
* [Successive steps](Composition.md) allows dependence on earlier steps.
  It explains how requiring only marginal means lets coordinated
  rounding recover a translation that conditional means preclude.
* [Advection](Advection.md) distinguishes position variance on the line
  from concentration variance on a periodic grid.
  When every active pair spans at most a half turn of a Fourier mode,
  the adjacent rule minimizes the energy loss. Every larger cutoff
  admits a strict reversal. A wider stencil can preserve a wave even
  as it spreads a localized impulse.

## When the update can overshoot

With independently assignable data in $[0,1]$, the negative mass $\eta$
is the largest possible one-step undershoot. The maximum output is
$1+\eta$. On a periodic grid first combine all weights that read the
same cell when computing this range.

* [Quadratic reproduction](Signed.md) gives the minimum absolute error
  at every cap on $\eta$ for a stencil containing the adjacent pair.
* [Cubic reproduction](Extrema.md) classifies the quadratic minimizers
  on arbitrary real nodes. On the integers from $-R$ to $R$, at a half
  step the cheapest quadratic rule uses $\eta=1/(4R(R+1))$ but has
  absolute cubic defect $(2R+1)/8$ in grid units. For integer $R\ge2$,
  another $(2R+1)/(8R^2(R^2-1))$ of negative mass eliminates the defect.
* [Symmetric pairs](Pairing.md) give a different outcome. When all
  available pairs are centered about the middle of the target cell,
  exactness through degree $2m+1$ has the same minimum cost as through
  degree $2m$, whenever feasible. The active nodes can change.

These are finite linear rules. A local range estimate alone does not
establish time stability. The notes give the assumptions and the parts
proved analytically.

## Reproduce the results

This English, AI-assisted companion study is based on the
[Godunov contribution](https://github.com/facebookresearch/atlas-lean/pull/61772).
It leaves the library, tests and graph of that branch unchanged.
Use the repository's Lean toolchain and dependencies and Python 3.11
or later. From this directory run

```sh
python3 -IB verify.py
python3 -IB composition.py
python3 -IB advection.py
python3 -IB signed.py
python3 -IB extrema.py
python3 -IB pairing.py
```

[The Lean verifier](verify.py) builds the library and its test target,
compiles the six files with warnings treated as errors, and imports the
results together. It checks 59 named theorem reports twice and accepts
only `propext`, `Classical.choice` and `Quot.sound` in their dependencies.

| Proof | Formal scope |
| --- | --- |
| [Quantitative](Quantitative.lean) | Variance identity, minimum, equality cases and sharp penalty |
| [Composition](Composition.lean) | Finite conditional paths, accumulation, bounds and equality cases |
| [Wave](Wave.lean) | Pairwise energy identity, half-turn bound, penalty and counterexamples beyond the cutoff |
| [Signed](Signed.lean) | Range, quadratic lower bound and attainment under a prescribed cap |
| [Extrema](Extrema.lean) | Cubic error and threshold on symmetric integer stencils, with the radius-one obstruction |
| [Pairing](Pairing.lean) | Compression and lifting under the same absolute coefficient budget |

The standalone checks for [composition](composition.py),
[advection](advection.py), [quadratic](signed.py) and [cubic](extrema.py)
accuracy and [paired interpolation](pairing.py) use the Python standard
library. They test finite examples and independent certificates. General
claims about real-node ties, alternation and wave uniqueness are proved
in the accompanying notes.
