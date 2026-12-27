# Sharp variance bound for a monotone linear stencil

Let the nonnegative weights cᵢ on a finite subset S of the integers have sum one and mean μ=k+t, for integral k and 0≤t≤1. Let V be the weighted mean of (i−μ)², and let M be the mass at all indices other than k and k+1. Then

    V ≥ t(1−t) + 2M.

The offset convention in the [ATLAS update](../../library/MathlibExt/Analysis/Numerical/GodunovOrderBarrier.lean#L48-L71) has μ equal to the negative of the Courant number. For a monic quadratic centered at the departure point, V is exactly the numerical error on a unit grid. A half-cell displacement forces at least one quarter of a unit of error. For spacing h this becomes h²/4.

## Proof and equality cases

Expanding and using the mass and moment identities gives

    V − t(1−t) = ∑ cᵢ(i−k)(i−k−1).

Each factor product is zero at k and k+1 and at least two elsewhere on the integer lattice. Consequently V=t(1−t) precisely when every other active weight vanishes. Weights 1−t and t on the two adjacent points attain the lower bound. The constant 2 on M is also best possible. Giving weights 1/2 to −1 and 2 yields μ=1/2, V=9/4 and M=1.

## Lean verification

[Quantitative.lean](Quantitative.lean) proves the identity, strengthened inequality, equality characterization, attainment and optimality of 2. A separate example handles a negative half-step.

For successive updates see [Composition.md](Composition.md). For the physical units and the frequency response see [Advection.md](Advection.md). [Signed.md](Signed.md) measures the range violation necessary for exact quadratic transport. The [reproduction instructions](README.md) cover each Lean check.
