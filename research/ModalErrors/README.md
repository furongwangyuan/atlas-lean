# A common error law for a beam and a plucked string

How many odd sine modes reproduce a plucked string to within one percent?
For the profile below, the minimum is **21 odd modes** for the peak
displacement and **2,027 odd modes** for the relative $L^2$ error in
the slope. A parabolic beam has the same two thresholds for its maximum
slope error and its relative $L^2$ curvature error, respectively.

This study brings together the [beam coefficients](../../library/PhyslibExt/Elasticity/ParabolicSineCoefficients.lean)
from [ATLAS #61794](https://github.com/facebookresearch/atlas-lean/pull/61794)
and the [midpoint pluck coefficients](../../library/PhyslibExt/ClassicalMechanics/WaveEquation/MidpointPluck.lean)
from the contributor's [string branch](https://github.com/furongwangyuan/atlas-lean/commit/04d06a76a119ed0d336b5b1533113102cb03fbc6).
The original ATLAS library files are unchanged from those two commits.

## The identity

For the beam on $0\le t\le1$ take $f(t)=t(t-1)/10$. For the string on
$0\le x\le2$ take $g(x)=\min(x,2-x)/10$. Both variables measure position.
Write $B_m$ and $P_m$ for their sine sums through mode $2m-1$.
All even coefficients vanish, so this retains $m$ nonzero modes.
With the empty sum allowed, set

$$
 E_m=\frac{8}{\pi^2}\sum_{j=m}^\infty\frac1{(2j+1)^2}.
$$

The same number gives all four relative errors below. Each norm uses
the full physical interval of its own profile.

| Error measure | Value | Where the error is largest |
| --- | --- | --- |
| Maximum displacement error of the string divided by $1/10$ | $E_m$ | Midpoint only |
| Maximum slope error of the beam divided by $1/10$ | $E_m$ | Both supports only |
| Squared $L^2$ slope error of the string divided by $1/50$ | $E_m$ | Integrated over $[0,2]$ |
| Squared $L^2$ curvature error of the beam divided by $1/25$ | $E_m$ | Integrated over $[0,1]$ |

Taking the $L^2$ norm of each derivative error gives

$$
 \frac{\lVert g'-P_m'\rVert_2}{\lVert g'\rVert_2}
 =\frac{\lVert f''-B_m''\rVert_2}{\lVert f''\rVert_2}
 =\sqrt{E_m}.
$$

The squared norms are proportional to the corresponding elastic energies
under constant material factors. The calculation concerns initial
configurations. It uses no equation of motion. The string has a corner
at its midpoint, and a single point has no effect on the slope integral.

Two nearby values illustrate the first cutoff. With 20 odd modes,
$E_{20}\approx0.01013000935$. With 21, $E_{21}\approx0.00964781454$.
[The certified counts](Thresholds.md) cover eight tolerances through
$10^{-12}$ under both strict and inclusive comparisons.

## How the calculation works

1. [Coefficients.lean](Coefficients.lean) uses the two library results to
   identify every term, including its sign and the factor of two in length.
   A [quarter-period shift](Profile.md) maps the derivative of the beam
   polynomial to the negative string polynomial. A finite projection
   argument identifies the exact locations of maximum error.
2. [Physical.md](Physical.md) reduces the two derivative integrals to
   one least-squares problem on the unit interval.
   [Loss.md](Loss.md) gives the exact increase in error for arbitrary
   coefficients and arbitrary finite selections of odd modes.
   [Best.md](Best.md) quantifies the additional cost of replacing modes.
3. [Normalization.md](Normalization.md) evaluates the total weight.
   [Coupling.lean](Coupling.lean) proves the tail identity, the optimal
   selection of modes and an inverse test for missing modes.
   [Tail.md](Tail.md) derives rational upper and lower bounds at every
   order, with an exact enclosure width. [Thresholds.lean](Thresholds.lean)
   uses adjacent counts to prove minimality without summing billions of terms.

The statements about optimal selection refer to squared derivative error
in this odd-mode family. The maximum errors refer to the Fourier partial
sums with their prescribed coefficients.

## Reproduce the results

Use the pinned Lean toolchain, Lake dependencies and Python 3.11 or later.
From the repository root run

```sh
python3 -IB research/ModalErrors/verify.py
python3 -IB research/ModalErrors/profile.py
python3 -IB research/ModalErrors/energy.py
python3 -IB research/ModalErrors/check_best.py
python3 -IB research/ModalErrors/tail.py
```

[verify.py](verify.py) builds the two input modules and their regression
tests, checks each supplementary file with warnings treated as errors
and repeats the 95 listed axiom reports in one Lean environment.
[profile.py](profile.py) checks the signed coefficients by quadrature.
[energy.py](energy.py) integrates the squared errors on the physical
intervals and perturbs cosine fits. [check_best.py](check_best.py)
enumerates 2,510 small supports using exact fractions.
[tail.py](tail.py) computes rational certificates for minimal counts.

This AI-assisted study is published on the contributor's fork. Its
supplementary files have a separate driver and do not change the
upstream review state.
