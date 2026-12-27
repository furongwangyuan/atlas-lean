# Plume heights and frozen transmission grids

This study examines two consequences of idealized Earth science models.
A plume can keep rising after it becomes neutrally buoyant. A band
coefficient fitted at one absorber amount will generally give a biased
transmission at a different amount. The papers below derive quantitative
bounds, and the accompanying code checks the formal and numerical claims.

The inputs are three independent ATLAS contributions at the commits
listed below. This comparison lives in a separate research directory on
the author's fork. The ATLAS library sources and tests here are the same
as those at the three input commits.

| Input | Source revision | Submission |
| --- | --- | --- |
| Self-similar pure plume | [858d18bf](https://github.com/furongwangyuan/atlas-lean/commit/858d18bf0fbd2ecbebf9ba9b02af5fdbb8fac031) | [#61768](https://github.com/facebookresearch/atlas-lean/pull/61768) |
| Stratified rising plume | [b354a933](https://github.com/furongwangyuan/atlas-lean/commit/b354a9331b95b5b39463036e2bd96e4d474ccde4) | [#61779](https://github.com/facebookresearch/atlas-lean/pull/61779) |
| Malkmus absorption bins | [e259c693](https://github.com/furongwangyuan/atlas-lean/commit/e259c6938dc82a58e1691ad67ee99274913a61e3) | [#61777](https://github.com/facebookresearch/atlas-lean/pull/61777) |

## Results

### How high does the plume rise?

Let $L=(F/N^3)^{1/4}$, with positive source buoyancy flux $F$, buoyancy
frequency $N$ and entrainment coefficient $\alpha$. The ascending branch
is unique in its interior. Its maximum height $H$ satisfies

$$
1.366122154616415038 \le \sqrt{\alpha}\,H/L
\le 1.366122154616415039 .
$$

At $\alpha=1/8$ the plume becomes neutral at approximately $2.93524L$
and reaches the top at approximately $3.86398L$. The last **24.04%** of
the rise occurs above the neutral level. The result concerns this
steady top-hat model. The enclosure width measures calculation error.

* [Existence, uniqueness and the weak-stratification limit](Plume.md)
  constructs a solution analytically using signed buoyancy flux.
* [Numerical height enclosures](PlumeHeights.md) gives a convergent series
  and an explicit bound on both tails.
* [Comparison](Compare.lean), [uniqueness](Uniqueness.lean) and
  [scaling](Entrainment.lean) are Lean proofs for supplied branches.
  The construction of a branch and the numerical value of the constant
  have separate analytic arguments.

### What happens when a fitted coefficient is reused?

Fit a coefficient in each bin at positive amount $u$. Holding the bins
and coefficients fixed overestimates transmission at $0<v<u$ and
underestimates it at $v>u$. For $v>0$ with $v\ne u$, a genuine
interior split strictly reduces absolute error. At $v=0$ all partitions
give transmission one. Moving cuts without preserving the old boundaries need not improve it.

At $v=2u$ the error is the mass-weighted sum of the within-bin
variances of $e^{-uK}$. Using $n$ intervals
of equal width in $e^{-uK}$ bounds the error by $1/(4n^2)$, including
the entire unbounded range of absorption coefficients $K$. The
[quadratic calculation](Quantization.md) explains this change of variable.

| Question | Argument or formal proof |
| --- | --- |
| Which side of the fit gives a positive prediction bias? | [FrozenBand.lean](FrozenBand.lean) |
| When does merging bins increase error? | [Refinement.lean](Refinement.lean) |
| Does the density integrate to one and give the closed band law? | [Exact.lean](Exact.lean) |
| How much mass can lie above a specified absorption coefficient? | [Tail.lean](Tail.lean) |
| What is the error at twice the fit? | [TransmissionGrid.lean](TransmissionGrid.lean) and [NormalizedGrid.lean](NormalizedGrid.lean) |
| Which cuts minimize the leading error at an arbitrary positive evaluation amount? | [Finite bounds and limiting coefficients](MultiAmount.md) and [direct quantile construction](QuantileGrid.md) |
| What does sharing cuts across several amounts cost? | [Joint limiting coefficient](JointLimit.md) |

The optimal-density and shared-grid calculations are analytic results.
The [enclosure methods](enclosures.md) explain how the integer scripts
account for rounding and transcendental-function remainders.

### One 64-bin partition for three absorber amounts

Set $S=1$, $B=1/100$, $u=10$ and evaluate at $5,20,40$. The objective is
the sum of the three absolute errors. Opposite signs cannot cancel.
A [finite search and reverse verification](RunnerUp.md) covers 314
candidate interior cuts. The [continuous calculation](ContinuousBounds.md)
then removes the candidate restriction by bounding the optimum between
two discrete problems. Both approaches use 63 finite cuts and the
unbounded last bin.

| Common design | Sum of absolute errors, rounded |
| --- | ---: |
| Uniform in $e^{-2.5K}$ | 0.0007732022 |
| Best of the five individual designs tested, selected for $v=5$ | 0.0002005599 |
| Best segmentation using the 314 candidate cuts | 0.0001081333 |
| Feasible grid from the guided calculation | 0.0001058751 |

Over **all** 64-bin interval partitions the minimum lies in
$[0.0001058702769,0.0001058750721]$. Thus the last feasible grid is
within 0.00453% of the global minimum for the specified model and
objective. Improving this sum can increase an individual error.

### Comparing individual designs

For the same $S,B,u$ and 64 bins, a grid tailored separately to each
amount gives the following changes in absolute error. The uniform
comparison uses $w=\min(u,v/2)$ in $e^{-wK}$. The amount-specific
grid uses the quantiles of $[f_K(k)e^{-vk}]^{1/3}$ after normalization.
The [interval computation](quantile_example.py) checks each quantile by
bracketing the cumulative distribution. The three rows use different
cuts, so these improvements cannot be combined into a common design.

| Evaluation amount | Uniform error | Quantile error | Reduction |
| ---: | ---: | ---: | ---: |
| 5 | 0.00003738532 | 0.00002272296 | 39.22% |
| 20 | 0.00001894703 | 0.00001523909 | 19.57% |
| 40 | 0.00005540547 | 0.00002313329 | 58.25% |

## Reproduction

Use a checkout of this branch with the repository's pinned Lean toolchain
and Lake dependencies. Run from the repository root. The numerical
examples use only the Python standard library. Keep assertions enabled.

```sh
cd research/EarthScience
python3 -IB plume_heights.py
python3 -IB replay_cuts.py
python3 -IB verify.py
```

The first two commands check the height constants and the feasible
partitions without running an optimization. [verify.py](verify.py) builds
the seven input modules and the Gaussian-integral dependency. It compiles
nine supplements with warnings treated as errors, then imports them
together and checks the same 51 axiom reports. The only accepted axioms
are `propext`, `Classical.choice` and `Quot.sound`. A cache replay may
display pre-existing linter warnings from the upstream Bessel kernel.

From the same directory, the following commands reproduce the numerical
studies. The searches with larger meshes take longer.

```sh
python3 -IB certificate.py
python3 -IB grid_example.py
python3 -IB adaptive.py
python3 -IB quantile_example.py
python3 -IB shared_example.py
python3 -IB runner_up.py
python3 -IB segmentation_checks.py
python3 -IB continuous_bounds.py
python3 -IB continuous_bounds.py 4096 64
python3 -IB continuous_bounds.py 16384 64
python3 -IB guided_mesh.py 256
```

Two independent floating-point checks, [numerical_limits.py](numerical_limits.py)
and [joint_limits.py](joint_limits.py), illustrate convergence to the
analytic constants. The rigorous interval calculations use separate
integer enclosures. Only the Lean results above are kernel-checked.
