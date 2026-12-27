# Counting noise under incomplete detection

A measured count histogram can leave the efficiency uncertain even with exact probabilities. Start with the [worked example and sharp cutoff](Threshold.md). For a device that independently retains each event, the observed distribution $(1/6,2/3,1/6)$ on zero, one and two counts is compatible with every efficiency from about 78.87% through 100%. At 80% the source law is $(1,70,25)/96$. At 100% it is the observed law itself.

This study builds on the [local generating function theorem](../../library/MathlibExt/Combinatorics/Enumerative/AnalyticMeanVarianceLocal.lean) in the [revised fork commit](https://github.com/furongwangyuan/atlas-lean/commit/7c0803662af89f4f7e59b2d941cff19f5a3b9a8a) for [ATLAS #61765](https://github.com/facebookresearch/atlas-lean/pull/61765). The additional results live outside the library.

## What is specified?

| Information | Result | Lean sources |
| --- | --- | --- |
| [Local probability generating series](Thinning.md) | Affine substitution, composition, the two moment transformations and recovery at known positive efficiency | [Thinning](Thinning.lean) |
| [Two moments, allowing arbitrary nonnegative source variance](Bounds.md) | Exact feasible calibration interval, joint mean and Fano factor range, degenerate cases | [Bounds](Bounds.lean) |
| [An integer-valued source with finite support](Lattice.md) | Exact variance floor at fixed mean with a construction on at most three values | [Lattice](Lattice.lean) |
| [Two measured moments with integer support](Threshold.md) | A single explicit lower efficiency cutoff in the underdispersed case | [Cutoff](Cutoff.lean), [Model](Model.lean) |
| [One complete measured histogram](Threshold.md) | The moment cutoff is attained and stays sharp even with every output probability known | [Histogram](Histogram.lean) |

The analytic calculation assumes local generating series for both random variables when identifying their moments. The inverse problem uses the two binomial thinning moment equations. The finite histogram result imposes equality of the generating polynomials. These distinctions matter because two moments alone generally cannot certify agreement with a specified full distribution. All examples use exact synthetic inputs. No device-specific data or statistical confidence intervals are assumed.

## Reproduce

In the repository's configured Lean environment, run the [driver](verify.py) from the root, followed by the standard-library Python programs.

```sh
python3 -IB research/CountingNoise/verify.py
cd research/CountingNoise
python3 -IB thinning.py
python3 -IB bounds.py
python3 -IB lattice.py
python3 -IB threshold.py
```

The driver builds the original theorem, [test module](../../library/tests/MathlibExtTest/Combinatorics/Enumerative/AnalyticMeanVarianceLocal.lean) and Mathlib imports. It checks 72 named axiom reports from six supplementary modules separately and together. The temporary environment is discarded on exit.

The exact arithmetic checks cover [binomial coefficients](thinning.py), [calibration intervals](bounds.py), [finite-support constructions](lattice.py) and [the sharp threshold](threshold.py). They complement the Lean proofs by testing the formulas through independent computations.
