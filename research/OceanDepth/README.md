# How well can ocean transport coefficients be measured?

A scalar overturning model balances northern removal and eddy return
against wind and mixing,

$$
 A d^2+B d=W+U/d,\qquad d>0 .
$$

Here $d$ is a depth, $W$ is calibrated wind transport and $(A,B,U)$ are
three effective coefficients. This study asks what the balance predicts,
what observations can identify, and what information extra measurements
actually add. All numerical experiments are synthetic.

## Results

* **Comparing models.** A four-term scaling from Nikurashin and Vallis
  matches the Levermann–Griesel form after identifying the depth variable
  and effective coefficients. The reduced wind-driven prediction omits
  $U/d$. At fixed $A,W>0$ and $B\ge0$, it agrees with the full balance
  exactly at zero mixing. See the [equations and primary sources](Balance.md).
* **Changing the parameters.** If each nonnegative coefficient, including
  $W$, can change independently by a factor from $1/K$ to $K$, with $K\ge1$,
  the depth changes by at most a factor $K^2$ and positive northern transport
  by at most $K^5$. Both bounds are sharp. The [sensitivity analysis](Sensitivity.md)
  also gives conditions for positive residual inflow throughout the box.
* **Recovering the parameters.** Three different exact depths and their
  wind transports determine $(A,B,U)$ if the same three coefficients apply
  at all depths. Two observations can leave an entire interval of possibilities.
  The [inverse calculation](Identification.md) tests the physical signs.
* **Choosing depths.** Suppose we can query steady states at exact depths
  and each reported wind transport has absolute error at most $\varepsilon$.
  The [optimal design](Design.md) uses both endpoints of the allowed interval
  and a unique interior depth between the geometric and arithmetic means.
  It attains the smallest uniform worst-case error for each coefficient,
  even compared with access to the entire noisy response. Read the
  [simultaneous error calculation](ErrorFactors.md) and the
  [adaptive sampling argument](Sampling.md) for the assumptions and proof.
* **Uncertainty in both observations.** Each independent measurement box
  gives two linear inequalities on the coefficients. The [interval study](Intervals.md)
  bounds the feasible coefficients at fixed measurements and explains why
  uniform absolute error can become unbounded across all possible data.

## A worked comparison

Use nominal endpoint depths 200 and 400 m. For each interior whole metre,
generate the wind data from $(A,B,U)=(100,5000,5\times10^8)$ in SI units.
Give every wind measurement an absolute tolerance of 10,000 m³/s.
Which third nominal depth yields the narrowest range of admissible values?

| Depth information | $A$ | $B$ | $U$ |
| --- | ---: | ---: | ---: |
| Exact readings | 294 m | 294 m | 294 m |
| Readings within 0.5 m | 286 m | 286 m | 286 m |
| Within 0.5 m and restricted to [200, 400] m | 286 m | 287 m | 287 m |

These are widths at specified data. The exact-depth solution also has
a separate uniform minimax guarantee. The uncertain-depth rows depend
on the nominal coefficients and the choice of intervals. This experiment
assumes one can select depths. A wind-controlled experiment with depth
as the response requires its own design.

## Inputs

This branch combines the following exact library and test inputs.
The additional work is confined to `research/OceanDepth/` on the personal fork.
It leaves the individual ATLAS submissions unchanged.

| Input | Revision | ATLAS status at preparation |
| --- | --- | --- |
| Southern Ocean middepth | [a6e2df0b](https://github.com/furongwangyuan/atlas-lean/commit/a6e2df0be4dcc369ed4fed256555454d452ea503) | [#61788](https://github.com/facebookresearch/atlas-lean/pull/61788) |
| Pycnocline volume balance | [1bf8a6e7](https://github.com/furongwangyuan/atlas-lean/commit/1bf8a6e774d6e895849feeebaeb50f4e042098b3) | Personal fork |

## Reproduction

With the pinned Lean toolchain, Lake and Mathlib dependencies available,
run these commands from this directory. The numerical scripts need only
Python 3.11 or newer and its standard library. Keep assertions enabled.

```sh
python3 -IB verify.py
python3 -IB checks.py
python3 -IB ocean_sensitivity.py
python3 -IB identification.py
python3 -IB design.py
python3 -IB witness.py
python3 -IB intervals.py
python3 -IB projections.py
```

[verify.py](verify.py) builds both library targets and both test targets,
then checks each supplement in a temporary directory with warnings treated
as errors. A final joint import checks all 57 theorem reports again.
The verifier accepts only `propext`, `Classical.choice` and `Quot.sound`
in those reports.

| Lean files | Scope |
| --- | --- |
| [Balance](Balance.lean) and [Sensitivity](Sensitivity.lean) | Model identities, depth shifts, bounds and sign tests |
| [Identification](Identification.lean) and [ErrorFactors](ErrorFactors.lean) | Inverse formulas, sign tests, nonuniqueness and sharp error bounds |
| [Design](Design.lean) and [Minimax](Minimax.lean) | Optimal depth, perturbation band, indistinguishable pair and minimax result |
| [Grid](Grid.lean) and [IntegerMinimax](IntegerMinimax.lean) | Whole-metre example and exact rational error factors |
| [Boxes](Boxes.lean) | Interval feasibility, rescaling and boundedness arguments |

The accompanying notes distinguish formal results, analytical derivations
and exact numerical checks. In particular, the finite interval-width search
uses rational certificates checked in Python. The [projection check](projections.py)
eliminates variables from the original inequalities by the Fourier–Motzkin
method and compares all 3,594 computed endpoints to the independent
[primal and dual certificates](intervals.py).
