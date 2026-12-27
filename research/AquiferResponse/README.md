# Theis drawdown, storage and parameter recovery

How much information does one observation carry? How much changes with a second reading? In this ideal confined aquifer, one positive reading permits every positive transmissivity, with a sharp upper bound on storativity. Two strictly ordered readings at different similarity scales determine both parameters if the withdrawal rate is known. When the reading intervals meet and still permit a strictly ordered pair, compatible transmissivities have no finite upper bound.

This companion starts at the [Theis contribution](https://github.com/furongwangyuan/atlas-lean/commit/51816d6882da14193edb0501d9ebab187e58db89) for [ATLAS #61784](https://github.com/facebookresearch/atlas-lean/pull/61784). It imports the existing [solution](../../library/PhyslibExt/EarthScience/Theis.lean) and its [well function](../../library/PhyslibExt/EarthScience/Theis/Basic.lean). The supplementary files live outside the library. They describe mathematical consequences of the constant-rate similarity model. No field validation is claimed.

## Results

| Question | Finding | Proof |
| --- | --- | --- |
| [Where does the water come from?](Storage.md) | The cumulative radial integral is $Qt$. Unique quantile radii scale like $\sqrt{Tt/S}$. The median radius is about $1.03425\sqrt{Tt/S}$. | [Storage](Storage.lean) |
| [Which parameters fit one reading?](Envelope.md) | Each positive storativity below the maximum permits exactly two transmissivities. At the maximum there is just one. | [Envelope](Envelope.lean) |
| [What determines the similarity coordinate?](Ratio.md) | $W(ku)/W(u)$ decreases bijectively from 1 to 0 for $k>1$. The sharp absolute inverse error constant in log ratio is $1/(k-1)$. | [Ratio](Ratio.lean), [Conditioning](Conditioning.lean) |
| [When can the pair be recovered?](Calibration.md) | For strictly positive readings with $b<a$ the fit is unique at fixed rate. Unknown rate leaves one common scaling. Independent data intervals give sharp coordinate and transmissivity bounds. | [Measurements](Measurements.lean), [Bands](Bands.lean) |

## Reproduction

From the repository root, with the project's Lean environment and Python 3.11 or later, run

```sh
python3 -IB research/AquiferResponse/verify.py
cd research/AquiferResponse
python3 -IB storage.py
python3 -IB envelope.py
python3 -IB ratio.py
python3 -IB calibration.py
```

The [Lean driver](verify.py) builds the eight original library and test targets and required Mathlib imports, then checks the six supplements individually and together in a temporary directory. It checks 104 named axiom reports and rejects dependencies beyond the three standard ones listed in the driver.

The [storage](storage.py), [one-reading](envelope.py) and [calibration](calibration.py) examples use rational integral bounds. The [ratio checks](ratio.py) use synthetic evaluations, quadrature and inverse tests. Numerical outputs are separate from the Lean proofs. The numerical programs need only the Python standard library, with assertions enabled.
