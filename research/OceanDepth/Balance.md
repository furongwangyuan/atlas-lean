# When two ocean depth balances agree

The complete scalar scaling in Nikurashin and Vallis (2012), equation (4.4), has the four terms of the Levermann–Griesel (2004) balance. The middepth theorem uses the further reduction (4.8), which drops mixing-driven upwelling. With fixed positive northern and wind coefficients and a nonnegative eddy coefficient, the two predicted positive depths agree exactly at zero mixing. This is conditional on matching the effective coefficients and comparing the same scalar depth coordinate.

## Physical quantities and conventions

Use metres (m), seconds (s) and kilograms (kg). Let `d > 0` be the number to compare. Write `A d² + B d = W + U/d`, with every term in m³/s. The letters in the table refer to this comparison. In particular, `B` here denotes an eddy coefficient.

| Term | Nikurashin–Vallis, pp. 1660–1661 | Levermann–Griesel, pp. 1–2 | SI unit of coefficient |
| --- | --- | --- | --- |
| Northern removal `A d²` | `A = Δb/f₃` | `A = γₙ g Δρ` | m/s |
| Return magnitude `B d` | `B = Kₑ Lₓ/ℓₛ` | `B = γgm = Lᴰₓ v_ed` | m²/s |
| Ekman input `W` | `W = τ₀ Lₓ/(ρ₀ f₁)` | `W = 2γₑ = τ Lᴰₓ/(ρ f*)` | m³/s |
| Mixing supply `U/d` | `U = κᵥ Lₓ Lᵧ` | `U = γᵤ = Kᵥ Aᵤ` | m⁴/s |

Here `Lᴰₓ` denotes the Drake Passage latitude-circle length. The basin span `Lₓ` has a different geographical definition. Matching means equality row by row. A common positive multiplier on all four rows preserves the equation's solutions while rescaling the transports. It is sufficient to match the ratios `B/A`, `W/A`, `U/A` for `A>0`. These are precisely the coefficients after clearing the positive depth and dividing by `A` to obtain a monic cubic. Equality of one root is weaker.

- Wind stress is eastward, in kg m⁻¹ s⁻². The Coriolis quantities are positive magnitudes, in s⁻¹. Southern return is subtracted from the wind transport in `Ψ₁ = W − B d`. Its magnitude is added to northern removal when writing the cubic. `Ψ₃ = A d²` and `Ψ₂ = U/d = Ψ₃ − Ψ₁`.
- `Δb` (m/s²) is the positive range of buoyancies of shared outcropping surfaces. `Δρ` (kg/m³) is a prescribed northern minus lower-latitude contrast taken at depth `D` or deeper. The latter is signed. For `g>0` and `γₙ≥0`, the match to `Δb/f₃>0` forces `γₙ>0` and `Δρ>0`. The units of `γₙ` are m³ s/kg. An extra calibration `Δb = g Δρ/ρ₀` and `γₙ = 1/(ρ₀ f₃)` would suffice. Neither model supplies that identification of sampled quantities.
- `D` represents a common Atlantic pycnocline depth and thickness of northward flow. The middepth `h` marks the first isopycnal outcropping only in the southern channel. Nikurashin and Vallis explicitly caution against treating their scale as the main midlatitude thermocline depth. Equating these numerical lengths is a modelling decision. Neither a shared physical surface nor a full dynamical equivalence follows.
- Both `Kₑ` and `κᵥ` are diffusivities (m²/s), but only `κᵥ` enters `U`. With fixed positive areas, zero mixing sets `κᵥ = Kᵥ = 0` and permits `Kₑ > 0`. The weak-mixing scaling treats `Ψ₂` as negligible. The reduced theorem sets it exactly to zero.

## Direct comparison

Clearing the positive depth gives `A d³ + B d² − W d − U = 0`, in m⁴/s. At `U=0` discard the factor `d`. For `A,W>0`, `B≥0` write `r=√(W/A)`, `α=B/(2√(A W))`. Then the unique positive root of the remaining quadratic is

```text
h = r (√(1 + α²) − α) = r/(√(1 + α²) + α).
```

This is the middepth expression with the table's coefficients. The parameter `α = B r/(2W)` uses the wind-only scale. Half the actual return-to-wind ratio at the compensated depth is `B h/(2 W) = α h/r`. The distinction matters for interpreting (4.10).

Let `d` solve the full equation at `U≥0` while `A,B,W` remain fixed. Existence and uniqueness follow from the submitted pycnocline result. Subtracting the balance at `h` and factoring gives

```text
U = d [A(d+h) + B] (d−h).
0 ≤ d−h ≤ U / [h (2 A h + B)].
```

The multiplier of `d−h` is strictly positive. Hence strict deepening occurs exactly when `U>0`. It also grows with `d≥h`, giving the bound. This proves convergence to `h` as `U→0⁺`. Dividing by positive `U` before taking the limit gives `(d−h)/U → 1/[h (2 A h+B)]`. The bound is sharp to first order. Holding pressure difference fixed instead of density contrast changes the coefficient law through `Δp=gDΔρ`. The argument does not address that parametrization or stability under evolving density feedback.

A separate identity compares the result to the **wind-only** depth `r`.

```text
A U − B W = (A d + B) (A d² − W).
```

Thus `d<r`, `d=r` or `d>r` according as `A U` is smaller than, equal to or larger than `B W`. For `B=0`, the zero-mixing depth already equals `r`.

### An additional sign condition

Nonnegative northern transport does not ensure a positive southern residual when mixing is present. For example, `(A,B,W,U)=(1,1,1,10)` admits `d=2`, giving `Ψ₃=4`, `Ψ₂=5` and `Ψ₁=−1`. In contrast, `Ψ₁=A h²>0` at the unmixed depth. If the intended regime requires residual inflow and `B>0`, put `z=W/B`. The identity

```text
U − A z³ = (d−z) [A(d² + d z + z²) + B d]
```

shows that `W−B d>0` exactly when `U<A z³`. When `B=0` the residual is simply `W>0`. This additional condition is a physical interpretation check proved here and tested in fractions. The submitted pycnocline theorem only constrains the sign of the northern transport.

## Reproducible examples

The illustrative values on p. 1660 are `τ₀=0.2`, `ρ₀=1000`, `f₁=f₃=10⁻⁴`, `Δb=10⁻²`, `Kₑ=10³`, `κᵥ=10⁻⁵` in SI units and `Lₓ=5000`, `Lᵧ=10000`, `ℓₛ=1000` in km. Converting lengths to metres gives `(A,B,W,U)=(100,5000,10⁷,5×10⁸)`. Thus `A U=B W` **exactly for these rounded inputs**.

| Calculation | Depth (m) | Interpretation |
| --- | ---: | --- |
| Wind only, `B=U=0` | 316.2277660 | Equation (4.7) |
| Eddy return with `U=0` | 292.2144385 | Equations (4.8)–(4.9) |
| Both processes retained | 316.2277660 | Equation (4.4), opposing fluxes each 1.5811388 Sv |

In the full scaling, the cancellation value is `κᵥ = Kₑ τ₀ Lₓ f₃/(ℓₛ ρ₀ f₁ Δb Lᵧ)`, equal here to 10⁻⁵ m²/s. At 99% and 101% of that value, holding all other inputs fixed, the depths are 316.0116965 and 316.4434337 m. The very same reduction therefore admits both signs of the deviation from the wind-only depth.

The 24.0133275 m increase from the second to the third row is below the 26.9702760 m upper bound. One Sverdrup is 10⁶ m³/s. The equality in the first and last rows is a property of this calibration. It gives no evidence that either opposing flux vanished. The calculation evaluates the displayed scaling equations, without fitting observations or reconstructing a numerical circulation model.

The following small examples use fixed units for algebraic tests.

- `(A,B,W)=(1,1,6)` gives `h=2` at `U=0`. At `U=18` the balance reads `9+3=6+6` at `d=3`. Depth 2 fails. With `U=2` and `W` lowered to 5, depth 2 works again. The fixed-wind qualifier is essential.
- `(1,1,6,0)` and `(1/2,2,6,0)` both admit depth 2, but have different cubics even after normalization. They give different residuals at depth 3.
- Halving wind input by dropping the factor 2 or reversing the return sign fails at the original depth. The latter error makes depth 3 solve the unmixed equation instead.
- `(−1,3,2,0)` has polynomial roots 1 and 2, and both violate nonnegative northern transport. If `γₙ=0`, a negative `Δρ` can still give `A=0`. The admissible solution `(0,2,6,0), d=3`, the no-wind solution `(1,0,0,8), d=2`, and the all-zero continuum are outside the middepth assumptions. So is the spurious polynomial root zero.

## Sources and equation references

1. M. Nikurashin and G. Vallis, [*A Theory of the Interhemispheric Meridional Overturning Circulation and Associated Stratification*](https://gkvallis.github.io/papers/Nikurashin_Vallis12.pdf#page=8) (2012). [p. 1659](https://gkvallis.github.io/papers/Nikurashin_Vallis12.pdf#page=8) defines the depth after (3.9). [p. 1660](https://gkvallis.github.io/papers/Nikurashin_Vallis12.pdf#page=9), §4a, (4.1)–(4.4) gives the complete scaling, mentions the Gnanadesikan connection and distinguishes the northern closure. [p. 1661](https://gkvallis.github.io/papers/Nikurashin_Vallis12.pdf#page=10), (4.7)–(4.10) gives the two wind-driven approximations and the thermocline caveat.
2. A. Levermann and A. Griesel, [*Solution of a model for the oceanic pycnocline depth*](https://www.pik-potsdam.de/~anders/publications/levermann_griesel04.pdf) (2004). [p. 1](https://www.pik-potsdam.de/~anders/publications/levermann_griesel04.pdf#page=1), §1, paragraph 3, (1)–(4) gives the four fluxes. [p. 2](https://www.pik-potsdam.de/~anders/publications/levermann_griesel04.pdf#page=2), (5) gives the cubic. Equations (6)–(9) reparametrize by pressure.
3. A. Levermann and J. J. Fürst, [*Atlantic pycnocline theory scrutinized using a coupled climate model*](https://www.pik-potsdam.de/~anders/publications/levermann_fuerst10.pdf) (2010), [p. 1](https://www.pik-potsdam.de/~anders/publications/levermann_fuerst10.pdf#page=1), §1, paragraphs 2–3 and text after (1). These give the external contrast and its sampling depth.
4. J. J. Fürst and A. Levermann, [*A minimal model for wind- and mixing-driven overturning*](https://www.pik-potsdam.de/~anders/publications/fuerst_levermann12.pdf#page=3) (2012), [p. 241](https://www.pik-potsdam.de/~anders/publications/fuerst_levermann12.pdf#page=3), §2.1, (2) and text after (5). This supports the Coriolis magnitude and density subtraction order. The upper-box sampling there differs from the preceding reference.

## Reproduction

[Balance.lean](Balance.lean) imports [SouthernOceanMiddepth](../../library/PhyslibExt/EarthScience/SouthernOceanMiddepth.lean#L88) and [PycnoclineVolumeBalance](../../library/PhyslibExt/EarthScience/PycnoclineVolumeBalance.lean#L101). It uses `eddy_compensated_depth_iff`, `IsBalanced`, `isBalanced_iff` and `existsUnique_depth` to derive the comparison, limiting response and wind threshold.

Run `python3 -IB checks.py`. The [script](checks.py) tests two independent calibrations, 1,050 rational depth pairs and 6,300 rescalings at roots and nonroots. It brackets each SI depth using 110 bisections with exact rational endpoints before comparing the result to the explicit formula. The [main instructions](README.md) cover the Lean build.
