import Design

/-!
# A certificate for whole-metre observations from 200 to 400 metres

For the middle depth 294, the lower slack of the alternating response
has a linear factor and a quadratic factor. Their signs agree on both
sides of the open gap from 294 to 295. The upper bound needs no gap.
-/

namespace OceanDesign

/-- Exact northern error per unit of wind error for the whole-metre design. -/
theorem grid_gain : gain 200 400 294 = 85709 / 638692400 := by
  norm_num [gain, numer, denom]

/-- Expand the quadratic around the nearer edge of the excluded gap. -/
private theorem grid_slack {x : ℝ} (hx : 0 < x) (hd : x ≤ 294 ∨ 295 ≤ x) :
    0 ≤ numer 200 400 x - gain 200 400 294 * denom 200 400 x := by
  rw [grid_gain]
  rcases hd with hl | hr
  · have h := sub_nonneg.mpr hl
    calc
      0 ≤ (294 - x) * ((294 - x) * (51425400 * x + 6878307600) + 17345565600)
          / 638692400 := by positivity
      _ = _ := by unfold numer denom; ring
  · have h := sub_nonneg.mpr hr
    have h' : 0 ≤ x - 294 := by linarith only [hr]
    calc
      0 ≤ (x - 294) * ((x - 295) * (51425400 * x + 6929733000) + 4703235000)
          / 638692400 := by positivity
      _ = _ := by unfold numer denom; ring

/-- All measurements outside the gap obey the same sharp unit error cap. -/
theorem grid_band {x : ℝ} (hx : x ∈ Set.Icc (200 : ℝ) 400) (hd : x ≤ 294 ∨ 295 ≤ x) :
    |perturbation 200 400 294 x| ≤ 1 := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 200) hx.1
  have hpos : 0 < ((200 : ℝ) + 400) * x := by positivity
  have hs := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have hm : 0 ≤ gain 200 400 294 * denom 200 400 x := by
    rw [grid_gain, denom]
    exact mul_nonneg (by positivity) (mul_nonneg hs (by positivity))
  have hl := grid_slack hp hd
  unfold numer at hl
  rw [perturbation, abs_le, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · linarith only [hl]
  · linarith only [hs, hm]

/-- In particular, the cap holds on the entire integer grid. -/
theorem grid_band_nat {n : ℕ} (hn : 200 ≤ n) (hn' : n ≤ 400) :
    |perturbation 200 400 294 (n : ℝ)| ≤ 1 := by
  refine grid_band (x := (n : ℝ)) ⟨by exact_mod_cast hn, by exact_mod_cast hn'⟩ ?_
  rcases le_or_gt n 294 with hl | hr
  · left
    exact_mod_cast hl
  · right
    have h : 295 ≤ n := hr
    exact_mod_cast h

#print axioms OceanDesign.grid_gain
#print axioms OceanDesign.grid_band
#print axioms OceanDesign.grid_band_nat

end OceanDesign
