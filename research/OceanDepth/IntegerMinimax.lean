import Grid
import Minimax

/-!
# Three whole-metre observations

Allowed measurement depths are the integer metres 200 through 400. A full
curve on this grid cannot give a uniformly better deterministic error radius
than the three observations at 200, 294 and 400 metres.
-/

open Set

namespace OceanDesign

/-- The grid of allowed depths in the worked example. -/
def depthGrid : Set ℝ := {x | ∃ n : ℕ, 200 ≤ n ∧ n ≤ 400 ∧ x = (n : ℝ)}

private theorem grid_inside : depthGrid ⊆ Icc 200 400 := by
  rintro _ ⟨n, hn, hm, rfl⟩
  exact ⟨by exact_mod_cast hn, by exact_mod_cast hm⟩

/-- Exact rational radii per unit of absolute wind error on the grid. -/
theorem grid_factors :
    gain 200 400 294 = 85709 / 638692400 ∧
    eddyGain 200 400 294 = 19466523 / 319346200 ∧
    mixingGain 200 400 294 = 2498470800 / 1596731 := by
  unfold eddyGain mixingGain
  rw [grid_gain]
  norm_num

/-- The integer-depth design is optimal even among estimators using all 201 depths. -/
theorem grid_minimax {ε : ℝ} (hε : 0 < ε) :
    guarantees 200 depthGrid ε (three 200 294 400) (radii 200 294 400 ε) ∧
    ∀ estimate r, guarantees 200 depthGrid ε estimate r →
      ε * (85709 / 638692400) ≤ r.A ∧ ε * (19466523 / 319346200) ≤ r.B ∧
      ε * (2498470800 / 1596731) ≤ r.U := by
  have ha : (0 : ℝ) < 200 := by norm_num
  have hb : (294 : ℝ) ∈ Ioo 200 400 := ⟨by norm_num, by norm_num⟩
  have bandOn : ∀ x ∈ depthGrid, |perturbation 200 400 294 x| ≤ 1 := by
    rintro _ ⟨n, hn, hm, rfl⟩
    exact grid_band_nat hn hm
  constructor
  · intro y _ f hf
    exact three_upper (S := depthGrid) ha hb ⟨200, le_rfl, by decide, by norm_num⟩
      ⟨294, by decide, by decide, by norm_num⟩ ⟨400, by decide, le_rfl, by norm_num⟩ hf
  · intro est r h
    rw [← grid_factors.1, ← grid_factors.2.1, ← grid_factors.2.2]
    exact universal_lower ha hb hε grid_inside bandOn h

#print axioms OceanDesign.grid_factors
#print axioms OceanDesign.grid_minimax

end OceanDesign
