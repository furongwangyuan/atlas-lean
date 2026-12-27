import TransmissionGrid
import Exact
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Normalized transmission error

The whole-band mass and transform remove the integrals from the grid bound.
All parameters are positive. The index n counts the finite interior cuts, so
the grid has n + 1 bins, including its unbounded tail.
-/

open Real Filter Topology

namespace TransmissionGrid

variable {S B u : ℝ}

/-- Closed transmission at the evaluation amount 2u. -/
noncomputable def target (S B u : ℝ) : ℝ :=
  Real.exp (π * B / 2 * (1 - √(1 + 4 * S * (2 * u) / (π * B))))

/-- Signed error with the fit reused at twice the absorber amount. -/
noncomputable def residual (S B u : ℝ) (n : ℕ) : ℝ :=
  target S B u - FrozenBand.frozen S B (cuts (n := n) u) u (2 * u)

/-- The frozen value is strictly too low. The upper bound is uniform in the
strength, overlap parameter and fitting amount. -/
theorem normalized_bound (n : ℕ) (hS : 0 < S) (hB : 0 < B) (hu : 0 < u) :
    0 < residual S B u n ∧ residual S B u n ≤ 1 / (4 * (n + 1 : ℝ)^2) := by
  have h := quadratic_bound n hS hB hu
  dsimp only at h
  rw [MalkmusExact.density_mass hS hB,
    MalkmusExact.transmission hS hB (show 0 ≤ 2 * u by positivity)] at h
  exact h

/-- The reuse error tends to zero, with no truncation of the final bin. -/
theorem residual_tendsto (hS : 0 < S) (hB : 0 < B) (hu : 0 < u) :
    Tendsto (residual S B u) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / (4 * (n + 1 : ℝ)^2)) atTop (𝓝 0) := by
    have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).div_const 4
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, div_pow, one_pow,
      div_div, mul_comm _ (4 : ℝ)] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (normalized_bound n hS hB hu).1.le)
    (fun n => (normalized_bound n hS hB hu).2)

/-- The frozen transmission converges to the closed whole-band law. -/
theorem grid_tendsto (hS : 0 < S) (hB : 0 < B) (hu : 0 < u) :
    Tendsto (fun n : ℕ => FrozenBand.frozen S B (cuts (n := n) u) u (2 * u))
      atTop (𝓝 (target S B u)) := by
  have hc : Tendsto (fun _ : ℕ => target S B u) atTop (𝓝 (target S B u)) :=
    tendsto_const_nhds
  simpa only [residual, sub_sub_cancel, sub_zero] using hc.sub (residual_tendsto hS hB hu)

#print axioms TransmissionGrid.normalized_bound
#print axioms TransmissionGrid.residual_tendsto
#print axioms TransmissionGrid.grid_tendsto

end TransmissionGrid
