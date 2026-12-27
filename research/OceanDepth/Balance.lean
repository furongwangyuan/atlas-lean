import PhyslibExt.EarthScience.PycnoclineVolumeBalance
import PhyslibExt.EarthScience.SouthernOceanMiddepth
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local comparison of two ocean transport balances

The coefficients are numerical values in fixed units. The two physical scales are identified
only as an explicit modelling choice. The source discussion is in the accompanying README.
-/

namespace OceanBalance

open PhyslibExt.EarthScience.PycnoclineVolumeBalance
open PhyslibExt.EarthScience.SouthernOceanMiddepth
open Real Filter
open scoped Topology

variable {A B W U d h s Lx ls ρ τ K f₁ f₃ Δb : ℝ}

/-- Scaling all four transports by the same positive factor preserves admissible depths. -/
theorem common_scale (hs : 0 < s) :
    IsBalanced (s * A) (s * B) (s * W) (s * U) d ↔ IsBalanced A B W U d := by
  have hf : s * A * d ^ 3 + s * B * d ^ 2 - s * W * d - s * U =
      s * (A * d ^ 3 + B * d ^ 2 - W * d - U) := by ring
  rw [isBalanced_iff, isBalanced_iff, hf, mul_nonneg_iff_of_pos_left hs,
    mul_eq_zero, or_iff_right hs.ne']

/-- Equation (4.4) of Nikurashin and Vallis in transport form. Here U is the numerator
of the mixing flux. Positive northern buoyancy range and frequency ensure admissible sinking.
This identity is algebraic, with the remaining physical signs imposed in the applications. -/
theorem full_balance (hf₃ : 0 < f₃) (hb : 0 < Δb) :
    IsBalanced (Δb / f₃) (K * Lx / ls) (Lx * τ / (ρ * f₁)) U d ↔
      0 < d ∧ Δb * d ^ 2 / f₃ - (τ / (ρ * f₁) - K * (d / ls)) * Lx = U / d := by
  have hn : 0 ≤ Δb / f₃ * d ^ 2 := by positivity
  have hr : Δb * d ^ 2 / f₃ - (τ / (ρ * f₁) - K * (d / ls)) * Lx =
      Δb / f₃ * d ^ 2 + K * Lx / ls * d - Lx * τ / (ρ * f₁) := by
    simp only [div_eq_mul_inv]
    ring
  rw [IsBalanced, and_iff_right hn, hr, sub_eq_iff_eq_add, add_comm (U / d)]

/-- At zero mixing the matched pycnocline equation has exactly the positive depth
in the submitted middepth theorem. This comparison uses the effective coefficients,
without identifying the two papers' density measurements or horizontal domains. -/
theorem matched_depth
    (hL : 0 < Lx) (hls : 0 < ls) (hρ : 0 < ρ) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hf₁ : 0 < f₁) (hf₃ : 0 < f₃) (hb : 0 < Δb)
    (hA : A = Δb / f₃) (hB : B = K * Lx / ls) (hW : W = Lx * τ / (ρ * f₁)) :
    let α := K / (2 * ls) * √(ρ * Lx * f₁ * f₃ / (τ * Δb))
    IsBalanced A B W 0 d ↔
      d = √(τ * f₃ * Lx / (ρ * f₁ * Δb)) * (√(1 + α ^ 2) - α) := by
  intro α
  rw [hA, hB, hW, full_balance hf₃ hb, zero_div, sub_eq_zero]
  conv_lhs => rw [eq_comm]
  exact eddy_compensated_depth_iff (h := d) hL hls hρ hτ hK hf₁ hf₃ hb rfl rfl

/-- With the same positive northern and wind coefficients and nonnegative eddy coefficient,
each nonnegative mixing strength has a unique positive admissible solution. -/
theorem unique_mixed_depth (hA : 0 < A) (hB : 0 ≤ B) (hW : 0 < W) (hU : 0 ≤ U) :
    ∃! d, IsBalanced A B W U d :=
  existsUnique_depth hA.le hB hU (add_pos_of_pos_of_nonneg hA hB)
    (add_pos_of_pos_of_nonneg hW hU)

/-- Compare a solution h without mixing to a solution d with nonnegative mixing,
keeping A > 0, B ≥ 0 and the same wind supply. The upper bound is first-order sharp. -/
theorem mixing_shift (hA : 0 < A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hz : IsBalanced A B W 0 h) (hd : IsBalanced A B W U d) :
    U = d * (A * (d + h) + B) * (d - h) ∧ h ≤ d ∧ (d = h ↔ U = 0) ∧
      d - h ≤ U / (h * (A * (h + h) + B)) := by
  obtain ⟨hh, _, he⟩ := hz
  obtain ⟨hp, _, hf⟩ := hd
  rw [zero_div, add_zero] at he
  have eq : U = d * (A * (d + h) + B) * (d - h) := by
    have hx : U = (A * d ^ 2 + B * d - W) * d := by
      rw [hf, add_sub_cancel_left, div_mul_cancel₀ _ hp.ne']
    rw [hx, ← he]
    ring
  have hpos : 0 < d * (A * (d + h) + B) := by positivity
  have hle : h ≤ d :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (eq ▸ hU) hpos)
  refine ⟨eq, hle, ?_, ?_⟩
  · rw [eq, mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero]
  · apply (le_div_iff₀ (show 0 < h * (A * (h + h) + B) by positivity)).mpr
    rw [eq, mul_comm (d - h)]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hle)
    apply mul_le_mul hle _ (by positivity) hp.le
    linarith only [mul_nonneg hA.le (sub_nonneg.mpr hle)]

/-- Under fixed coefficients, any family of positive balanced depths converges to
the unmixed depth as the nonnegative mixing numerator tends to zero. -/
theorem depth_limit {ι : Type*} {l : Filter ι} {u x : ι → ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hz : IsBalanced A B W 0 h) (hu : ∀ i, 0 ≤ u i)
    (hx : ∀ i, IsBalanced A B W (u i) (x i)) (ht : Tendsto u l (𝓝 0)) :
    Tendsto x l (𝓝 h) := by
  have hs (i : ι) := mixing_shift hA hB (hu i) hz (hx i)
  have hi : Tendsto (fun i => h + u i / (h * (A * (h + h) + B))) l (𝓝 h) := by
    simpa only [zero_div, add_zero] using
      (ht.div_const (h * (A * (h + h) + B))).const_add h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun i => (hs i).2.1) (fun i => ?_)
  exact (sub_le_iff_le_add'.mp (hs i).2.2.2)

/-- For strictly positive mixing tending to zero, the leading change in depth per unit
mixing numerator is the reciprocal of the denominator in the finite upper bound. -/
theorem response_limit {ι : Type*} {l : Filter ι} {u x : ι → ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hz : IsBalanced A B W 0 h) (hu : ∀ i, 0 < u i)
    (hx : ∀ i, IsBalanced A B W (u i) (x i)) (ht : Tendsto u l (𝓝 0)) :
    Tendsto (fun i => (x i - h) / u i) l (𝓝 (1 / (h * (A * (h + h) + B)))) := by
  have hh := hz.1
  have hd := depth_limit hA hB hz (fun i => (hu i).le) hx ht
  have hm : Tendsto (fun i => x i * (A * (x i + h) + B)) l (𝓝 (h * (A * (h + h) + B))) :=
    hd.mul (((hd.add_const h).const_mul A).add_const B)
  have hv : Tendsto (fun i => 1 / (x i * (A * (x i + h) + B))) l
      (𝓝 (1 / (h * (A * (h + h) + B)))) :=
    tendsto_const_nhds.div hm (ne_of_gt (by positivity))
  refine hv.congr' (Eventually.of_forall fun i => ?_)
  have hp := (hx i).1
  apply (div_eq_div_iff (ne_of_gt (by positivity)) (hu i).ne').mpr
  rw [one_mul, (mixing_shift hA hB (hu i).le hz (hx i)).1, mul_comm (x i - h)]

/-- At a positive balanced depth with A,W > 0 and B ≥ 0, mixing and eddy return
exactly cancel at the wind-only depth precisely when A U = B W. The two strict
inequalities distinguish which process has the larger effect on depth. -/
theorem wind_threshold (hA : 0 < A) (hB : 0 ≤ B) (hW : 0 < W)
    (hd : IsBalanced A B W U d) :
    A * U - B * W = (A * d + B) * (A * d ^ 2 - W) ∧
    (d = √(W / A) ↔ A * U = B * W) ∧
    (d < √(W / A) ↔ A * U < B * W) ∧
    (√(W / A) < d ↔ B * W < A * U) := by
  have hp := hd.1
  have he := (isBalanced_iff.mp hd).2.2
  have hid : A * U - B * W = (A * d + B) * (A * d ^ 2 - W) := by
    rw [← sub_eq_zero.mp he]
    ring
  have ht : A * (√(W / A)) ^ 2 = W := by
    rw [sq_sqrt (by positivity), mul_comm, div_mul_cancel₀ _ hA.ne']
  have hs : A * U - B * W = (A * d + B) * A * (d + √(W / A)) * (d - √(W / A)) := by
    rw [hid]
    calc
      _ = (A * d + B) * (A * d ^ 2 - A * (√(W / A)) ^ 2) := by rw [ht]
      _ = _ := by ring
  have hf : 0 < (A * d + B) * A * (d + √(W / A)) := by positivity
  refine ⟨hid, ?_, ?_, ?_⟩
  · conv_rhs => rw [← sub_eq_zero]
    rw [hs, mul_eq_zero, or_iff_right hf.ne', sub_eq_zero]
  · conv_rhs => rw [← not_le, ← sub_nonneg]
    rw [hs, mul_nonneg_iff_of_pos_left hf, sub_nonneg, not_le]
  · conv_rhs => rw [← sub_pos]
    rw [hs, mul_pos_iff_of_pos_left hf, sub_pos]

/-- The rounded SI parameters on p. 1660 satisfy the cancellation threshold exactly.
At the full scaling depth the two nonzero transports have equal magnitudes. -/
theorem rounded_parameters :
    IsBalanced 100 5000 10000000 500000000 (√100000) ∧
    0 < 5000 * √(100000 : ℝ) ∧ 5000 * √(100000 : ℝ) = 500000000 / √(100000 : ℝ) := by
  have hp : 0 < √(100000 : ℝ) := by positivity
  have he : 5000 * √(100000 : ℝ) = 500000000 / √(100000 : ℝ) := by
    rw [eq_div_iff hp.ne', mul_assoc, ← sq, sq_sqrt (by norm_num)]
    norm_num
  refine ⟨⟨hp, by positivity, ?_⟩, by positivity, he⟩
  rw [sq_sqrt (by norm_num), he]
  norm_num

/-- Matched wind and eddy terms at h = 2. The mixed solution at U = 18 is d = 3. -/
theorem explicit_pair :
    IsBalanced 1 1 6 0 2 ∧ IsBalanced 1 1 6 18 3 ∧ ¬ IsBalanced 1 1 6 18 2 := by
  norm_num [IsBalanced]

/-- The signed cubic can have two positive roots that both fail the transport sign. -/
theorem inadmissible_pair :
    ∀ d : ℝ, d = 1 ∨ d = 2 →
      (-1) * d ^ 3 + 3 * d ^ 2 - 2 * d - 0 = 0 ∧ ¬ IsBalanced (-1) 3 2 0 d := by
  rintro d (rfl | rfl) <;> norm_num [IsBalanced]

#print axioms common_scale
#print axioms full_balance
#print axioms matched_depth
#print axioms unique_mixed_depth
#print axioms mixing_shift
#print axioms depth_limit
#print axioms response_limit
#print axioms wind_threshold
#print axioms rounded_parameters
#print axioms explicit_pair
#print axioms inadmissible_pair

end OceanBalance
