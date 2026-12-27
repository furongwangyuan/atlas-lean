import PhyslibExt.Mechanics.NormalizedTwoImpulse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensitivity and the unique maximum of the optimal normalized endpoint cost

For each fixed ratio R > 1 the imported theorem gives an attained minimum
over the feasible endpoint velocities. Here we vary R in that minimum
value. All results concern the dimensionless endpoint model.
-/

namespace TwoImpulseMaximum

open PhyslibExt.Mechanics.NormalizedTwoImpulse
open Real Set Filter Topology

noncomputable section

variable {R : ℝ}

/-- Derivative of the minimum value with respect to the outer-to-inner ratio. -/
def sensitivity (R : ℝ) : ℝ :=
  ((3*R+1)*hohmannSpeed R - R*(1+R)*√(1/R)) / (2*R^2*(1+R))

/-- Cubic whose sign is opposite to the sign of the derivative for positive ratios. -/
def cubic (R : ℝ) : ℝ := R^3 - 15*R^2 - 9*R - 1

/-- Positive multiplier obtained by using the conjugate of the derivative numerator. -/
def scale (R : ℝ) : ℝ :=
  2*R*(1+R)^2 * ((3*R+1)*hohmannSpeed R + R*(1+R)*√(1/R))

private lemma sqrt_rate {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f (a*f R) R) (hp : 0 < f R) :
    HasDerivAt (fun x => √(f x)) (a*√(f R)/2) R := by
  refine (hd.sqrt hp.ne').congr_deriv ?_
  field_simp
  rw [sq_sqrt hp.le]

private lemma speed_rate (hR : 0 < R) :
    HasDerivAt hohmannSpeed (1/(R*(1+R)) * hohmannSpeed R / 2) R := by
  have hd : HasDerivAt (fun x : ℝ => 2*x/(1+x)) (1/(R*(1+R)) * (2*R/(1+R))) R := by
    refine (((hasDerivAt_id' R).const_mul 2).fun_div
      ((hasDerivAt_id' R).const_add 1) (by positivity)).congr_deriv ?_
    field_simp
    ring
  exact sqrt_rate hd (by positivity)

private lemma inverse_rate (hR : 0 < R) :
    HasDerivAt (fun x : ℝ => √(1/x)) ((-1/R)*√(1/R)/2) R := by
  have hd : HasDerivAt (fun x : ℝ => 1/x) ((-1/R)*(1/R)) R := by
    refine ((hasDerivAt_const R (1 : ℝ)).fun_div (hasDerivAt_id' R) hR.ne').congr_deriv ?_
    field_simp
    ring
  exact sqrt_rate hd (by positivity)

/-- Exact sensitivity of the imported minimum cost. The formula extends to every R > 0. -/
theorem hasDerivAt_minimumCost (hR : 0 < R) :
    HasDerivAt minimumCost (sensitivity R) R := by
  have h := speed_rate hR
  refine (((h.sub_const 1).add (inverse_rate hR)).sub
    (h.fun_div (hasDerivAt_id' R) hR.ne')).congr_deriv ?_
  unfold sensitivity
  field_simp
  ring

/-- The conjugate factor is strictly positive, so rationalization preserves the sign. -/
theorem scale_pos (hR : 0 < R) : 0 < scale R := by
  unfold scale hohmannSpeed
  positivity

/-- Polynomial sign test with no extraneous branch from squaring the radicals. -/
theorem sensitivity_mul_scale (hR : 0 < R) :
    sensitivity R * scale R = -cubic R := by
  have ha : hohmannSpeed R ^ 2 = 2*R/(1+R) := sq_sqrt (by positivity)
  have hb : √(1/R) ^ 2 = 1/R := sq_sqrt (by positivity)
  have hc : (1+R) * (((3*R+1)*hohmannSpeed R)^2 - (R*(1+R)*√(1/R))^2) =
      -(R*cubic R) := by
    rw [mul_pow (3*R+1), mul_pow (R*(1+R)), ha, hb]
    unfold cubic
    field_simp
    ring
  rw [sensitivity, scale, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  linear_combination 2 * R * (1+R) * hc

private def lower : ℝ := 15.581718738763179213
private def upper : ℝ := 15.581718738763179214

private lemma root_in_bracket : ∃ r ∈ Ioo lower upper, cubic r = 0 := by
  have hl : cubic lower < 0 := by norm_num [lower, cubic]
  have hu : 0 < cubic upper := by norm_num [upper, cubic]
  have ho : lower ≤ upper := by norm_num [lower,upper]
  have hc : ContinuousOn cubic (Icc lower upper) := by unfold cubic; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc ho hc (show (0 : ℝ) ∈ Icc _ _ from ⟨hl.le,hu.le⟩)
  have ha : lower ≠ r := fun h => hl.ne ((congrArg cubic h).trans he)
  have hb : r ≠ upper := fun h => hu.ne (he.symm.trans (congrArg cubic h))
  exact ⟨r,⟨lt_of_le_of_ne hr.1 ha, lt_of_le_of_ne hr.2 hb⟩,he⟩

/-- The positive root of the sensitivity cubic. -/
def peak : ℝ := Classical.choose root_in_bracket

/-- Exact decimal rationals enclosing the peak ratio in an interval of width 10⁻¹⁸. -/
theorem peak_bracket : 15.581718738763179213 < peak ∧ peak < 15.581718738763179214 :=
  (Classical.choose_spec root_in_bracket).1

/-- The maximizer is in the domain of the endpoint theorem. -/
theorem peak_gt_one : 1 < peak :=
  (show (1 : ℝ) < 15.581718738763179213 by norm_num).trans peak_bracket.1

/-- The peak ratio solves the sensitivity cubic exactly. -/
theorem peak_root : cubic peak = 0 :=
  (Classical.choose_spec root_in_bracket).2

private lemma peak_pos : 0 < peak := zero_lt_one.trans peak_gt_one

/-- A factorization with a positive second factor for every positive ratio. -/
theorem cubic_factor (R : ℝ) :
    cubic R * peak^2 = (R-peak) * (R^2 * peak^2 + 9*R*peak + R + peak) := by
  have h := peak_root
  unfold cubic at h ⊢
  linear_combination R^2 * h

private lemma signs {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) (he : a*c = b*d) :
    (a < 0 ↔ b < 0) ∧ (a = 0 ↔ b = 0) ∧ (0 < a ↔ 0 < b) := by
  refine ⟨?_,?_,?_⟩
  · calc
      a < 0 ↔ a*c < 0*c := (mul_lt_mul_iff_left₀ hc).symm
      _ ↔ b*d < 0*d := by rw [he, zero_mul, zero_mul]
      _ ↔ b < 0 := mul_lt_mul_iff_left₀ hd
  · have h : a*c = 0 ↔ b*d = 0 := by rw [he]
    simpa only [mul_eq_zero, hc.ne', hd.ne', or_false] using h
  · calc
      0 < a ↔ 0*c < a*c := (mul_lt_mul_iff_left₀ hc).symm
      _ ↔ 0*d < b*d := by rw [he, zero_mul, zero_mul]
      _ ↔ 0 < b := mul_lt_mul_iff_left₀ hd

/-- The cubic has exactly one positive root and changes from negative to positive there. -/
theorem cubic_signs (hR : 0 < R) :
    (cubic R < 0 ↔ R < peak) ∧ (cubic R = 0 ↔ R = peak) ∧ (0 < cubic R ↔ peak < R) := by
  have hp := peak_pos
  simpa only [sub_neg, sub_eq_zero, sub_pos] using
    signs (pow_pos hp 2) (by positivity) (cubic_factor R)

/-- The stationarity polynomial admits no other root in the model domain. -/
theorem cubic_zero_iff (hR : 1 < R) : cubic R = 0 ↔ R = peak :=
  (cubic_signs (zero_lt_one.trans hR)).2.1

/-- The minimum value rises, is stationary at the unique root, then decreases. -/
theorem derivative_signs (hR : 1 < R) :
    (0 < deriv minimumCost R ↔ R < peak) ∧
    (deriv minimumCost R = 0 ↔ R = peak) ∧
    (deriv minimumCost R < 0 ↔ peak < R) := by
  have hp := zero_lt_one.trans hR
  rw [(hasDerivAt_minimumCost hp).deriv]
  obtain ⟨ha,hb,hc⟩ := signs (scale_pos hp) (show (0 : ℝ) < 1 by norm_num)
    (show sensitivity R * scale R = -cubic R * 1 by rw [mul_one, sensitivity_mul_scale hp])
  rw [neg_lt_zero] at ha
  rw [neg_eq_zero] at hb
  rw [neg_pos] at hc
  obtain ⟨hl,hm,hu⟩ := cubic_signs hp
  exact ⟨hc.trans hl, hb.trans hm, ha.trans hu⟩

/-- The formula extends continuously to one, and it is strictly increasing up to the peak. -/
theorem rising : StrictMonoOn minimumCost (Icc 1 peak) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun _ h => (hasDerivAt_minimumCost
      (zero_lt_one.trans_le h.1)).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun _ h => (derivative_signs h.1).1.mpr h.2

/-- Beyond the peak the attained minimum is strictly decreasing. -/
theorem falling : StrictAntiOn minimumCost (Ici peak) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun _ h => (hasDerivAt_minimumCost
      (peak_pos.trans_le h)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun _ h => (derivative_signs (peak_gt_one.trans h)).2.2.mpr h

/-- Unique global maximum of the attained minimum over all outer-to-inner ratios above one. -/
theorem peak_max (hR : 1 < R) :
    minimumCost R ≤ minimumCost peak ∧ (minimumCost R = minimumCost peak ↔ R = peak) := by
  rcases lt_trichotomy R peak with h | h | h
  · have hlt := rising ⟨hR.le,h.le⟩ ⟨peak_gt_one.le,le_rfl⟩ h
    exact ⟨hlt.le, iff_of_false hlt.ne h.ne⟩
  · subst R
    exact ⟨le_rfl, iff_of_true rfl rfl⟩
  · have hlt := falling (mem_Ici.mpr (le_refl peak)) (mem_Ici.mpr h.le) h
    exact ⟨hlt.le, iff_of_false hlt.ne h.ne'⟩

/-- The maximum is the least b for which every ratio has a feasible pair of
endpoint components with cost at most b. The pair may depend on the ratio. -/
theorem common_bound_iff (b : ℝ) :
    (∀ R : ℝ, 1 < R → ∃ x y, 0 ≤ arrivalRadialSq R x y ∧ cost R x y ≤ b) ↔
      minimumCost peak ≤ b := by
  constructor
  · intro h
    obtain ⟨x,y,hf,hc⟩ := h peak peak_gt_one
    exact ((minimum_two_impulse peak_gt_one).2.2 x y hf).1.trans hc
  · intro h R hR
    obtain ⟨ha,hb,_⟩ := minimum_two_impulse hR
    exact ⟨_,_,ha.ge,hb.trans_le ((peak_max hR).1.trans h)⟩

/-- Endpoint of the continuous extension at coinciding radii. -/
theorem limit_one : Tendsto minimumCost (𝓝[>] 1) (𝓝 0) := by
  have he : minimumCost 1 = 0 := by norm_num [minimumCost,hohmannSpeed]
  rw [← he]
  exact (hasDerivAt_minimumCost zero_lt_one).continuousAt.continuousWithinAt

/-- The initial slope of the extension is exactly one half. -/
theorem slope_one : HasDerivAt minimumCost (1/2) 1 := by
  have h := hasDerivAt_minimumCost (R := 1) zero_lt_one
  norm_num [sensitivity, hohmannSpeed] at h
  exact h

private lemma reciprocal_limit : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero

private lemma speed_limit : Tendsto hohmannSpeed atTop (𝓝 (√2)) := by
  have hf : Tendsto (fun R : ℝ => 2 / (1+1/R)) atTop (𝓝 ((2 : ℝ)/(1+0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add reciprocal_limit) (by norm_num)
  simp only [add_zero,div_one] at hf
  apply hf.sqrt.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  apply congrArg Real.sqrt
  field_simp
  ring

/-- Limiting value along the decreasing branch as the dimensionless ratio tends to infinity. -/
theorem limit_infty : Tendsto minimumCost atTop (𝓝 (√2 - 1)) := by
  have hc := (((speed_limit.sub (tendsto_const_nhds (x := (1 : ℝ)))).add
    reciprocal_limit.sqrt).sub (speed_limit.mul reciprocal_limit))
  simp only [sqrt_zero, add_zero, mul_zero, sub_zero, mul_one_div] at hc
  exact hc

private lemma sqrt_cancel (hR : 0 < R) : √R * √(1/R) = 1 := by
  rw [← sqrt_mul hR.le, mul_one_div, div_self hR.ne', sqrt_one]

private lemma scaled_rate_eq (hR : 0 < R) :
    R*√R * deriv minimumCost R =
      ((3+1/R)/(1+1/R)*hohmannSpeed R * √(1/R) - 1)/2 := by
  have hs : √R/R = √(1/R) := by
    rw [sqrt_div zero_le_one, sqrt_one, div_eq_div_iff hR.ne' (sqrt_pos.mpr hR).ne',
      ← sq, sq_sqrt hR.le, one_mul]
  rw [(hasDerivAt_minimumCost hR).deriv, sensitivity]
  calc
    _ = ((3+1/R)/(1+1/R)*hohmannSpeed R * (√R/R) - √R * √(1/R))/2 := by
      field_simp
      ring
    _ = _ := by rw [hs, sqrt_cancel hR]

/-- The sensitivity has leading term minus one half times the inverse three-halves power. -/
theorem limit_scaled_derivative :
    Tendsto (fun R : ℝ => R*√R * deriv minimumCost R) atTop (𝓝 (-1/2)) := by
  have hf : Tendsto (fun R : ℝ => (3+1/R)/(1+1/R)) atTop (𝓝 (((3:ℝ)+0)/(1+0))) :=
    (tendsto_const_nhds.add reciprocal_limit).div
      (tendsto_const_nhds.add reciprocal_limit) (by norm_num)
  have he := ((((hf.mul speed_limit).mul reciprocal_limit.sqrt).sub
    (tendsto_const_nhds (x := (1:ℝ)))).div_const 2)
  simp only [sqrt_zero, mul_zero, zero_sub] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (scaled_rate_eq hR).symm

/-- The derivative tends to zero on the decreasing branch. -/
theorem limit_derivative : Tendsto (deriv minimumCost) atTop (𝓝 0) := by
  have he := (limit_scaled_derivative.mul reciprocal_limit).mul reciprocal_limit.sqrt
  simp only [sqrt_zero, mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  calc
    _ = deriv minimumCost R * (R*(1/R)) * (√R*√(1/R)) := by ring
    _ = _ := by rw [sqrt_cancel hR, mul_one_div, div_self hR.ne', mul_one, mul_one]

/-- Stationarity removes one of the two radicals from the peak value. -/
theorem peak_value :
    minimumCost peak + 1 = peak*(peak+3)*√(1/peak) / (3*peak+1) := by
  have hp := peak_pos
  have hs := (derivative_signs peak_gt_one).2.1.mpr rfl
  rw [(hasDerivAt_minimumCost hp).deriv, sensitivity,
    div_eq_zero_iff] at hs
  have he := hs.resolve_right (by positivity)
  unfold minimumCost
  field_simp
  linear_combination (peak-1) * he

/-- Squaring the positive shifted peak value gives a rational function of the peak ratio. -/
theorem peak_square :
    (minimumCost peak + 1)^2 = peak*(peak+3)^2/(3*peak+1)^2 := by
  have hp := peak_pos
  rw [peak_value, div_pow, mul_pow (peak*(peak+3)), sq_sqrt (by positivity)]
  field_simp

private lemma bound_square {a b c d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hab : a ≤ b) (hdc : d ≤ c) :
    a*(a+3)^2/(3*c+1)^2 ≤ b*(b+3)^2/(3*d+1)^2 := by
  have hb := ha.trans_le hab
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact mul_le_mul hab (pow_le_pow_left₀ (by positivity)
      (by linarith only [hab]) 2) (sq_nonneg _) hb.le
  · exact pow_le_pow_left₀ (by positivity) (by linarith only [hdc]) 2

private lemma compare_shift {a b : ℝ} (hb : 0 < b+1) (hs : (a+1)^2 < (b+1)^2) : a < b := by
  by_contra! h
  exact (not_le.mpr hs) (pow_le_pow_left₀ hb.le (by linarith only [h]) 2)

/-- A certified interval of width 10⁻¹⁷ for the maximum of the minimum cost. -/
theorem cost_bracket :
    0.53625830557040920 < minimumCost peak ∧ minimumCost peak < 0.53625830557040921 := by
  have hp := peak_pos
  have hc : 0 < minimumCost peak + 1 := by rw [peak_value]; positivity
  have hl : 0 < lower := by norm_num [lower]
  have hm : lower ≤ peak := peak_bracket.1.le
  have hn : peak ≤ upper := peak_bracket.2.le
  have ha : (0.53625830557040920 + 1)^2 < lower*(lower+3)^2/(3*upper+1)^2 := by
    norm_num [lower,upper]
  have hb : upper*(upper+3)^2/(3*lower+1)^2 < (0.53625830557040921 + 1)^2 := by
    norm_num [lower,upper]
  constructor
  · apply compare_shift hc
    rw [peak_square]
    exact ha.trans_le (bound_square hl hp hm hn)
  · apply compare_shift (by norm_num)
    rw [peak_square]
    exact (bound_square hp hl hn hm).trans_lt hb

end

end TwoImpulseMaximum

#print axioms TwoImpulseMaximum.hasDerivAt_minimumCost
#print axioms TwoImpulseMaximum.scale_pos
#print axioms TwoImpulseMaximum.sensitivity_mul_scale
#print axioms TwoImpulseMaximum.peak_bracket
#print axioms TwoImpulseMaximum.peak_gt_one
#print axioms TwoImpulseMaximum.peak_root
#print axioms TwoImpulseMaximum.cubic_factor
#print axioms TwoImpulseMaximum.cubic_signs
#print axioms TwoImpulseMaximum.cubic_zero_iff
#print axioms TwoImpulseMaximum.derivative_signs
#print axioms TwoImpulseMaximum.rising
#print axioms TwoImpulseMaximum.falling
#print axioms TwoImpulseMaximum.peak_max
#print axioms TwoImpulseMaximum.common_bound_iff
#print axioms TwoImpulseMaximum.limit_one
#print axioms TwoImpulseMaximum.slope_one
#print axioms TwoImpulseMaximum.limit_infty
#print axioms TwoImpulseMaximum.limit_scaled_derivative
#print axioms TwoImpulseMaximum.limit_derivative
#print axioms TwoImpulseMaximum.peak_value
#print axioms TwoImpulseMaximum.peak_square
#print axioms TwoImpulseMaximum.cost_bracket
