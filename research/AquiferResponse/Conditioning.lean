import Ratio
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sharp conditioning in the logarithm of the two-reading ratio

The inverse on logarithmic data has a global sharp Lipschitz constant.
The main estimate follows from a quadratic upper envelope for the well function.
-/

namespace TheisRatio

open PhyslibExt.EarthScience.Theis Real Filter Set Topology

noncomputable section

variable {k u v : ℝ}

/-- Positive root of the equation b(b+1) = 1/u. -/
def envelope (u : ℝ) : ℝ := (√(1 + 4 / u) - 1) / 2

private theorem envelope_pos (hu : 0 < u) : 0 < envelope u := by
  have h : 1 < √(1 + 4 / u) := by
    simpa only [sqrt_one] using sqrt_lt_sqrt zero_le_one
      (lt_add_of_pos_right (1 : ℝ) (by positivity : 0 < 4 / u))
  exact div_pos (sub_pos.mpr h) (by norm_num)

theorem envelope_equation (hu : 0 < u) : envelope u * (envelope u + 1) = 1 / u := by
  have h := sq_sqrt (show 0 ≤ 1 + 4 / u by positivity)
  unfold envelope
  calc
    _ = ((√(1 + 4 / u)) ^ 2 - 1) / 4 := by ring
    _ = _ := by rw [h]; ring

private theorem envelope_deriv (hu : 0 < u) :
    HasDerivAt envelope (-(1 / u) ^ 2 / (2 * envelope u + 1)) u := by
  have h : 0 < 1 + 4 / u := by positivity
  have hd := ((hasDerivAt_const u (4 : ℝ)).fun_div (hasDerivAt_id' u) hu.ne').const_add 1
  apply (((hd.sqrt h.ne').sub_const 1).div_const 2).congr_deriv
  rw [show 2 * envelope u + 1 = √(1 + 4 / u) by unfold envelope; ring]
  field_simp
  ring

private def gap (u : ℝ) : ℝ := wellFunction u - exp (-u) * envelope u

private theorem gap_rate (hu : 0 < u) :
    HasDerivAt gap (exp (-u) * envelope u ^ 4 / (2 * envelope u + 1)) u := by
  have he : HasDerivAt (fun x => exp (-x)) (-exp (-u)) u := by
    apply (hasDerivAt_id' u).neg.exp.congr_deriv
    simp
  have hp := envelope_pos hu
  apply ((hasDerivAt_wellFunction hu).sub (he.mul (envelope_deriv hu))).congr_deriv
  rw [show exp (-u) / u = exp (-u) * (1 / u) by ring, ← envelope_equation hu]
  field_simp
  ring

private theorem gap_tends : Tendsto gap atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hi : Tendsto (fun x : ℝ => 4 / x) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop (4 : ℝ)
  have hb : Tendsto envelope atTop (𝓝 0) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).add hi).sqrt).sub
      (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
    unfold envelope
    simpa only [add_zero, sqrt_one, sub_self, zero_div] using h
  unfold gap
  simpa only [mul_zero, sub_zero] using tendsto_wellFunction_atTop.sub (he.mul hb)

theorem well_envelope (hu : 0 < u) : wellFunction u < exp (-u) * envelope u := by
  have hm : StrictMonoOn gap (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · intro x hx
      exact (gap_rate hx).continuousAt.continuousWithinAt
    · intro x hx
      have h : 0 < x := interior_subset hx
      have he := envelope_pos h
      rw [(gap_rate h).deriv]
      positivity
  have hv : u < u + 1 := by linarith
  have hw := hu.trans hv
  apply sub_neg.mp
  apply (hm hu hw hv).trans_le
  apply ge_of_tendsto gap_tends
  filter_upwards [eventually_ge_atTop (u + 1)] with x hx
  exact hm.monotoneOn hw (hw.trans_le hx) hx

/-- This strict quadratic estimate is the sign needed for the logarithmic comparison. -/
theorem well_quadratic (hu : 0 < u) :
    u * wellFunction u * (exp (-u) + wellFunction u) < exp (-u) ^ 2 := by
  have hw := well_pos hu
  have hb := well_envelope hu
  have hp := envelope_pos hu
  calc
    _ < u * (exp (-u) * envelope u) * (exp (-u) + exp (-u) * envelope u) := by
      exact mul_lt_mul (mul_lt_mul_of_pos_left hb hu) (add_le_add le_rfl hb.le)
        (by positivity) (by positivity)
    _ = exp (-u) ^ 2 * (u * (envelope u * (envelope u + 1))) := by ring
    _ = _ := by rw [envelope_equation hu, mul_one_div_cancel hu.ne', mul_one]

/-! ### Strict logarithmic comparison -/

private def excess (u : ℝ) : ℝ := exp (-u) / wellFunction u - u

private theorem excess_rate (hu : 0 < u) :
    HasDerivAt excess
      ((exp (-u) ^ 2 - u * wellFunction u * (exp (-u) + wellFunction u)) /
      (u * wellFunction u ^ 2)) u := by
  have he : HasDerivAt (fun x => exp (-x)) (-exp (-u)) u := by
    apply (hasDerivAt_id' u).neg.exp.congr_deriv
    simp
  have hw := well_pos hu
  apply ((he.fun_div (hasDerivAt_wellFunction hu) hw.ne').sub (hasDerivAt_id' u)).congr_deriv
  field_simp
  ring

private theorem excess_increasing : StrictMonoOn excess (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    exact (excess_rate hx).continuousAt.continuousWithinAt
  · intro x hx
    have h : 0 < x := interior_subset hx
    have hw := well_pos h
    rw [(excess_rate h).deriv]
    exact div_pos (sub_pos.mpr (well_quadratic h)) (by positivity)

private theorem shifted_rate (hk : 1 < k) (hu : 0 < u) :
    HasDerivAt (fun x => log (ratio k x) + (k - 1) * x)
      ((excess u - excess (k * u)) / u) u := by
  have hp := zero_lt_one.trans hk
  have hw := well_pos hu
  have hv := well_pos (mul_pos hp hu)
  apply (((ratio_deriv hk hu).log (ratio_mem hk hu).1.ne').add
    (hasDerivAt_const_mul (x := u) (k - 1))).congr_deriv
  unfold ratio excess
  field_simp
  ring

/-- The logarithm loses more than k−1 per unit increase of the argument. -/
theorem shifted_decreasing (hk : 1 < k) :
    StrictAntiOn (fun x => log (ratio k x) + (k - 1) * x) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro x hx
    exact (shifted_rate hk hx).continuousAt.continuousWithinAt
  · intro x hx
    have h : 0 < x := interior_subset hx
    have h' := lt_mul_of_one_lt_left h hk
    rw [(shifted_rate hk h).deriv]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (excess_increasing h (h.trans h') h')) h

theorem ordered_condition (hk : 1 < k) (hu : 0 < u) (huv : u < v) :
    (k - 1) * (v - u) < log (ratio k u) - log (ratio k v) := by
  have h := shifted_decreasing hk hu (hu.trans huv) huv
  change log (ratio k v) + (k - 1) * v < log (ratio k u) + (k - 1) * u at h
  linarith only [h]

/-- A uniform inverse bound for logarithmic ratios with strict inequality at distinct inputs. -/
theorem log_condition (hk : 1 < k) (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    (k - 1) * |u - v| < |log (ratio k u) - log (ratio k v)| := by
  rcases hne.lt_or_gt with h | h
  · rw [abs_sub_comm u v, abs_of_pos (sub_pos.mpr h)]
    exact (ordered_condition hk hu h).trans_le (le_abs_self _)
  · rw [abs_of_pos (sub_pos.mpr h), abs_sub_comm (log (ratio k u))]
    exact (ordered_condition hk hv h).trans_le (le_abs_self _)

/-- The difference between the logarithmic data and the linear comparison
is uniformly bounded, independent of both positive arguments. -/
theorem secant_bounds (hk : 1 < k) (hu : 0 < u) (huv : u < v) :
    (k - 1) * (v - u) < log (ratio k u) - log (ratio k v) ∧
    log (ratio k u) - log (ratio k v) < (k - 1) * (v - u) + log k := by
  have hp := zero_lt_one.trans hk
  have ha := log_lt_log (ratio_mem hk hu).1 (exp_bounds hk hu).2
  have hb := log_lt_log (div_pos (exp_pos _) hp) (exp_bounds hk (hu.trans huv)).1
  rw [log_exp] at ha
  rw [log_div (exp_pos _).ne' hp.ne', log_exp] at hb
  exact ⟨ordered_condition hk hu huv, by linarith only [ha, hb]⟩

/-- For every positive anchor u, no larger lower slope works for every v > u. -/
theorem sharp_slope (hk : 1 < k) (hu : 0 < u) {c : ℝ} (hc : k - 1 < c) :
    ∃ v : ℝ, u < v ∧ log (ratio k u) - log (ratio k v) < c * (v - u) := by
  have hd := sub_pos.mpr hc
  let v := u + log k / (c - (k - 1))
  have hv : u < v := lt_add_of_pos_right _ (div_pos (log_pos hk) hd)
  have he : (v - u) * (c - (k - 1)) = log k := by
    unfold v
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hd.ne']
  refine ⟨v, hv, ?_⟩
  linarith only [(secant_bounds hk hu hv).2, he]

/-- The comparison includes identical readings as the equality case. -/
theorem inverse_bound (hk : 1 < k) (hu : 0 < u) (hv : 0 < v) :
    |u - v| ≤ 1 / (k - 1) * |log (ratio k u) - log (ratio k v)| := by
  rcases eq_or_ne u v with he | he
  · simp [he]
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (sub_pos.mpr hk), mul_comm]
    exact (log_condition hk hu hv he).le

/-- Every smaller nonnegative Lipschitz constant fails, even with the first argument fixed. -/
theorem sharp_inverse (hk : 1 < k) (hu : 0 < u) {c : ℝ}
    (hc : 0 ≤ c) (hc' : c < 1 / (k - 1)) :
    ∃ v : ℝ, u < v ∧ c * |log (ratio k u) - log (ratio k v)| < |u - v| := by
  rcases hc.eq_or_lt with he | hp
  · subst c
    have hv : u < u + 1 := by linarith
    exact ⟨u + 1, hv, by rw [zero_mul]; exact abs_pos.mpr (sub_ne_zero.mpr hv.ne)⟩
  · have hs : k - 1 < 1 / c := by
      rw [lt_div_iff₀ hp, mul_comm]
      exact (lt_div_iff₀ (sub_pos.mpr hk)).mp hc'
    obtain ⟨v, hv, hv'⟩ := sharp_slope hk hu hs
    have hd := lt_trans (mul_pos (sub_pos.mpr hk) (sub_pos.mpr hv))
      (ordered_condition hk hu hv)
    refine ⟨v, hv, ?_⟩
    rw [abs_of_pos hd, abs_sub_comm u, abs_of_pos (sub_pos.mpr hv), mul_comm]
    rw [div_mul_eq_mul_div, one_mul] at hv'
    exact (lt_div_iff₀ hp).mp hv'

#print axioms envelope_equation
#print axioms well_envelope
#print axioms well_quadratic
#print axioms shifted_decreasing
#print axioms ordered_condition
#print axioms log_condition
#print axioms secant_bounds
#print axioms sharp_slope
#print axioms inverse_bound
#print axioms sharp_inverse

end

end TheisRatio
