import PhyslibExt.EarthScience.Theis.Series
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ratio of two values of the Theis well function

At a fixed separation factor k > 1 the ratio W(ku)/W(u) decreases from one
to zero. Elementary differential comparisons give a strict inversion bracket.
All variables in the ratio problem are dimensionless.
-/

namespace TheisRatio

open PhyslibExt.EarthScience.Theis Real Filter Set Topology

noncomputable section

variable {k u q : ℝ}

/-- The reading at the larger similarity argument divided by the other reading. -/
def ratio (k u : ℝ) : ℝ := wellFunction (k * u) / wellFunction u

/-! ### Pointwise bounds from the derivative and the limit at infinity -/

private theorem rising {f : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 < x → ∃ d, HasDerivAt f d x ∧ 0 < d) :
    StrictMonoOn f (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    obtain ⟨_, hd, _⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_, hd, hp⟩ := h x (interior_subset hx)
    rwa [hd.deriv]

private theorem negative {f : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 < x → ∃ d, HasDerivAt f d x ∧ 0 < d)
    (hz : Tendsto f atTop (𝓝 0)) (hu : 0 < u) : f u < 0 := by
  have hm := rising h
  have hv : u < u + 1 := by linarith
  have hw : 0 < u + 1 := hu.trans hv
  apply (hm hu hw hv).trans_le
  apply ge_of_tendsto hz
  filter_upwards [eventually_ge_atTop (u + 1)] with v hx
  exact hm.monotoneOn hw (hw.trans_le hx) hx

private theorem decay :
    Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

private theorem exp_deriv (x : ℝ) : HasDerivAt (fun y => exp (-y)) (-exp (-x)) x := by
  apply (hasDerivAt_id' x).neg.exp.congr_deriv
  simp

theorem well_upper (hu : 0 < u) : wellFunction u < exp (-u) / u := by
  let f (x : ℝ) := wellFunction x - exp (-x) / x
  apply sub_neg.mp
  apply negative (f := f) _ _ hu
  · intro x hx
    refine ⟨exp (-x) / x ^ 2, ?_, by positivity⟩
    apply ((hasDerivAt_wellFunction hx).sub
      ((exp_deriv x).fun_div (hasDerivAt_id' x) hx.ne')).congr_deriv
    field_simp
    ring
  · simpa only [f, id_eq, sub_zero] using tendsto_wellFunction_atTop.sub (decay.div_atTop tendsto_id)

theorem well_lower (hu : 0 < u) : exp (-u) / (u + 1) < wellFunction u := by
  let f (x : ℝ) := exp (-x) / (x + 1) - wellFunction x
  apply sub_neg.mp
  apply negative (f := f) _ _ hu
  · intro x hx
    refine ⟨exp (-x) / (x * (x + 1) ^ 2), ?_, by positivity⟩
    have hp : 0 < x + 1 := by positivity
    apply (((exp_deriv x).fun_div ((hasDerivAt_id' x).add_const 1) hp.ne').sub
      (hasDerivAt_wellFunction hx)).congr_deriv
    field_simp
    ring
  · have hi : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_id
    simpa only [f, id_eq, sub_zero] using (decay.div_atTop hi).sub tendsto_wellFunction_atTop

theorem well_pos (hu : 0 < u) : 0 < wellFunction u :=
  lt_trans (by positivity) (well_lower hu)

/-! ### Two strict exponential bounds -/

private def scaled (x : ℝ) : ℝ := exp x * wellFunction x

private theorem scaled_rate (hu : 0 < u) :
    HasDerivAt scaled (exp u * (wellFunction u - exp (-u) / u)) u := by
  apply ((hasDerivAt_exp u).mul (hasDerivAt_wellFunction hu)).congr_deriv
  ring

private theorem scaled_decreasing : StrictAntiOn scaled (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro x hx
    exact (scaled_rate hx).continuousAt.continuousWithinAt
  · intro x hx
    have hp : 0 < x := interior_subset hx
    rw [(scaled_rate hp).deriv]
    exact mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr (well_upper hp))

private theorem scaled_rising : StrictMonoOn (fun x => x * scaled x) (Ioi 0) := by
  apply rising
  intro x hx
  refine ⟨exp x * (wellFunction x * (x + 1) - exp (-x)), ?_, ?_⟩
  · apply ((hasDerivAt_id' x).mul (scaled_rate hx)).congr_deriv
    unfold scaled
    field_simp
    ring
  · exact mul_pos (exp_pos x) (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mp (well_lower hx)))

private theorem shift (k u : ℝ) :
    exp (k * u) * exp (-((k - 1) * u)) = exp u := by
  rw [← exp_add, show k * u + -((k - 1) * u) = u by ring]

/-- A strict bracket valid for the entire positive domain. -/
theorem exp_bounds (hk : 1 < k) (hu : 0 < u) :
    exp (-((k - 1) * u)) / k < ratio k u ∧ ratio k u < exp (-((k - 1) * u)) := by
  have hp := zero_lt_one.trans hk
  have h := mul_pos hp hu
  have ht : u < k * u := lt_mul_of_one_lt_left hu hk
  unfold ratio
  constructor
  · rw [div_lt_div_iff₀ hp (well_pos hu)]
    apply (mul_lt_mul_iff_right₀ (exp_pos (k * u))).mp
    rw [← mul_assoc, shift]
    have he := scaled_rising hu h ht
    change u * scaled u < k * u * scaled (k * u) at he
    unfold scaled at he
    apply (mul_lt_mul_iff_right₀ hu).mp
    convert he using 1
    ring
  · rw [div_lt_iff₀ (well_pos hu)]
    apply (mul_lt_mul_iff_right₀ (exp_pos (k * u))).mp
    rw [← mul_assoc (exp (k * u)) (exp (-((k - 1) * u))), shift]
    exact scaled_decreasing hu h ht

theorem ratio_mem (hk : 1 < k) (hu : 0 < u) : ratio k u ∈ Ioo (0 : ℝ) 1 := by
  have hp := zero_lt_one.trans hk
  obtain ⟨hl, hr⟩ := exp_bounds hk hu
  exact ⟨lt_trans (by positivity) hl,
    hr.trans (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (sub_pos.mpr hk) hu)))⟩

/-! ### Strict monotonicity and the two limits -/

theorem ratio_deriv (hk : 1 < k) (hu : 0 < u) :
    HasDerivAt (ratio k)
      ((wellFunction (k * u) * exp (-u) - exp (-(k * u)) * wellFunction u) /
       (u * wellFunction u ^ 2)) u := by
  have hp := zero_lt_one.trans hk
  have hw := well_pos hu
  have h : HasDerivAt (fun x => wellFunction (k * x)) (-(exp (-(k * u)) / u)) u := by
    have hc := (hasDerivAt_wellFunction (mul_pos hp hu)).comp u
      (hasDerivAt_const_mul (x := u) k)
    apply hc.congr_deriv
    field_simp
  apply (h.fun_div (hasDerivAt_wellFunction hu) hw.ne').congr_deriv
  field_simp
  ring

theorem continuous_ratio (hk : 1 < k) : ContinuousOn (ratio k) (Ioi 0) :=
  fun _ hu => (ratio_deriv hk hu).continuousAt.continuousWithinAt

theorem derivative_neg (hk : 1 < k) (hu : 0 < u) : deriv (ratio k) u < 0 := by
  have hw := well_pos hu
  have he := (div_lt_iff₀ hw).mp (exp_bounds hk hu).2
  have h := mul_lt_mul_of_pos_right he (exp_pos (-u))
  rw [mul_right_comm, ← exp_add, show -((k - 1) * u) + -u = -(k * u) by ring] at h
  rw [(ratio_deriv hk hu).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr h) (by positivity)

theorem strict_ratio (hk : 1 < k) : StrictAntiOn (ratio k) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (continuous_ratio hk)
  exact fun _ hu => derivative_neg hk (interior_subset hu)

/-- The exact logarithmic correction increases strictly with the argument. -/
private theorem log_correction : StrictMonoOn (fun x => wellFunction x + log x) (Ioi 0) := by
  apply rising
  intro x hx
  refine ⟨(1 - exp (-x)) / x, ?_, ?_⟩
  · apply ((hasDerivAt_wellFunction hx).add (hasDerivAt_log hx.ne')).congr_deriv
    field_simp
    ring
  · exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))) hx

theorem gap_lt_log (hk : 1 < k) (hu : 0 < u) :
    wellFunction u - wellFunction (k * u) < log k := by
  have hp := zero_lt_one.trans hk
  have he := log_correction hu (mul_pos hp hu) (lt_mul_of_one_lt_left hu hk)
  change wellFunction u + log u < wellFunction (k * u) + log (k * u) at he
  rw [log_mul hp.ne' hu.ne'] at he
  linarith only [he]

theorem well_at_zero : Tendsto wellFunction (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [self_mem_nhdsWithin,
    tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-eulerMascheroniConstant - a))]
    with u hu hlog
  change 0 < u at hu
  linarith only [hlog, (wellFunction_log_error hu).1]

theorem ratio_at_zero (hk : 1 < k) : Tendsto (ratio k) (𝓝[>] 0) (𝓝 1) := by
  have hl : Tendsto (fun x => 1 - log k / wellFunction x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (well_at_zero.const_div_atTop (log k))
  apply hl.squeeze' tendsto_const_nhds
  · refine eventually_nhdsWithin_of_forall fun x hx => ?_
    change 0 < x at hx
    have hw := well_pos hx
    unfold ratio
    rw [le_div_iff₀ hw, sub_mul, one_mul, div_mul_cancel₀ _ hw.ne']
    linarith only [gap_lt_log hk hx]
  · exact eventually_nhdsWithin_of_forall fun _ hx => (ratio_mem hk hx).2.le

theorem ratio_at_top (hk : 1 < k) : Tendsto (ratio k) atTop (𝓝 0) := by
  have ha : Tendsto (fun x : ℝ => (k - 1) * x) atTop atTop :=
    tendsto_id.const_mul_atTop (sub_pos.mpr hk)
  have he : Tendsto (fun x => exp (-((k - 1) * x))) atTop (𝓝 0) := decay.comp ha
  apply tendsto_const_nhds.squeeze' he
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (ratio_mem hk hx).1.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (exp_bounds hk hx).2.le

theorem bijective_ratio (hk : 1 < k) : Set.BijOn (ratio k) (Ioi 0) (Ioo 0 1) := by
  refine ⟨fun _ hu => ratio_mem hk hu, (strict_ratio hk).injOn, ?_⟩
  exact isPreconnected_Ioi.intermediate_value_Ioo
    (le_principal_iff.mpr (Ioi_mem_atTop (0 : ℝ))) (le_principal_iff.mpr self_mem_nhdsWithin)
    (continuous_ratio hk) (ratio_at_top hk) (ratio_at_zero hk)

theorem recover (hk : 1 < k) (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃! u : ℝ, 0 < u ∧ ratio k u = q := by
  obtain ⟨u, hu, he⟩ := (bijective_ratio hk).surjOn hq
  exact ⟨u, ⟨hu, he⟩, fun _ hv => (strict_ratio hk).injOn hv.1 hu (hv.2.trans he.symm)⟩

/-! ### An explicit bracket for the unique inverse -/

/-- The logarithmic estimate gives a positive lower endpoint even when kq ≥ 1. -/
theorem bracket (hk : 1 < k) (hu : 0 < u) (he : ratio k u = q) :
    max (exp (-eulerMascheroniConstant - log k / (1 - q))) (-log (k * q) / (k - 1)) < u ∧
    u < -log q / (k - 1) := by
  have hp := zero_lt_one.trans hk
  have hk' := sub_pos.mpr hk
  obtain ⟨hq, hq'⟩ := ratio_mem hk hu
  rw [he] at hq hq'
  obtain ⟨hl, hr⟩ := exp_bounds hk hu
  rw [he] at hl hr
  have h₁ : exp (-((k - 1) * u)) < k * q := by
    rwa [div_lt_iff₀ hp, mul_comm q] at hl
  have h₂ := log_lt_log (exp_pos _) h₁
  have h₃ := log_lt_log hq hr
  rw [log_exp] at h₂ h₃
  refine ⟨max_lt ?_ ?_, ?_⟩
  · rw [← lt_log_iff_exp_lt hu]
    have hw := well_pos hu
    have he' := (div_eq_iff hw.ne').mp he
    have hb : wellFunction u < log k / (1 - q) := by
      rw [lt_div_iff₀ (sub_pos.mpr hq')]
      linarith only [gap_lt_log hk hu, he']
    linarith only [hb, (wellFunction_log_error hu).1]
  · rw [div_lt_iff₀ hk']
    linarith only [h₂]
  · rw [lt_div_iff₀ hk']
    linarith only [h₃]

#print axioms well_upper
#print axioms well_lower
#print axioms well_pos
#print axioms exp_bounds
#print axioms ratio_mem
#print axioms ratio_deriv
#print axioms continuous_ratio
#print axioms derivative_neg
#print axioms strict_ratio
#print axioms gap_lt_log
#print axioms well_at_zero
#print axioms ratio_at_zero
#print axioms ratio_at_top
#print axioms bijective_ratio
#print axioms recover
#print axioms bracket

end

end TheisRatio
