import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp slope of the amplitude correction

Write `x` for the half phase. The new coordinate `h = 4 sin² x` equals
`3 - z`. Differentiating the weight with respect to `h` gives three
nonnegative increasing factors. We compare rates in `x` on the interior
and use continuity at the zero-frequency endpoint.
-/

namespace ThermalAmplitude

open Real Set Filter Topology

noncomputable section

/-- Half the phase swept between successive radius samples. -/
def phase (z : ℝ) : ℝ := arccos ((z - 1) / 2) / 2

/-- Correction converting a first fourth-power increment to a time-scaled amplitude. -/
def weight (z : ℝ) : ℝ := 1 / sinc (phase z) ^ 2

/-- Magnitude of the derivative of the weight at the largest half phase. -/
def slope : ℝ := 2 * π / (3 * √3) - π ^ 2 / 9

variable {z w x : ℝ}

private lemma phase_two : phase 2 = π / 6 := by
  have he := arccos_cos (show 0 ≤ π / 3 by positivity)
    (show π / 3 ≤ π by linarith only [pi_pos])
  rw [cos_pi_div_three] at he
  unfold phase
  rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, he]
  ring

private lemma phase_anti : Antitone phase := by
  intro a b hab
  exact div_le_div_of_nonneg_right (antitone_arccos
    (show (a - 1) / 2 ≤ (b - 1) / 2 by linarith only [hab])) zero_le_two

private lemma phase_mem (hz : 2 ≤ z) : phase z ∈ Icc (0 : ℝ) (π / 6) :=
  ⟨div_nonneg (arccos_nonneg _) zero_le_two, (phase_anti hz).trans_eq phase_two⟩

private lemma sinc_positive (hx : x ∈ Icc (0 : ℝ) (π / 6)) : 0 < sinc x := by
  apply sinc_pos
  rw [abs_of_nonneg hx.1]
  linarith only [hx.2, pi_pos]

private lemma sine_positive (hx : x ∈ Ioc (0 : ℝ) (π / 6)) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (by linarith only [hx.2, pi_pos])

private lemma cosine_positive (hx : x ∈ Ioc (0 : ℝ) (π / 6)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith only [hx.1, pi_pos], by linarith only [hx.2, pi_pos]⟩

/-- The largest sampled half phase gives the correction at the first turn. -/
theorem weight_two : weight 2 = π ^ 2 / 9 := by
  rw [weight, phase_two, sinc_of_ne_zero (by positivity), sin_pi_div_six]
  field_simp
  ring

/-- The uniform fluid requires no correction. -/
theorem weight_three : weight 3 = 1 := by
  rw [weight, phase, show ((3 : ℝ) - 1) / 2 = 1 by norm_num, arccos_one]
  norm_num

/-- The correction is strictly positive throughout the admissible interval. -/
theorem weight_pos (hz : 2 ≤ z) (hz' : z ≤ 3) : 0 < weight z := by
  have hx : z ∈ Icc (2 : ℝ) 3 := ⟨hz, hz'⟩
  exact one_div_pos.mpr (pow_pos (sinc_positive (phase_mem hx.1)) _)

-- The following two numerators control the derivatives of x/sin x
-- and (sin x - x cos x)/sin³ x respectively.
private def gap (x : ℝ) : ℝ := sin x - x * cos x

private def bracket (x : ℝ) : ℝ :=
  x * (sin x ^ 2 + 3 * cos x ^ 2) - 3 * sin x * cos x

private lemma gap_nonneg (hx : x ∈ Ioc (0 : ℝ) (π / 6)) : 0 ≤ gap x := by
  have h := cos_le_sinc (x := x) (by rw [abs_of_pos hx.1]; linarith only [hx.2, pi_pos])
  rw [sinc_of_ne_zero hx.1.ne', le_div_iff₀ hx.1, mul_comm] at h
  exact sub_nonneg.mpr h

private lemma gap_rate (x : ℝ) : HasDerivAt gap (x * sin x) x := by
  refine ((hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))).congr_deriv ?_
  ring

private lemma bracket_rate (x : ℝ) :
    HasDerivAt bracket (4 * sin x * gap x) x := by
  have hs := hasDerivAt_sin x
  have hc := hasDerivAt_cos x
  refine (((hasDerivAt_id' x).mul ((hs.fun_pow 2).add
    ((hc.fun_pow 2).const_mul 3))).sub ((hs.const_mul 3).mul hc)).congr_deriv ?_
  norm_num [gap]
  ring

private lemma bracket_nonneg (hx : x ∈ Ioc (0 : ℝ) (π / 6)) : 0 ≤ bracket x := by
  have hm : MonotoneOn bracket (Icc (0 : ℝ) (π / 6)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 4 * sin t * gap t)
      (convex_Icc _ _) (fun t _ => (bracket_rate t).continuousAt.continuousWithinAt)
      (fun t _ => (bracket_rate t).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    have hu := Ioo_subset_Ioc_self ht
    exact mul_nonneg (mul_nonneg (by norm_num) (sine_positive hu).le) (gap_nonneg hu)
  have hh := hm (left_mem_Icc.mpr (by positivity)) (Ioc_subset_Icc_self hx) hx.1.le
  rwa [show bracket 0 = 0 by simp [bracket]] at hh

private lemma ratio_rate (hx : x ∈ Ioc (0 : ℝ) (π / 6)) :
    HasDerivAt (fun u => u / sin u) (gap x / sin x ^ 2) x := by
  refine ((hasDerivAt_id' x).fun_div (hasDerivAt_sin x) (sine_positive hx).ne').congr_deriv ?_
  rw [one_mul, gap]

private lemma remainder_rate (hx : x ∈ Ioc (0 : ℝ) (π / 6)) :
    HasDerivAt (fun u => gap u / sin u ^ 3) (bracket x / sin x ^ 4) x := by
  have hs := sine_positive hx
  refine ((gap_rate x).fun_div ((hasDerivAt_sin x).fun_pow 3) (by positivity)).congr_deriv ?_
  norm_num [gap, bracket]
  field_simp
  ring

private lemma rising {f d : ℝ → ℝ}
    (hd : ∀ u ∈ Ioc (0 : ℝ) (π / 6), HasDerivAt f (d u) u)
    (hn : ∀ u ∈ Ioc (0 : ℝ) (π / 6), 0 ≤ d u) :
    MonotoneOn f (Ioc (0 : ℝ) (π / 6)) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Ioc _ _)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt)
    (fun u hu => hn u (interior_subset hu))

private def gain (x : ℝ) : ℝ :=
  (x / sin x * (gap x / sin x ^ 3)) / (4 * cos x)

private lemma gain_nonneg (hx : x ∈ Ioc (0 : ℝ) (π / 6)) : 0 ≤ gain x :=
  div_nonneg (mul_nonneg (div_nonneg hx.1.le (sine_positive hx).le)
    (div_nonneg (gap_nonneg hx) (pow_nonneg (sine_positive hx).le _)))
    (mul_nonneg (by norm_num) (cosine_positive hx).le)

private lemma gain_end : gain (π / 6) = slope := by
  rw [gain, gap, slope, sin_pi_div_six, cos_pi_div_six]
  field_simp
  ring

private lemma gain_le (hx : x ∈ Ioc (0 : ℝ) (π / 6)) : gain x ≤ slope := by
  have ht : π / 6 ∈ Ioc (0 : ℝ) (π / 6) := ⟨by positivity, le_rfl⟩
  have hm := rising (d := fun u => gap u / sin u ^ 2) (fun _ => ratio_rate)
    (fun _ hu => div_nonneg (gap_nonneg hu) (sq_nonneg _))
  have hn := rising (d := fun u => bracket u / sin u ^ 4) (fun _ => remainder_rate)
    (fun _ hu => div_nonneg (bracket_nonneg hu) (pow_nonneg (sine_positive hu).le _))
  have hs := sine_positive ht
  have hq := gap_nonneg ht
  have hc := cos_le_cos_of_nonneg_of_le_pi hx.1.le (by linarith only [pi_pos]) hx.2
  rw [← gain_end]
  unfold gain
  exact div_le_div₀ (by positivity)
    (mul_le_mul (hm hx ht hx.2) (hn hx ht hx.2)
      (div_nonneg (gap_nonneg hx) (pow_nonneg (sine_positive hx).le _)) (by positivity))
    (mul_pos (by norm_num) (cosine_positive ht))
    (mul_le_mul_of_nonneg_left hc (by norm_num))

/-- Nonnegativity follows from the half-phase expression for the slope. -/
theorem slope_nonneg : 0 ≤ slope := by
  rw [← gain_end]
  exact gain_nonneg ⟨by positivity, le_rfl⟩

/-- A coarse bound sufficient for comparing amplitude coefficients. -/
theorem slope_le : slope ≤ (3 / 4 : ℝ) * (π ^ 2 / 9) := by
  have hπ : 2 ≤ π := by
    have h := sin_le (show 0 ≤ π / 2 by positivity)
    rw [sin_pi_div_two] at h
    linarith only [h]
  have hs : (12 : ℝ) / 7 ≤ √3 := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h := mul_le_mul hπ hs (by norm_num) pi_pos.le
  unfold slope
  field_simp
  nlinarith only [h, pi_pos]

private def corrected (x : ℝ) : ℝ := 1 / sinc x ^ 2

private def offset (x : ℝ) : ℝ := 4 * sin x ^ 2

private def rate (x : ℝ) : ℝ := 8 * sin x * cos x

private lemma rate_pos (hx : x ∈ Ioc (0 : ℝ) (π / 6)) : 0 < rate x :=
  mul_pos (mul_pos (by norm_num) (sine_positive hx)) (cosine_positive hx)

private lemma offset_phase (hl : 1 ≤ z) (hu : z ≤ 3) : offset (phase z) = 3 - z := by
  rw [offset, phase, sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero,
    cos_arccos (by linarith only [hl]) (by linarith only [hu])]
  ring

private lemma offset_rate (x : ℝ) : HasDerivAt offset (rate x) x := by
  refine (((hasDerivAt_sin x).fun_pow 2).const_mul 4).congr_deriv ?_
  norm_num [rate]
  ring

private lemma corrected_rate (hx : x ∈ Ioc (0 : ℝ) (π / 6)) :
    HasDerivAt corrected (gain x * rate x) x := by
  have he : corrected =ᶠ[𝓝 x] (fun y => (y / sin y) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hx.1] with y hy
    rw [corrected, sinc_of_ne_zero (ne_of_gt hy), one_div, ← inv_pow, inv_div]
  have hs := sine_positive hx
  have hc := cosine_positive hx
  refine (((ratio_rate hx).fun_pow 2).congr_deriv ?_).congr_of_eventuallyEq he
  norm_num [rate, gain]
  field_simp
  ring

private lemma corrected_continuous : ContinuousOn corrected (Icc (0 : ℝ) (π / 6)) :=
  continuousOn_const.div (continuous_sinc.continuousOn.pow 2)
    (fun _ hx => pow_ne_zero 2 (sinc_positive hx).ne')

private lemma corrected_mono : MonotoneOn corrected (Icc (0 : ℝ) (π / 6)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => gain x * rate x)
    (convex_Icc _ _) corrected_continuous ?_ ?_
  · rw [interior_Icc]
    exact fun _ hx => (corrected_rate (Ioo_subset_Ioc_self hx)).hasDerivWithinAt
  · rw [interior_Icc]
    intro u hu
    have hx := Ioo_subset_Ioc_self hu
    exact mul_nonneg (gain_nonneg hx) (rate_pos hx).le

-- A comparison of derivatives in the half phase avoids dividing by the
-- rate at the uniform endpoint, where the offset has a stationary point.
private lemma compensated_mono :
    MonotoneOn (fun x => slope * offset x - corrected x) (Icc (0 : ℝ) (π / 6)) := by
  have hc : Continuous offset := (Real.continuous_sin.pow 2).const_mul _
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x => (slope - gain x) * rate x) (convex_Icc _ _)
    ((hc.continuousOn.const_mul slope).sub corrected_continuous) ?_ ?_
  · rw [interior_Icc]
    intro u hu
    rw [sub_mul]
    exact (((offset_rate u).const_mul slope).sub
      (corrected_rate (Ioo_subset_Ioc_self hu))).hasDerivWithinAt
  · rw [interior_Icc]
    intro u hu
    have hx := Ioo_subset_Ioc_self hu
    exact mul_nonneg (sub_nonneg.mpr (gain_le hx)) (rate_pos hx).le

/-- A larger transformed frequency corresponds to a smaller correction. -/
theorem weight_antitone (hz : 2 ≤ z) (hzw : z ≤ w) (hw : w ≤ 3) :
    weight w ≤ weight z := by
  have h : w ∈ Icc (2 : ℝ) 3 := ⟨hz.trans hzw, hw⟩
  exact corrected_mono (phase_mem h.1) (phase_mem hz) (phase_anti hzw)

/-- The largest correction occurs when the third observation is at the turn. -/
theorem weight_le (hz : 2 ≤ z) (hz' : z ≤ 3) : weight z ≤ π ^ 2 / 9 :=
  (weight_antitone le_rfl hz hz').trans_eq weight_two

/-- Sharp one-sided Lipschitz bound on the correction over the entire interval. -/
theorem weight_lipschitz (hz : 2 ≤ z) (hzw : z ≤ w) (hw : w ≤ 3) :
    weight z - weight w ≤ slope * (w - z) := by
  have h := compensated_mono (phase_mem (hz.trans hzw)) (phase_mem hz) (phase_anti hzw)
  change slope * offset (phase w) - weight w ≤ slope * offset (phase z) - weight z at h
  have hz' : 1 ≤ z := by linarith only [hz]
  rw [offset_phase (hz'.trans hzw) hw, offset_phase hz' (hzw.trans hw)] at h
  linarith only [h]

/-- The endpoint derivative attains the negative of the Lipschitz constant. -/
theorem hasDerivAt_weight_two : HasDerivAt weight (-slope) 2 := by
  have hx : phase 2 ∈ Ioc (0 : ℝ) (π / 6) := by
    rw [phase_two]
    exact ⟨by positivity, le_rfl⟩
  have hc : Continuous phase :=
    (((continuous_id.sub continuous_const).div_const _).arccos).div_const _
  have he : offset ∘ phase =ᶠ[𝓝 (2 : ℝ)] (fun u => 3 - u) := by
    filter_upwards [Ioo_mem_nhds (show (1 : ℝ) < 2 by norm_num)
      (show (2 : ℝ) < 3 by norm_num)] with u hu using offset_phase hu.1.le hu.2.le
  have hp := HasDerivAt.of_comp_left (hc.continuousAt (x := 2))
    (offset_rate (phase 2)) ((hasDerivAt_id' (2 : ℝ)).const_sub 3) (rate_pos hx).ne' he
  refine ((corrected_rate hx).comp 2 hp).congr_deriv ?_
  have hg : gain (phase 2) = slope := by rw [phase_two, gain_end]
  have hr := rate_pos hx
  rw [hg]
  field_simp

end

end ThermalAmplitude

#print axioms ThermalAmplitude.weight_two
#print axioms ThermalAmplitude.weight_three
#print axioms ThermalAmplitude.weight_pos
#print axioms ThermalAmplitude.slope_nonneg
#print axioms ThermalAmplitude.slope_le
#print axioms ThermalAmplitude.weight_antitone
#print axioms ThermalAmplitude.weight_le
#print axioms ThermalAmplitude.weight_lipschitz
#print axioms ThermalAmplitude.hasDerivAt_weight_two
