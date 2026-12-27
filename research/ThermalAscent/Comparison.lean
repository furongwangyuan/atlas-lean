import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thermal speeds at equal times

The release parameter is δ = (Rᵢ/r₀)⁴. The inertia ratio κ divides
uniform inertia by stratified inertia. Factoring the fourth power of the
speed ratio separates an oscillation term from the volume correction.
The half-angle identity treats the singular zero-volume limit.
-/

namespace ThermalComparison

open Real Set Topology Filter

variable {δ κ x : ℝ}

private lemma gain {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ t ∈ Ioo (0 : ℝ) π, 0 < deriv f t) (hx : x ∈ Ioo (0 : ℝ) π) :
    f 0 < f x := by
  have hm : StrictMonoOn f (Icc (0 : ℝ) π) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn (by rwa [interior_Icc])
  exact hm ⟨le_rfl, pi_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1

private lemma sin_gap (hx : x ∈ Ioo (0 : ℝ) π) : 0 < sin x - x * cos x := by
  let f (t : ℝ) := sin t - t * cos t
  have hc : Continuous f := continuous_sin.sub (continuous_id.mul continuous_cos)
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) : 0 < deriv f t := by
    have h : HasDerivAt f (t * sin t) t := by
      refine ((hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).congr_deriv ?_
      ring
    rw [h.deriv]
    exact mul_pos ht.1 (sin_pos_of_mem_Ioo ht)
  simpa [f] using gain hc hd hx

private lemma sinc_rate (hx : x ∈ Ioo (0 : ℝ) π) :
    cos x / sin x - 1 / x < -x / 3 := by
  let f (t : ℝ) := sin t - t * cos t - t ^ 2 * sin t / 3
  have hc : Continuous f := (continuous_sin.sub (continuous_id.mul continuous_cos)).sub
    (((continuous_id.pow 2).mul continuous_sin).div_const 3)
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) : 0 < deriv f t := by
    have h : HasDerivAt f (t * (sin t - t * cos t) / 3) t := by
      refine (((hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).sub
        (((hasDerivAt_pow 2 t).mul (hasDerivAt_sin t)).div_const 3)).congr_deriv ?_
      norm_num
      ring
    rw [h.deriv]
    exact div_pos (mul_pos ht.1 (sin_gap ht)) (by norm_num)
  have hg : 0 < sin x - x * cos x - x ^ 2 * sin x / 3 := by
    simpa [f] using gain hc hd hx
  have hp := hx.1
  have hs := sin_pos_of_mem_Ioo hx
  field_simp
  linarith only [hg]

private lemma volume_pos (hd : 0 ≤ δ) (hx : x ∈ Ioc (0 : ℝ) π) :
    0 < δ + (1 - cos x) := by
  refine add_pos_of_nonneg_of_pos hd (sub_pos.mpr ?_)
  simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hx.2 hx.1

private lemma volume_rate (hd : 0 ≤ δ) (hk : 1 ≤ κ) (hx : x ∈ Ioo (0 : ℝ) π) :
    x / (κ * δ + x ^ 2 / 2) - sin x / (δ + (1 - cos x)) < x / 3 := by
  have hq := volume_pos hd ⟨hx.1, hx.2.le⟩
  have hp : δ + (1 - cos x) ≤ κ * δ + x ^ 2 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hk hd, one_sub_sq_div_two_le_cos (x := x)]
  calc
    _ ≤ (x - sin x) / (κ * δ + x ^ 2 / 2) := by
      rw [sub_div]
      exact sub_le_sub_left (div_le_div_of_nonneg_left (sin_pos_of_mem_Ioo hx).le hq hp) _
    _ < x / 3 := by
      rw [div_lt_iff₀ (hq.trans_le hp)]
      linarith only [sin_gt_sub_cube hx.1, mul_nonneg hx.1.le (mul_nonneg (zero_le_one.trans hk) hd)]

/-- Logarithmic derivative of the ratio of the two fourth powers in the interior. -/
noncomputable def rate (δ κ x : ℝ) : ℝ :=
  4 * (cos x / sin x - 1 / x) + 3 * (x / (κ * δ + x ^ 2 / 2) - sin x / (δ + (1 - cos x)))

/-- Growth of the volume correction cannot offset the fall of the oscillation term. -/
theorem rate_bound (hd : 0 ≤ δ) (hk : 1 ≤ κ) (hx : x ∈ Ioo (0 : ℝ) π) :
    rate δ κ x < -x / 3 := by
  unfold rate
  linarith only [sinc_rate hx, volume_rate hd hk hx]

private noncomputable def volumes (δ κ x : ℝ) : ℝ :=
  if δ = 0 then (sinc (x / 2) ^ 2)⁻¹ else (κ * δ + x ^ 2 / 2) / (δ + (1 - cos x))

private lemma volumes_eq (δ κ : ℝ) (hx : 0 < x) :
    volumes δ κ x = (κ * δ + x ^ 2 / 2) / (δ + (1 - cos x)) := by
  by_cases hd : δ = 0
  · subst δ
    have hl : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
      rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
      ring
    simp only [volumes, ite_true, mul_zero, zero_add, hl, sinc_of_ne_zero (half_pos hx).ne',
      div_pow, inv_div, div_mul_eq_div_div]
    ring
  · exact ite_eq_right hd

/-- Fourth power of stratified speed divided by uniform speed at the same phase,
extended by the one-sided ratio at launch even when both speeds are singular. -/
noncomputable def ratio (δ κ x : ℝ) : ℝ :=
  κ * sinc x ^ 4 * volumes δ κ x ^ 3

/-- Direct speed comparison without the continuous extension at zero. -/
theorem ratio_formula (δ κ : ℝ) (hx : 0 < x) :
    ratio δ κ x = (sin x ^ 4 / (δ + (1 - cos x)) ^ 3) /
      (x ^ 4 / (κ * (κ * δ + x ^ 2 / 2) ^ 3)) := by
  rw [ratio, volumes_eq δ κ hx, sinc_of_ne_zero hx.ne', div_pow, div_pow,
    div_div_eq_mul_div, div_mul_eq_mul_div]
  ring

/-- Zero and positive release radii give distinct inertia factors at launch. -/
theorem release (δ κ : ℝ) :
    ratio δ κ 0 = if δ = 0 then κ else κ ^ 4 := by
  by_cases hd : δ = 0
  · simp [ratio, volumes, hd]
  · simp [ratio, volumes, hd, mul_div_cancel_right₀ _ hd]
    ring

/-- The stratified speed vanishes at the end of ascent. -/
theorem stop (δ κ : ℝ) : ratio δ κ π = 0 := by
  simp [ratio, sinc_of_ne_zero pi_pos.ne']

/-- The extension gives a continuous ratio through the entire ascent. -/
theorem continuous_ratio (hd : 0 ≤ δ) (κ : ℝ) : ContinuousOn (ratio δ κ) (Icc 0 π) := by
  have hv : ContinuousOn (volumes δ κ) (Icc 0 π) := by
    unfold volumes
    rcases hd.eq_or_lt with hd | hd
    · subst δ
      simp only [ite_true]
      refine ((continuous_sinc.comp (continuous_id.div_const 2)).pow 2).continuousOn.inv₀ ?_
      intro t ht
      apply pow_ne_zero
      apply (sinc_pos _).ne'
      change |t / 2| < π
      rw [abs_of_nonneg (div_nonneg ht.1 (by norm_num : (0 : ℝ) ≤ 2))]
      exact (div_le_div_of_nonneg_right ht.2 (by norm_num : (0 : ℝ) ≤ 2)).trans_lt
        (half_lt_self pi_pos)
    · simp only [ite_eq_right hd.ne']
      refine (continuous_const.add ((continuous_id.pow 2).div_const 2)).continuousOn.div
        (continuous_const.add (continuous_const.sub continuous_cos)).continuousOn ?_
      exact fun t _ => (add_pos_of_pos_of_nonneg hd (sub_nonneg.mpr (cos_le_one t))).ne'
  exact (continuous_const.mul (continuous_sinc.pow 4)).continuousOn.mul (hv.pow 3)

private lemma deriv_sinc (hx : x ∈ Ioo (0 : ℝ) π) :
    HasDerivAt sinc (sinc x * (cos x / sin x - 1 / x)) x := by
  have hp := hx.1
  have hs := sin_pos_of_mem_Ioo hx
  have h : HasDerivAt (fun t => sin t / t) (sinc x * (cos x / sin x - 1 / x)) x := by
    refine ((hasDerivAt_sin x).fun_div (hasDerivAt_id' x) hp.ne').congr_deriv ?_
    rw [sinc_of_ne_zero hp.ne']
    field_simp
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hp] with t ht using sinc_of_ne_zero (ne_of_gt ht)

private lemma deriv_volumes (hd : 0 ≤ δ) (hk : 0 < κ) (hx : x ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (volumes δ κ)
      (volumes δ κ x * (x / (κ * δ + x ^ 2 / 2) - sin x / (δ + (1 - cos x)))) x := by
  have hp := hx.1
  have hq := volume_pos hd ⟨hp, hx.2.le⟩
  have hy : 0 < κ * δ + x ^ 2 / 2 := by positivity
  have h₁ : HasDerivAt (fun t : ℝ => κ * δ + t ^ 2 / 2) x x := by
    simpa using ((hasDerivAt_pow 2 x).div_const 2).const_add (κ * δ)
  have h₂ : HasDerivAt (fun t : ℝ => δ + (1 - cos t)) (sin x) x := by
    simpa using ((hasDerivAt_cos x).const_sub 1).const_add δ
  have h := (h₁.fun_div h₂ hq.ne')
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hp] with t ht using volumes_eq δ κ ht
  · rw [volumes_eq δ κ hp]
    field_simp

/-- The logarithmic rate controls the derivative away from the endpoints. -/
theorem deriv_ratio (hd : 0 ≤ δ) (hk : 0 < κ) (hx : x ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (ratio δ κ) (ratio δ κ x * rate δ κ x) x := by
  have hs := ((deriv_sinc hx).fun_pow 4).const_mul κ
  have hv := (deriv_volumes hd hk hx).fun_pow 3
  refine (hs.mul hv).congr_deriv ?_
  unfold ratio rate
  norm_num
  ring

private lemma ratio_pos (hd : 0 ≤ δ) (hk : 0 < κ) (hx : x ∈ Ioo (0 : ℝ) π) :
    0 < ratio δ κ x := by
  have hp := hx.1
  have hs := sin_pos_of_mem_Ioo hx
  have hq := volume_pos hd ⟨hp, hx.2.le⟩
  rw [ratio_formula δ κ hp]
  positivity

/-- At least as much uniform inertia gives a strictly decreasing ratio on the closed ascent. -/
theorem strict_decrease (hd : 0 ≤ δ) (hk : 1 ≤ κ) :
    StrictAntiOn (ratio δ κ) (Icc 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_ratio hd κ)
  rw [interior_Icc]
  intro t ht
  have hk' := zero_lt_one.trans_le hk
  have hp := ht.1
  have hr := ratio_pos hd hk' ht
  rw [(deriv_ratio hd hk' ht).deriv]
  exact mul_neg_of_pos_of_neg hr ((rate_bound hd hk ht).trans (by linarith only [hp]))

/-- At matched inertia, stratification strictly lowers the fourth power of speed at
every positive time through the first stop, including the zero-volume solution. -/
theorem matched (hd : 0 ≤ δ) (hx : x ∈ Ioc (0 : ℝ) π) :
    sin x ^ 4 / (δ + 1 - cos x) ^ 3 < x ^ 4 / (δ + x ^ 2 / 2) ^ 3 := by
  have hp := hx.1
  have h := strict_decrease hd (le_refl (1 : ℝ)) ⟨le_rfl, pi_pos.le⟩ ⟨hp.le, hx.2⟩ hp
  rw [ratio_formula δ 1 hp, release] at h
  simp only [one_mul, one_pow, ite_self, ← add_sub_assoc] at h
  exact (div_lt_one (by positivity)).mp h

/-- If uniform inertia is greater, the two fourth powers of speed agree at a
unique interior phase. Neither the common zero launch speed for finite radius
nor the singular zero-volume launch is included in the crossing. -/
theorem crossing (hd : 0 ≤ δ) (hk : 1 < κ) :
    ∃! t : ℝ, t ∈ Ioo (0 : ℝ) π ∧
      sin t ^ 4 / (δ + 1 - cos t) ^ 3 = t ^ 4 / (κ * (κ * δ + t ^ 2 / 2) ^ 3) := by
  have h₀ : 1 < ratio δ κ 0 := by
    rw [release]
    split
    · exact hk
    · exact one_lt_pow₀ hk (by decide)
  have hπ : ratio δ κ π < 1 := by simpa only [stop] using (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' pi_pos.le (continuous_ratio hd κ)
    (show (1 : ℝ) ∈ Icc (ratio δ κ π) (ratio δ κ 0) from ⟨hπ.le, h₀.le⟩)
  have hx' : x ∈ Ioo (0 : ℝ) π := by
    constructor
    · exact hx.1.lt_of_ne (by intro h; rw [← h] at he; exact h₀.ne he.symm)
    · exact hx.2.lt_of_ne (by intro h; rw [h] at he; exact hπ.ne he)
  have hiff (t : ℝ) (ht : 0 < t) : ratio δ κ t = 1 ↔
      sin t ^ 4 / (δ + 1 - cos t) ^ 3 = t ^ 4 / (κ * (κ * δ + t ^ 2 / 2) ^ 3) := by
    have hk' := zero_lt_one.trans hk
    rw [ratio_formula δ κ ht, ← add_sub_assoc, div_eq_one_iff_eq (by positivity)]
  refine ⟨x, ⟨hx', (hiff x hx'.1).mp he⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  exact (strict_decrease hd hk.le).injOn ⟨hy.1.le, hy.2.le⟩ hx
    (((hiff y hy.1).mpr hy').trans he.symm)

/-- Integrating the rate bound by an exponential comparison controls all positive phases.
The matched speed ratio is therefore below exp(-x²/24). -/
theorem envelope (hd : 0 ≤ δ) (hk : 1 ≤ κ) (hx : x ∈ Ioc (0 : ℝ) π) :
    ratio δ κ x < ratio δ κ 0 * exp (-(x ^ 2 / 6)) := by
  let f (t : ℝ) := ratio δ κ t * exp (t ^ 2 / 6)
  have hc : ContinuousOn f (Icc 0 π) := (continuous_ratio hd κ).mul
    ((continuous_id.pow 2).div_const 6).rexp.continuousOn
  have hm : StrictAntiOn f (Icc 0 π) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    rw [interior_Icc]
    intro t ht
    have hk' := zero_lt_one.trans_le hk
    have hf : HasDerivAt f (f t * (rate δ κ t + t / 3)) t := by
      refine ((deriv_ratio hd hk' ht).mul (((hasDerivAt_pow 2 t).div_const 6).exp)).congr_deriv ?_
      dsimp [f]
      norm_num
      ring
    rw [hf.deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (ratio_pos hd hk' ht) (exp_pos _))
      (by linarith only [rate_bound hd hk ht])
  have h := hm ⟨le_rfl, pi_pos.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
  rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)]
  simpa [f] using h

-- At every positive interior phase the trigonometric contribution to
-- the weighted volume ratio is strictly smaller than one.
private lemma weighted_gap (hx : x ∈ Ioo (0 : ℝ) π) :
    sinc x * (x ^ 2 / 2) < 1 - cos x := by
  let f (t : ℝ) := 1 - cos t - t * sin t / 2
  have hc : Continuous f := (continuous_const.sub continuous_cos).sub
    ((continuous_id.mul continuous_sin).div_const 2)
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) : 0 < deriv f t := by
    have h : HasDerivAt f ((sin t - t * cos t) / 2) t := by
      refine (((hasDerivAt_cos t).const_sub 1).sub
        (((hasDerivAt_id' t).mul (hasDerivAt_sin t)).div_const 2)).congr_deriv ?_
      ring
    rw [h.deriv]
    exact half_pos (sin_gap ht)
  have he : 0 < 1 - cos x - x * sin x / 2 := by simpa [f] using gain hc hd hx
  have hp := hx.1
  have hr : sinc x * (x ^ 2 / 2) = x * sin x / 2 := by
    rw [sinc_of_ne_zero hp.ne']
    field_simp
  exact hr.trans_lt (sub_pos.mp he)

/-- A crossing can occur only while κ times sinc still exceeds one.
This conclusion does not require κ to be at least one. -/
theorem sinc_test (hd : 0 ≤ δ) (hk : 0 < κ) (hx : x ∈ Ioo (0 : ℝ) π)
    (hb : κ * sinc x ≤ 1) : ratio δ κ x < 1 := by
  have hp := hx.1
  have hs : 0 < sinc x := sinc_pos (by rw [abs_of_pos hp]; exact hx.2)
  have hq := volume_pos hd ⟨hp, hx.2.le⟩
  have h₁ : 0 < volumes δ κ x := by
    rw [volumes_eq δ κ hp]
    positivity
  have h₂ : sinc x * volumes δ κ x < 1 := by
    rw [volumes_eq δ κ hp, ← mul_div_assoc, div_lt_one hq]
    linarith only [mul_le_mul_of_nonneg_right hb hd, weighted_gap hx]
  calc
    ratio δ κ x = κ * sinc x * (sinc x * volumes δ κ x) ^ 3 := by unfold ratio; ring
    _ ≤ (sinc x * volumes δ κ x) ^ 3 := mul_le_of_le_one_left (by positivity) hb
    _ < 1 := pow_lt_one₀ (mul_pos hs h₁).le h₂ (by decide)

/-- If uniform inertia is no larger, the stratified speed stays strictly below it. -/
theorem no_crossing (hd : 0 ≤ δ) (hk : 0 < κ) (hκ : κ ≤ 1)
    (hx : x ∈ Ioc (0 : ℝ) π) : ratio δ κ x < 1 := by
  rcases hx.2.eq_or_lt with he | he
  · rw [he, stop]
    exact zero_lt_one
  · apply sinc_test hd hk ⟨hx.1, he⟩
    exact (mul_le_of_le_one_right hk.le (sinc_le_one x)).trans hκ

/-- Holding the inertia ratio fixed, increasing the release parameter shifts
the unique crossing to a later phase. -/
theorem crossing_order {ε y : ℝ} (hd : 0 ≤ δ) (he : δ < ε) (hk : 1 < κ)
    (hx : x ∈ Ioo (0 : ℝ) π) (hy : y ∈ Ioo (0 : ℝ) π)
    (h₁ : ratio δ κ x = 1) (h₂ : ratio ε κ y = 1) : x < y := by
  have hp := hx.1
  have hk' := zero_lt_one.trans hk
  have hs : 0 < sinc x := sinc_pos (by rw [abs_of_pos hp]; exact hx.2)
  have hb : 1 < κ * sinc x := lt_of_not_ge fun h => (sinc_test hd hk' hx h).ne h₁
  have hd' := hd.trans he.le
  have hq := volume_pos hd ⟨hp, hx.2.le⟩
  have hq' := volume_pos hd' ⟨hp, hx.2.le⟩
  have hn : x ^ 2 / 2 < κ * (1 - cos x) := by
    have ha : 0 < x ^ 2 / 2 := by positivity
    linarith only [mul_lt_mul_of_pos_left (weighted_gap hx) hk', mul_lt_mul_of_pos_right hb ha]
  have hv : volumes δ κ x < volumes ε κ x := by
    rw [volumes_eq δ κ hp, volumes_eq ε κ hp, div_lt_div_iff₀ hq hq']
    linarith only [mul_pos (sub_pos.mpr he) (sub_pos.mpr hn)]
  have hv₀ : 0 < volumes δ κ x := by
    rw [volumes_eq δ κ hp]
    positivity
  have hr : ratio ε κ y < ratio ε κ x := by
    rw [h₂, ← h₁]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hv hv₀.le (by decide)) (by positivity)
  by_contra! h
  exact hr.not_ge ((strict_decrease hd' hk.le).antitoneOn
    ⟨hy.1.le, hy.2.le⟩ ⟨hx.1.le, hx.2.le⟩ h)

end ThermalComparison

#print axioms ThermalComparison.rate_bound
#print axioms ThermalComparison.ratio_formula
#print axioms ThermalComparison.release
#print axioms ThermalComparison.stop
#print axioms ThermalComparison.continuous_ratio
#print axioms ThermalComparison.deriv_ratio
#print axioms ThermalComparison.strict_decrease
#print axioms ThermalComparison.matched
#print axioms ThermalComparison.crossing
#print axioms ThermalComparison.envelope
#print axioms ThermalComparison.sinc_test
#print axioms ThermalComparison.no_crossing
#print axioms ThermalComparison.crossing_order
