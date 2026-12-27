import Loss

/-!
# Physical derivative errors for the parabolic beam and midpoint pluck

The cosine projection is the scaled slope on the left half of the string
and the scaled curvature on each half of the beam. The string corner is
excluded when differentiating the target and has zero measure in the integral.
-/

namespace ModeEnergy

open Real Finset ModeProfile MeasureTheory

noncomputable section

/-- Initial parabolic deflection on the unit beam, extended by its polynomial. -/
def parabola (t : ℝ) : ℝ := t * (t - 1) / 10

/-! ### The two derivative profiles -/

private theorem series_even (s : Finset ℕ) (a : ℕ → ℝ) (y : ℝ) :
    series s a (-y) = series s a y := by
  simp only [series, mul_neg, cos_neg]

private theorem series_reflection (s : Finset ℕ) (a : ℕ → ℝ) (y : ℝ) :
    series s a (2 - y) = -series s a y := by
  unfold series
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_sub, mul_comm (wave j) 2, cos_sub, cos_two_mul, sin_two_mul, cos_wave]
  ring

private theorem pluck_term_deriv (j : ℕ) (y : ℝ) :
    HasDerivAt (pluckTerm j) (optimal j * cos (wave j * y) / 10) y := by
  have hk := wave_pos j
  apply ((hasDerivAt_const_mul (x := y) (wave j)).sin.const_mul
    (sin (wave j) / (5 * wave j ^ 2))).congr_deriv
  unfold optimal
  field_simp
  ring

private theorem pluck_deriv (m : ℕ) (y : ℝ) :
    HasDerivAt (pluck m) (series (range m) optimal y / 10) y := by
  unfold pluck series
  rw [Finset.sum_div]
  exact HasDerivAt.fun_sum (fun j _ => pluck_term_deriv j y)

/-- The common series represents the scaled left-half string slope. -/
theorem pluck_slope (m : ℕ) (y : ℝ) :
    series (range m) optimal y = 10 * deriv (pluck m) y := by
  rw [(pluck_deriv m y).deriv]
  ring

/-- Reflection reverses the slope on the right half of the string. -/
theorem pluck_reflected (m : ℕ) (y : ℝ) :
    series (range m) optimal y = -10 * deriv (pluck m) (2 - y) := by
  rw [(pluck_deriv m _).deriv, series_reflection]
  ring

private theorem beam_first (m : ℕ) :
    deriv (beam m) = fun v => -pluck m (1 + 2 * v) := by
  funext v
  have h := (shifted_derivative m (1 + 2 * v)).deriv
  rwa [show (1 + 2 * v - 1) / 2 = v by ring] at h

private theorem chain {f : ℝ → ℝ} {t d : ℝ}
    (h : HasDerivAt f d (1 + 2 * t)) :
    HasDerivAt (fun v => -f (1 + 2 * v)) (-(d * 2)) t := by
  have hc : HasDerivAt (fun v => 1 + 2 * v) 2 t :=
    (hasDerivAt_const_mul (x := t) (2 : ℝ)).const_add 1
  exact (h.comp t hc).neg

private theorem beam_deriv (m : ℕ) (t : ℝ) :
    HasDerivAt (deriv (beam m)) (series (range m) optimal (1 - 2 * t) / 5) t := by
  rw [beam_first]
  apply (chain (t := t) (pluck_deriv m (1 + 2 * t))).congr_deriv
  rw [show 1 + 2 * t = 2 - (1 - 2 * t) by ring, series_reflection]
  ring

/-- Reading the left half from the centre to the support rescales curvature by five. -/
theorem beam_curvature (m : ℕ) (y : ℝ) :
    series (range m) optimal y = 5 * deriv (deriv (beam m)) ((1 - y) / 2) := by
  rw [(beam_deriv m _).deriv, show 1 - 2 * ((1 - y) / 2) = y by ring]
  ring

/-- Curvature has the same sign at the reflected point of the unit beam. -/
theorem beam_reflected (m : ℕ) (y : ℝ) :
    series (range m) optimal y = 5 * deriv (deriv (beam m)) ((1 + y) / 2) := by
  rw [(beam_deriv m _).deriv, show 1 - 2 * ((1 + y) / 2) = -y by ring, series_even]
  ring

theorem parabola_curvature (t : ℝ) : deriv (deriv parabola) t = 1 / 5 := by
  have he : deriv parabola = fun y => (2 * y - 1) / 10 := by
    funext y
    have hy := hasDerivAt_id' y
    have hd : HasDerivAt parabola ((2 * y - 1) / 10) y := by
      apply ((hy.mul (hy.sub_const 1)).div_const 10).congr_deriv
      ring
    exact hd.deriv
  rw [he, (((hasDerivAt_const_mul (x := t) (2 : ℝ)).sub_const 1).div_const 10).deriv]
  norm_num

private theorem tent_left {x : ℝ} (hx : x < 1) : deriv tent x = 1 / 10 := by
  apply HasDerivAt.deriv
  apply ((hasDerivAt_id' x).div_const 10).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hx] with y hy
  simp only [tent, min_eq_left (show y ≤ 2 - y by linarith only [hy])]

private theorem tent_right {x : ℝ} (hx : 1 < x) : deriv tent x = -1 / 10 := by
  apply HasDerivAt.deriv
  apply (((hasDerivAt_id' x).const_sub 2).div_const 10).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  simp only [tent, min_eq_right (show 2 - y ≤ y by linarith only [hy])]

/-! ### Folding the two physical intervals -/

private theorem folded {f g : ℝ → ℝ} (hg : Continuous g)
    (hl : Set.EqOn f g (Set.Ioo 0 1))
    (hr : Set.EqOn f (fun x => g (2 - x)) (Set.Ioo 1 2)) :
    (∫ x in (0 : ℝ)..2, f x) = 2 * ∫ y in (0 : ℝ)..1, g y := by
  have hc : Continuous (fun x => g (2 - x)) := hg.comp (continuous_const.sub continuous_id')
  have h₁ : IntervalIntegrable f volume 0 1 := by
    apply (hg.intervalIntegrable _ _).congr_uIoo
    rw [Set.uIoo_of_le zero_le_one]
    exact hl.symm
  have h₂ : IntervalIntegrable f volume 1 2 := by
    apply (hc.intervalIntegrable _ _).congr_uIoo
    rw [Set.uIoo_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact hr.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one hl,
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2) hr,
    intervalIntegral.integral_comp_sub_left g 2, sub_self,
    show (2 : ℝ) - 1 = 1 by norm_num, two_mul]

private theorem beam_fold {f g : ℝ → ℝ} (hg : Continuous g)
    (hl : ∀ y : ℝ, f ((1 - y) / 2) = g y)
    (hr : ∀ y : ℝ, f ((1 + y) / 2) = g y) :
    (∫ t in (0 : ℝ)..1, f t) = ∫ y in (0 : ℝ)..1, g y := by
  have hc : Continuous (fun x => g (1 - x)) := hg.comp (continuous_const.sub continuous_id')
  have h : (∫ x in (0 : ℝ)..2, f (x / 2)) = 2 * ∫ x in (0 : ℝ)..1, g (1 - x) := by
    apply folded hc
    · intro x _
      simpa only [sub_sub_cancel] using hl (1 - x)
    · intro x _
      have he := hr (1 - (2 - x))
      rwa [show 1 + (1 - (2 - x)) = x by ring] at he
  rw [intervalIntegral.integral_comp_div f (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul,
    zero_div, div_self two_ne_zero, intervalIntegral.integral_comp_sub_left g 1,
    sub_self, sub_zero] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- The string slope is differentiated only on the two open halves.
The value assigned by deriv at the corner has no effect on the integral. -/
theorem pluck_error (m : ℕ) :
    (∫ x in (0 : ℝ)..2, (deriv tent x - deriv (pluck m) x) ^ 2) =
      loss (range m) optimal / 50 := by
  let g (y : ℝ) := (1 - series (range m) optimal y) ^ 2 / 100
  have hs := series_continuous (range m) optimal
  have hc : Continuous g := by unfold g; fun_prop
  have hl : Set.EqOn (fun x => (deriv tent x - deriv (pluck m) x) ^ 2) g (Set.Ioo 0 1) := by
    intro x hx
    dsimp only [g]
    rw [tent_left hx.2, pluck_slope]
    ring
  have hr : Set.EqOn (fun x => (deriv tent x - deriv (pluck m) x) ^ 2)
      (fun x => g (2 - x)) (Set.Ioo 1 2) := by
    intro x hx
    dsimp only [g]
    rw [tent_right hx.1, pluck_reflected, sub_sub_cancel]
    ring
  rw [folded hc hl hr]
  unfold g loss
  rw [intervalIntegral.integral_div]
  ring

/-- The integral over the entire unit beam uses the two reflected half-intervals,
each of which contributes half the integral of the scaled projection error. -/
theorem beam_error (m : ℕ) :
    (∫ t in (0 : ℝ)..1, (deriv (deriv parabola) t - deriv (deriv (beam m)) t) ^ 2) =
      loss (range m) optimal / 25 := by
  let g (y : ℝ) := (1 - series (range m) optimal y) ^ 2 / 25
  have hs := series_continuous (range m) optimal
  have hc : Continuous g := by unfold g; fun_prop
  calc
    _ = ∫ y in (0 : ℝ)..1, g y := by
      apply beam_fold hc
      · intro y
        unfold g
        rw [parabola_curvature, beam_curvature]
        ring
      · intro y
        unfold g
        rw [parabola_curvature, beam_reflected]
        ring
    _ = _ := by
      unfold g loss
      rw [intervalIntegral.integral_div]

/-! ### Relative squared errors -/

/-- Squared norms of the two exact derivatives in their respective spatial units. -/
theorem derivative_norms :
    (∫ x in (0 : ℝ)..2, deriv tent x ^ 2) = 1 / 50 ∧
    (∫ t in (0 : ℝ)..1, deriv (deriv parabola) t ^ 2) = 1 / 25 := by
  constructor
  · have hz : pluck 0 = fun _ => 0 := by funext x; simp [pluck]
    simpa [hz, optimal_loss] using pluck_error 0
  · simp only [parabola_curvature, intervalIntegral.integral_const, smul_eq_mul]
    norm_num

/-- The two relative squared errors equal ten times the signed midpoint deficit. -/
theorem relative_errors (m : ℕ) :
    (∫ x in (0 : ℝ)..2, (deriv tent x - deriv (pluck m) x) ^ 2) /
      (∫ x in (0 : ℝ)..2, deriv tent x ^ 2) = 10 * residual m ∧
    (∫ t in (0 : ℝ)..1, (deriv (deriv parabola) t - deriv (deriv (beam m)) t) ^ 2) /
      (∫ t in (0 : ℝ)..1, deriv (deriv parabola) t ^ 2) = 10 * residual m := by
  rw [derivative_norms.1, derivative_norms.2, pluck_error, beam_error, cutoff_loss]
  constructor <;> ring

#print axioms pluck_slope
#print axioms pluck_reflected
#print axioms beam_curvature
#print axioms beam_reflected
#print axioms parabola_curvature
#print axioms pluck_error
#print axioms beam_error
#print axioms derivative_norms
#print axioms relative_errors

end

end ModeEnergy
