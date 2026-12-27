import Coefficients

/-!
# Squared error for an arbitrary finite selection of odd modes

On the half string the target slope is constant. A reflection of the same
cosine basis represents the beam curvature. This calculation allows arbitrary
real coefficients and supplies the exact extra error from changing them.
-/

namespace ModeEnergy

open Real Finset ModeProfile

noncomputable section

/-- Cosine expansion on the left half of the physical string. -/
def series (s : Finset ℕ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ j ∈ s, a j * cos (wave j * y)

/-- Projection coefficient for the constant target one. -/
def optimal (j : ℕ) : ℝ := 2 * sin (wave j) / wave j

/-- Squared error on the unit interval after scaling the target to one. -/
def loss (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (1 - series s a y) ^ 2

theorem series_continuous (s : Finset ℕ) (a : ℕ → ℝ) : Continuous (series s a) := by
  unfold series
  fun_prop

private theorem moment (j : ℕ) :
    (∫ y in (0 : ℝ)..1, cos (wave j * y)) = optimal j / 2 := by
  have hw := (wave_pos j).ne'
  have h (y : ℝ) : HasDerivAt (fun v => sin (wave j * v) / wave j) (cos (wave j * y)) y := by
    apply ((hasDerivAt_const_mul (x := y) (wave j)).sin.div_const (wave j)).congr_deriv
    field_simp
  have hc : Continuous (fun y => cos (wave j * y)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y)
    (hc.intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, sin_zero, zero_div, sub_zero, optimal]
  ring

private theorem pair (s : Finset ℕ) (a : ℕ → ℝ) {j : ℕ} (hj : j ∈ s) :
    (∫ y in (0 : ℝ)..1, cos (wave j * y) * series s a y) = a j / 2 := by
  unfold series
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · have eq (i : ℕ) (y : ℝ) : cos (wave j * y) * (a i * cos (wave i * y)) =
        a i * (cos (wave j * y) * cos (wave i * y)) := mul_left_comm _ _ _
    simp_rw [eq, intervalIntegral.integral_const_mul, cosine_gram]
    simp [mul_ite, hj]
    ring
  · intro i _
    apply Continuous.intervalIntegrable
    fun_prop

theorem square_integral (s : Finset ℕ) (a : ℕ → ℝ) :
    (∫ y in (0 : ℝ)..1, series s a y ^ 2) = (∑ j ∈ s, a j ^ 2) / 2 := by
  have h (y : ℝ) : series s a y ^ 2 =
      ∑ j ∈ s, a j * (cos (wave j * y) * series s a y) := by
    simp_rw [← mul_assoc]
    rw [← sum_mul, sq]
    rfl
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum, Finset.sum_div]
  · apply sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_const_mul, pair s a hj]
    ring
  · intro j _
    have hc := series_continuous s a
    apply Continuous.intervalIntegrable
    fun_prop

private theorem first_integral (s : Finset ℕ) (a : ℕ → ℝ) :
    (∫ y in (0 : ℝ)..1, series s a y) = (∑ j ∈ s, a j * optimal j) / 2 := by
  unfold series
  rw [intervalIntegral.integral_finsetSum, Finset.sum_div]
  · apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, moment]
    ring
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop

theorem optimal_square (j : ℕ) : optimal j ^ 2 / 2 = 2 / wave j ^ 2 := by
  unfold optimal
  rw [div_pow, mul_pow, phase_square]
  ring

/-- Exact Pythagorean identity for any support and any real weights. -/
theorem loss_formula (s : Finset ℕ) (a : ℕ → ℝ) :
    loss s a = 1 - (∑ j ∈ s, 2 / wave j ^ 2) +
      (∑ j ∈ s, (a j - optimal j) ^ 2) / 2 := by
  have h (y : ℝ) : (1 - series s a y) ^ 2 =
      (1 - 2 * series s a y) + series s a y ^ 2 := by ring
  have hc := series_continuous s a
  have hd : Continuous (fun y => 2 * series s a y) := by fun_prop
  have he : Continuous (fun y => 1 - 2 * series s a y) := by fun_prop
  have hf : Continuous (fun y => series s a y ^ 2) := by fun_prop
  have hg : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  unfold loss
  simp_rw [h]
  rw [intervalIntegral.integral_add (he.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    first_integral, square_integral]
  have hsum : (∑ j ∈ s, (a j - optimal j) ^ 2) =
      (∑ j ∈ s, a j ^ 2) - 2 * (∑ j ∈ s, a j * optimal j) + 2 * (∑ j ∈ s, 2 / wave j ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← optimal_square]
    ring
  rw [hsum, smul_eq_mul]
  ring

theorem optimal_loss (s : Finset ℕ) :
    loss s optimal = 1 - (∑ j ∈ s, 2 / wave j ^ 2) := by
  simp [loss_formula]

/-- Equality requires and suffices for agreement on the retained modes. -/
theorem uniquely_optimal (s : Finset ℕ) (a : ℕ → ℝ) :
    loss s optimal ≤ loss s a ∧
    (loss s a = loss s optimal ↔ ∀ j ∈ s, a j = optimal j) := by
  rw [optimal_loss, loss_formula]
  have h (j : ℕ) (_ : j ∈ s) : 0 ≤ (a j - optimal j) ^ 2 := sq_nonneg _
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (sum_nonneg h) (by norm_num))
  rw [add_eq_left, div_eq_zero_iff, sum_eq_zero_iff_of_nonneg h]
  simp [sub_eq_zero]

theorem cutoff_loss (m : ℕ) :
    loss (range m) optimal = 10 * ModeProfile.residual m := by
  rw [optimal_loss, ← (common_deficit m).2, Finset.mul_sum]
  apply congrArg (fun z : ℝ => 1 - z)
  exact sum_congr rfl fun j _ => ((common_weights j).2.1.trans (common_weights j).2.2).symm

end

end ModeEnergy

#print axioms ModeEnergy.series_continuous
#print axioms ModeEnergy.square_integral
#print axioms ModeEnergy.optimal_square
#print axioms ModeEnergy.loss_formula
#print axioms ModeEnergy.optimal_loss
#print axioms ModeEnergy.uniquely_optimal
#print axioms ModeEnergy.cutoff_loss
