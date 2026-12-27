import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quarter-period shift for two signed Fourier profiles

A derivative of each beam polynomial gives a translated pluck polynomial after
rescaling the spatial coordinate. A finite projection argument locates the
unique worst displacement error for every truncation, including the empty sum.
-/

namespace ModeProfile

open Real Finset Filter
open scoped Topology

noncomputable section

/-- Physical wavenumber of odd string mode number 2j+1 on the interval [0,2]. -/
def wave (j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * π / 2

/-- Signed odd sine term for the unit beam. -/
def beamTerm (j : ℕ) (t : ℝ) : ℝ :=
  -1 / (10 * wave j ^ 3) * sin (2 * wave j * t)

/-- Signed odd sine term for the length-two string. -/
def pluckTerm (j : ℕ) (x : ℝ) : ℝ :=
  sin (wave j) / (5 * wave j ^ 2) * sin (wave j * x)

/-- Keep the first M positive odd modes of the beam. -/
def beam (M : ℕ) (t : ℝ) : ℝ := ∑ j ∈ range M, beamTerm j t

/-- Keep the first M positive odd modes of the pluck. -/
def pluck (M : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range M, pluckTerm j x

/-- Initial pluck on [0,2], extended by the same two lines outside. -/
def tent (x : ℝ) : ℝ := min x (2 - x) / 10

/-- Odd continuation across the left support of the beam. Only [-1,1] is needed. -/
def oddBeam (t : ℝ) : ℝ := t * (|t| - 1) / 10

/-- Deficit at the physical midpoint. -/
def residual (M : ℕ) : ℝ := 1 / 10 - ∑ j ∈ range M, 1 / (5 * wave j ^ 2)

theorem wave_pos (j : ℕ) : 0 < wave j := by
  unfold wave
  positivity

theorem cos_wave (j : ℕ) : cos (wave j) = 0 := by
  rw [show wave j = j * π + π / 2 by unfold wave; ring, cos_add_pi_div_two,
    sin_nat_mul_pi, neg_zero]

theorem sin_wave (j : ℕ) : sin (wave j) = (-1 : ℝ) ^ j := by
  rw [show wave j = j * π + π / 2 by unfold wave; ring, sin_add_pi_div_two,
    cos_nat_mul_pi]

/-! ### Differentiation before and after rescaling -/

/-- The minus sign comes from the deflection of the beam. The argument
(x−1)/2 includes the factor two between the physical lengths. -/
theorem shifted_term (j : ℕ) (x : ℝ) :
    HasDerivAt (beamTerm j) (-pluckTerm j x) ((x - 1) / 2) := by
  have hk := wave_pos j
  have h := hasDerivAt_const_mul (x := (x - 1) / 2) (2 * wave j)
  apply (h.sin.const_mul (-1 / (10 * wave j ^ 3))).congr_deriv
  unfold pluckTerm
  rw [show 2 * wave j * ((x - 1) / 2) = wave j * x - wave j by ring, cos_sub,
    cos_wave, mul_zero, zero_add]
  field_simp
  ring

/-- Signed quarter-period identity for each truncated beam derivative. -/
theorem shifted_derivative (M : ℕ) (x : ℝ) :
    HasDerivAt (beam M) (-pluck M x) ((x - 1) / 2) := by
  unfold beam pluck
  rw [← sum_neg_distrib]
  exact HasDerivAt.fun_sum (fun j _ => shifted_term j x)

private theorem odd_derivative (t : ℝ) :
    HasDerivAt oddBeam ((2 * |t| - 1) / 10) t := by
  have hid := hasDerivAt_id' t
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [abs_of_neg h]
    have hp : HasDerivAt (fun y : ℝ => y * (-y - 1) / 10) ((2 * -t - 1) / 10) t :=
      ((hid.mul (hid.neg.sub_const 1)).div_const 10).congr_deriv (by simp only [Pi.neg_apply]; ring)
    apply hp.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp only [oddBeam, abs_of_neg hy]
  · rw [hasDerivAt_iff_tendsto_slope_zero, abs_zero, mul_zero]
    have hc : Continuous (fun y : ℝ => (|y| - 1) / 10) := by fun_prop
    apply (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y ≠ 0 := hy
    simp only [oddBeam, smul_eq_mul, zero_add, zero_mul, zero_div, sub_zero]
    field_simp
  · rw [abs_of_pos h]
    have hp : HasDerivAt (fun y : ℝ => y * (y - 1) / 10) ((2 * t - 1) / 10) t :=
      ((hid.mul (hid.sub_const 1)).div_const 10).congr_deriv (by ring)
    apply hp.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp only [oddBeam, abs_of_pos hy]

theorem tent_eq (x : ℝ) : tent x = (1 - |x - 1|) / 10 := by
  unfold tent
  rcases le_total x 1 with hx | hx
  · rw [abs_of_nonpos (sub_nonpos.mpr hx), min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hx), min_eq_right (by linarith)]
    ring

/-- The exact odd beam profile is differentiable even at its reflection point. -/
theorem shifted_profile (x : ℝ) :
    HasDerivAt oddBeam (-tent x) ((x - 1) / 2) := by
  apply (odd_derivative _).congr_deriv
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), tent_eq]
  ring

/-- The displacement residual equals minus the derivative residual in beam units. -/
theorem shifted_residual (M : ℕ) (x : ℝ) :
    HasDerivAt (fun t => oddBeam t - beam M t) (-(tent x - pluck M x)) ((x - 1) / 2) := by
  exact ((shifted_profile x).sub (shifted_derivative M x)).congr_deriv (by ring)

/-- Differentiating the shifted residual in physical string units costs a factor 1/2. -/
theorem string_derivative (M : ℕ) (x : ℝ) :
    HasDerivAt (fun y => oddBeam ((y - 1) / 2) - beam M ((y - 1) / 2))
      ((pluck M x - tent x) / 2) x := by
  have hc := ((hasDerivAt_id' x).sub_const 1).div_const 2
  apply ((shifted_residual M x).comp x hc).congr_deriv
  ring

/-! ### Projection against the indicator of [0,u] -/

private def basis (j : ℕ) (y : ℝ) : ℝ := cos (wave j * y)

private def coeff (j : ℕ) (u : ℝ) : ℝ := sin (wave j * u) / wave j

private def poly (M : ℕ) (u y : ℝ) : ℝ := ∑ j ∈ range M, coeff j u * basis j y

private theorem integral_cos_mul {k : ℝ} (hk : k ≠ 0) (u : ℝ) :
    (∫ y in (0 : ℝ)..u, cos (k * y)) = sin (k * u) / k := by
  have hd (y : ℝ) : HasDerivAt (fun v => sin (k * v) / k) (cos (k * y)) y := by
    apply ((hasDerivAt_const_mul (x := y) k).sin.div_const k).congr_deriv
    field_simp
  have hc : Continuous (fun y => cos (k * y)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (hc.intervalIntegrable _ _)]
  simp

private theorem difference_integral (i j : ℕ) :
    (∫ y in (0 : ℝ)..1, cos ((wave i - wave j) * y)) = if i = j then 1 else 0 := by
  split
  · rename_i hij
    simp [hij]
  · rename_i hij
    have hk : wave i - wave j ≠ 0 := by
      have hn : (i : ℝ) ≠ (j : ℝ) := by exact_mod_cast hij
      rw [show wave i - wave j = ((i : ℝ) - j) * π by unfold wave; ring]
      exact mul_ne_zero (sub_ne_zero.mpr hn) pi_ne_zero
    rw [integral_cos_mul hk, mul_one, sin_sub, cos_wave, cos_wave]
    simp

/-- Orthogonality on the half string, with the physical norm squared equal to 1/2. -/
theorem cosine_gram (i j : ℕ) :
    (∫ y in (0 : ℝ)..1, cos (wave i * y) * cos (wave j * y)) =
      if i = j then 1 / 2 else 0 := by
  have hp : 0 < wave i + wave j := add_pos (wave_pos i) (wave_pos j)
  have hd : Continuous (fun y => cos ((wave i - wave j) * y)) := by fun_prop
  have ha : Continuous (fun y => cos ((wave i + wave j) * y)) := by fun_prop
  have h (y : ℝ) : 2 * (cos (wave i * y) * cos (wave j * y)) =
      cos ((wave i - wave j) * y) + cos ((wave i + wave j) * y) := by
    rw [← mul_assoc, two_mul_cos_mul_cos, sub_mul, add_mul]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _) (ha.intervalIntegrable _ _),
    difference_integral, integral_cos_mul hp.ne', mul_one, sin_add, cos_wave, cos_wave]
  split <;> simp

private theorem poly_continuous (M : ℕ) (u : ℝ) : Continuous (poly M u) := by
  unfold poly basis
  fun_prop

private theorem poly_integral (M : ℕ) (u : ℝ) :
    (∫ y in (0 : ℝ)..u, poly M u y) = ∑ j ∈ range M, coeff j u ^ 2 := by
  unfold poly
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul]
    unfold basis coeff
    rw [integral_cos_mul (wave_pos j).ne', sq]
  · intro j _
    exact (show Continuous (fun y => coeff j u * basis j y) by unfold basis; fun_prop).intervalIntegrable _ _

private theorem poly_pair (M : ℕ) (u : ℝ) (j : ℕ) (hj : j ∈ range M) :
    (∫ y in (0 : ℝ)..1, basis j y * poly M u y) = coeff j u / 2 := by
  unfold poly
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · have eq (i : ℕ) (y : ℝ) : basis j y * (coeff i u * basis i y) =
        coeff i u * (basis j y * basis i y) := mul_left_comm _ _ _
    simp_rw [eq, intervalIntegral.integral_const_mul, basis, cosine_gram]
    simp [mul_ite, hj]
    ring
  · intro i _
    apply Continuous.intervalIntegrable
    unfold basis
    fun_prop

private theorem poly_square (M : ℕ) (u : ℝ) :
    (∫ y in (0 : ℝ)..1, poly M u y ^ 2) = (∑ j ∈ range M, coeff j u ^ 2) / 2 := by
  have he (y : ℝ) : poly M u y ^ 2 =
      ∑ j ∈ range M, coeff j u * (basis j y * poly M u y) := by
    simp_rw [← mul_assoc]
    rw [← sum_mul, sq]
    rfl
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum, Finset.sum_div]
  · apply sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul, poly_pair M u i hi]
    ring
  · intro i _
    have hp := poly_continuous M u
    apply Continuous.intervalIntegrable
    unfold basis
    fun_prop

private theorem split_positive {p : ℝ → ℝ} (hp : Continuous p) (h1 : p 1 = 0)
    {u : ℝ} (hu : 0 < u) (hv : u ≤ 1) :
    0 < (∫ y in (0 : ℝ)..u, (1 / 2 - p y) ^ 2) + ∫ y in u..1, p y ^ 2 := by
  by_cases he : 1 / 2 - p u = 0
  · have hlt : u < 1 := hv.lt_of_ne (by intro h; rw [h, h1] at he; norm_num at he)
    apply add_pos_of_nonneg_of_pos
    · exact intervalIntegral.integral_nonneg_of_forall hu.le (fun _ => sq_nonneg _)
    · refine intervalIntegral.integral_pos hlt ((hp.pow 2).continuousOn)
        (fun _ _ => sq_nonneg _) ⟨u, ⟨le_rfl, hv⟩, ?_⟩
      exact sq_pos_of_ne_zero (by linarith only [he])
  · apply add_pos_of_pos_of_nonneg
    · exact intervalIntegral.integral_pos hu
        (((continuous_const.sub hp).pow 2).continuousOn) (fun _ _ => sq_nonneg _)
        ⟨u, ⟨hu.le, le_rfl⟩, sq_pos_of_ne_zero he⟩
    · exact intervalIntegral.integral_nonneg_of_forall hv (fun _ => sq_nonneg _)

/-- A finite cosine expansion cannot represent a nonempty interval indicator
on the half string. For the full interval, every basis element vanishes at one. -/
theorem strict_projection (M : ℕ) {u : ℝ} (hu : 0 < u) (hv : u ≤ 1) :
    2 * (∑ j ∈ range M, (sin (wave j * u) / wave j) ^ 2) < u := by
  have hp := poly_continuous M u
  have h1 : poly M u 1 = 0 := by simp [poly, basis, cos_wave]
  have h := split_positive hp h1 hu hv
  have he (y : ℝ) : (1 / 2 - poly M u y) ^ 2 = 1 / 4 - poly M u y + poly M u y ^ 2 := by
    ring
  have hc : Continuous (fun y => 1 / 4 - poly M u y) := continuous_const.sub hp
  have hq : Continuous (fun y => poly M u y ^ 2) := hp.pow 2
  simp_rw [he] at h
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hq.intervalIntegrable _ _),
    add_assoc, intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable _ _)
      (hq.intervalIntegrable _ _),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hp.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, poly_square, poly_integral] at h
  unfold coeff at h
  linarith only [h]

/-! ### Sharp midpoint error -/

private def centered (M : ℕ) (d : ℝ) : ℝ :=
  ∑ j ∈ range M, cos (wave j * d) / (5 * wave j ^ 2)

private theorem as_centered (M : ℕ) (x : ℝ) : pluck M x = centered M |x - 1| := by
  unfold pluck centered
  apply sum_congr rfl
  intro j _
  unfold pluckTerm
  rw [show wave j * |x - 1| = |wave j * (x - 1)| by rw [abs_mul, abs_of_pos (wave_pos j)],
    cos_abs, mul_sub, mul_one, cos_sub, cos_wave]
  ring

private theorem reflection (M : ℕ) (d : ℝ) : centered M (2 - d) = -centered M d := by
  unfold centered
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_sub, mul_comm (wave j) 2, cos_sub, cos_two_mul, sin_two_mul, cos_wave]
  ring

private theorem strict_drop (M : ℕ) {d : ℝ} (hd : 0 < d) (he : d ≤ 2) :
    centered M 0 - centered M d < d / 10 := by
  have h := strict_projection M (half_pos hd) (by linarith only [he])
  have hdrop : centered M 0 - centered M d =
      2 / 5 * ∑ j ∈ range M, (sin (wave j * (d / 2)) / wave j) ^ 2 := by
    unfold centered
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_zero, cos_zero, show wave j * d = 2 * (wave j * (d / 2)) by ring,
      cos_two_mul_eq_one_sub, div_pow]
    ring
  rw [hdrop]
  linarith only [h]

theorem midpoint (M : ℕ) : tent 1 - pluck M 1 = residual M := by
  rw [tent_eq, as_centered, sub_self, abs_zero, sub_zero]
  simp [centered, residual]

private theorem residual_eq (M : ℕ) : residual M = 1 / 10 - centered M 0 := by
  simp [centered, residual]

/-- Every finite sum underestimates the displacement at the plucking point. -/
theorem residual_pos (M : ℕ) : 0 < residual M := by
  have h := strict_drop M (by norm_num : (0 : ℝ) < 2) le_rfl
  have hf := reflection M 0
  rw [sub_zero] at hf
  rw [residual_eq]
  linarith only [hf, h]

private theorem centered_strict (M : ℕ) {d : ℝ} (hd : 0 < d) (he : d < 2) :
    |(1 - d) / 10 - centered M d| < residual M := by
  have h := strict_drop M hd he.le
  have h' := strict_drop M (by linarith only [he] : 0 < 2 - d) (by linarith only [hd])
  rw [reflection] at h'
  rw [residual_eq, abs_lt]
  exact ⟨by linarith only [h'], by linarith only [h]⟩

/-- The absolute error is strictly below its midpoint value everywhere else. -/
theorem error_lt_of_ne (M : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) (hn : x ≠ 1) :
    |tent x - pluck M x| < residual M := by
  rw [tent_eq, as_centered]
  exact centered_strict M (abs_pos.mpr (sub_ne_zero.mpr hn))
    (abs_lt.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)

/-- The largest absolute displacement error on the entire physical string. -/
theorem error_max (M : ℕ) :
    IsGreatest ((fun x => |tent x - pluck M x|) '' Set.Icc (0 : ℝ) 2) (residual M) := by
  constructor
  · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact (congrArg abs (midpoint M)).trans (abs_of_pos (residual_pos M))
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : x = 1
    · subst x
      exact ((congrArg abs (midpoint M)).trans (abs_of_pos (residual_pos M))).le
    · exact (error_lt_of_ne M hx h).le

private theorem beam_centered (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |(2 * t - 1) / 10 - deriv (beam M) t| = |(1 - 2 * t) / 10 - centered M (2 * t)| := by
  have h := (shifted_derivative M (1 + 2 * t)).deriv
  rw [show (1 + 2 * t - 1) / 2 = t by ring, as_centered, add_sub_cancel_left,
    abs_of_nonneg (by linarith only [ht] : 0 ≤ 2 * t)] at h
  rw [h, ← abs_neg ((2 * t - 1) / 10 - -centered M (2 * t))]
  congr 1
  ring

/-- Exactly the two supports attain the largest beam slope error. -/
theorem beam_supports (M : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (t = 0 ∨ t = 1) ∧ |(2 * t - 1) / 10 - deriv (beam M) t| = residual M ∨
    0 < t ∧ t < 1 ∧ |(2 * t - 1) / 10 - deriv (beam M) t| < residual M := by
  rw [beam_centered M ht.1]
  rcases ht.1.eq_or_lt with h | h
  · subst t
    left
    refine ⟨Or.inl rfl, ?_⟩
    rw [mul_zero, sub_zero, ← residual_eq, abs_of_pos (residual_pos M)]
  rcases ht.2.eq_or_lt with h' | h'
  · subst t
    left
    refine ⟨Or.inr rfl, ?_⟩
    have hf := reflection M 0
    rw [sub_zero] at hf
    rw [mul_one, hf, show (1 - 2) / 10 - -centered M 0 = -residual M by rw [residual_eq]; ring,
      abs_neg, abs_of_pos (residual_pos M)]
  · exact Or.inr ⟨h, h', centered_strict M (by linarith) (by linarith)⟩

/-- The same sharp error holds for the derivative on the physical unit beam. -/
theorem beam_error_max (M : ℕ) :
    IsGreatest ((fun t => |(2 * t - 1) / 10 - deriv (beam M) t|) '' Set.Icc (0 : ℝ) 1)
      (residual M) := by
  constructor
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    exact ((beam_supports M (t := 0) ⟨le_rfl, zero_le_one⟩).resolve_right
      (fun h => lt_irrefl _ h.1)).2
  · rintro _ ⟨t, ht, rfl⟩
    rcases beam_supports M ht with h | h
    · exact h.2.le
    · exact h.2.2.le

#print axioms wave_pos
#print axioms cos_wave
#print axioms sin_wave
#print axioms shifted_term
#print axioms shifted_derivative
#print axioms tent_eq
#print axioms shifted_profile
#print axioms shifted_residual
#print axioms string_derivative
#print axioms cosine_gram
#print axioms strict_projection
#print axioms midpoint
#print axioms residual_pos
#print axioms error_lt_of_ne
#print axioms error_max
#print axioms beam_supports
#print axioms beam_error_max

end

end ModeProfile
