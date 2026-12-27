import PhyslibExt.EarthScience.MalkmusBins
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reusing a fitted Malkmus coefficient at a different absorber amount

Local supplement to the positive-amount identity in `MalkmusBins`.
The argument uses a chord of the exponential and no moments of the coefficient.
-/

open MeasureTheory Filter Set
open PhyslibExt.EarthScience.Malkmus

namespace FrozenBand

/-! ## A. The strict chord inequality, including the equality case -/

private lemma chord {u v z : ℝ} (hu : 0 < u) (huv : u < v) (hz : z ≠ 0) :
    v * Real.exp (z * u) < u * Real.exp (z * v) + (v - u) := by
  have h₁ := mul_lt_mul_of_pos_right
    (Real.add_one_lt_exp (mul_ne_zero hz (sub_ne_zero.mpr huv.ne'))) (Real.exp_pos (z * u))
  rw [← Real.exp_add, show z * (v - u) + z * u = z * v by ring] at h₁
  have h₂ := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (-(z * u))) (Real.exp_pos (z * u)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₂
  linarith only [mul_lt_mul_of_pos_left h₁ hu,
    mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr huv).le]

private lemma shift (p x c t a : ℝ) :
    p * Real.exp (-x * t) * (a * Real.exp (c * t)) =
      p * (a * Real.exp ((c - x) * t)) := by
  rw [sub_mul, sub_eq_add_neg, Real.exp_add, neg_mul]
  ring

private lemma weighted_chord {p u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hp : 0 ≤ p) (x c : ℝ) :
    let A := p * Real.exp (-x * u) * (v * Real.exp (c * u))
    let B := p * Real.exp (-x * v) * (u * Real.exp (c * v)) + p * (v - u)
    A ≤ B ∧ (A = B ↔ p = 0 ∨ x = c) := by
  dsimp only
  rw [shift, shift, ← mul_add]
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  by_cases hc : x = c
  · subst x
    simp
  have hlt := mul_lt_mul_of_pos_left (chord hu huv (sub_ne_zero.mpr (Ne.symm hc))) h
  exact ⟨hlt.le, iff_of_false hlt.ne (not_or.mpr ⟨h.ne', hc⟩)⟩

/-- A single weighted bin with nonnegative weights, integrable mass and transmitted
masses, and an exact exponential fit at `0 < u < v`. Reuse at `v` underestimates
transmission, with equality precisely for a constant coefficient on the weighted part.
The underlying measure need not be finite, continuous or normalized. -/
theorem larger_amount {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f K : α → ℝ} {u v c : ℝ} (hu : 0 < u) (huv : u < v)
    (hn : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hiu : Integrable (fun x => f x * Real.exp (-K x * u)) μ)
    (hiv : Integrable (fun x => f x * Real.exp (-K x * v)) μ)
    (hfit : (∫ x, f x ∂μ) * Real.exp (-c * u) = ∫ x, f x * Real.exp (-K x * u) ∂μ) :
    (∫ x, f x ∂μ) * Real.exp (-c * v) ≤ (∫ x, f x * Real.exp (-K x * v) ∂μ) ∧
    ((∫ x, f x ∂μ) * Real.exp (-c * v) = (∫ x, f x * Real.exp (-K x * v) ∂μ) ↔
      ∀ᵐ x ∂μ, f x = 0 ∨ K x = c) := by
  let A := fun x => f x * Real.exp (-K x * u) * (v * Real.exp (c * u))
  let B := fun x => f x * Real.exp (-K x * v) * (u * Real.exp (c * v)) + f x * (v - u)
  have hiA : Integrable A μ := hiu.mul_const _
  have hiB : Integrable B μ := (hiv.mul_const _).add (hf.mul_const _)
  have hAB : A ≤ᵐ[μ] B := hn.mono fun x hx => (weighted_chord hu huv hx (K x) c).1
  have hae : A =ᵐ[μ] B ↔ ∀ᵐ x ∂μ, f x = 0 ∨ K x = c := by
    constructor
    · intro he
      filter_upwards [hn, he] with x hx h
      exact (weighted_chord hu huv hx (K x) c).2.mp h
    · intro he
      filter_upwards [hn, he] with x hx h
      exact (weighted_chord hu huv hx (K x) c).2.mpr h
  have hA : (∫ x, A x ∂μ) = (∫ x, f x ∂μ) * v := by
    dsimp only [A]
    rw [integral_mul_const, ← hfit, shift, sub_self, zero_mul, Real.exp_zero, mul_one]
  have hB : (∫ x, B x ∂μ) = (∫ x, f x * Real.exp (-K x * v) ∂μ) * (u * Real.exp (c * v)) +
      (∫ x, f x ∂μ) * (v - u) := by
    dsimp only [B]
    rw [integral_add (hiv.mul_const _) (hf.mul_const _), integral_mul_const, integral_mul_const]
  have hle := integral_mono_ae hiA hiB hAB
  have heq := integral_eq_iff_of_ae_le hiA hiB hAB
  rw [hA, hB] at hle heq
  rw [hae] at heq
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    div_eq_iff (Real.exp_pos _).ne', ← heq]
  refine ⟨?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hu).mp
    linarith only [hle]
  · constructor
    · intro h
      rw [h]
      ring
    · intro h
      apply mul_left_cancel₀ hu.ne'
      linarith only [h]

/-! ## B. The continuous Malkmus model -/

private lemma exact_fit {S B u : ℝ} {I : Set ℝ} (hu : 0 < u)
    (h : 0 < deltaH S B u I ∧ deltaH S B u I ≤ deltaG S B I) :
    deltaG S B I * Real.exp (-meanCoefficient S B u I * u) = deltaH S B u I := by
  have hg := h.1.trans_le h.2
  rw [neg_mul, meanCoefficient, mul_right_comm, one_div, inv_mul_cancel₀ hu.ne', one_mul,
    Real.exp_neg, Real.exp_log (div_pos hg h.1), inv_div, mul_div_cancel₀ _ hg.ne']

variable {n : ℕ} {b : Fin (n + 1) → ℝ} {S B u v : ℝ}

/-- Every finite interval and the last infinite tail have strictly decreasing fitted
coefficient for positive absorber amounts, under the original band and cut conditions. -/
theorem coefficient_strictAnti (hS : 0 < S) (hB : 0 < B)
    (hb : b 0 = 0) (hmono : StrictMono b) (i : Fin (n + 1)) :
    StrictAntiOn (fun t => meanCoefficient S B t (bin b i)) (Ioi 0) := by
  intro u hu v hv huv
  have h₁ := (transmission_preserved hS hB hu hb hmono).1 i
  have h₂ := (transmission_preserved hS hB hv hb hmono).1 i
  have hg := h₁.1.trans_le h₁.2
  have hi : MeasurableSet (bin b i) ∧ bin b i ⊆ Ioi 0 := by
    have h0 (j) := hb.symm.trans_le (hmono.monotone (Fin.zero_le j))
    cases i using Fin.lastCases with
    | last =>
      rw [bin, Fin.lastCases_last]
      exact ⟨measurableSet_Ioi, fun _ hk => (h0 _).trans_lt hk⟩
    | cast j =>
      rw [bin, Fin.lastCases_castSucc]
      exact ⟨measurableSet_Ioc, fun _ hk => (h0 _).trans_lt hk.1⟩
  let μ := volume.restrict (bin b i)
  have hn : 0 ≤ᵐ[μ] density S B :=
    (ae_restrict_mem hi.1).mono fun k hk => (density_pos hS hB (hi.2 hk)).le
  have hf : Integrable (density S B) μ := Integrable.of_integral_ne_zero hg.ne'
  have h := larger_amount (K := fun x => x) (c := meanCoefficient S B u (bin b i))
    hu huv hn hf (Integrable.of_integral_ne_zero h₁.1.ne')
    (Integrable.of_integral_ne_zero h₂.1.ne') (exact_fit hu h₁)
  have hlt : deltaG S B (bin b i) * Real.exp (-meanCoefficient S B u (bin b i) * v) <
      deltaG S B (bin b i) * Real.exp (-meanCoefficient S B v (bin b i) * v) := by
    rw [exact_fit hv h₂]
    refine lt_of_le_of_ne h.1 ?_
    intro he
    have hz : density S B =ᵐ[μ] 0 := by
      filter_upwards [h.2.mp he, μ.ae_ne (meanCoefficient S B u (bin b i))] with k hk hne
      exact hk.resolve_right hne
    exact hg.ne' ((integral_eq_zero_iff_of_nonneg_ae hn hf).mpr hz)
  exact neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ hv).mp
    (Real.exp_lt_exp.mp ((mul_lt_mul_iff_right₀ hg).mp hlt)))

/-- Transmission evaluated at `v` using the bin coefficients fitted at `u`. -/
noncomputable def frozen (S B : ℝ) (b : Fin (n + 1) → ℝ) (u v : ℝ) : ℝ :=
  ∑ i, deltaG S B (bin b i) * Real.exp (-meanCoefficient S B u (bin b i) * v)

/-- For positive parameters and evaluation amount, strictly increasing cuts starting
at zero make the frozen transmission strictly increasing in the fitting amount. -/
theorem frozen_strictMono (hS : 0 < S) (hB : 0 < B)
    (hb : b 0 = 0) (hmono : StrictMono b) (hv : 0 < v) :
    StrictMonoOn (fun t => frozen S B b t v) (Ioi 0) := by
  intro x hx y hy hxy
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
  intro i _
  have h := (transmission_preserved hS hB hv hb hmono).1 i
  apply mul_lt_mul_of_pos_left _ (h.1.trans_le h.2)
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_right (neg_lt_neg (coefficient_strictAnti hS hB hb hmono i hx hy hxy)) hv

/-- With positive amounts and the production hypotheses, reusing a fitted coefficient
overestimates transmission below its fitting amount and underestimates above it.
Equality of aggregate transmission occurs exactly at the fit. -/
theorem direction (hS : 0 < S) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (hb : b 0 = 0) (hmono : StrictMono b) :
    let T := ∫ k in Ioi (0 : ℝ), density S B k * Real.exp (-k * v)
    (frozen S B b u v < T ↔ u < v) ∧
    (frozen S B b u v = T ↔ u = v) ∧
    (T < frozen S B b u v ↔ v < u) := by
  dsimp only
  have h := frozen_strictMono hS hB hb hmono hv
  have he : frozen S B b v v = _ := (transmission_preserved hS hB hv hb hmono).2
  rw [← he]
  exact ⟨h.lt_iff_lt hu hv, h.eq_iff_eq hu hv, h.lt_iff_lt hv hu⟩

/-! ## C. A two-bin counterexample to reuse in either direction -/

/-- A cut at 0.1, with line parameters 1 and 0.01 and fit at 10.
The reused coefficients give opposite strict errors at 2.5 and 40. -/
theorem two_bin_example :
    let b : Fin (1 + 1) → ℝ := fun i => i.val / (10 : ℝ)
    let T := fun v => ∫ k in Ioi (0 : ℝ), density 1 (1 / 100) k * Real.exp (-k * v)
    T (5 / 2) < frozen 1 (1 / 100) b 10 (5 / 2) ∧
    frozen 1 (1 / 100) b 10 40 < T 40 := by
  intro b T
  have hb : b 0 = 0 := by simp [b]
  have hm : StrictMono b := by
    intro i j h
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (show i.val < j.val from h)) (by norm_num)
  constructor
  · exact (direction (S := 1) (B := 1 / 100) (u := 10) (v := 5 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb hm).2.2.mpr (by norm_num)
  · exact (direction (S := 1) (B := 1 / 100) (u := 10) (v := 40)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb hm).1.mpr (by norm_num)

#print axioms larger_amount
#print axioms coefficient_strictAnti
#print axioms frozen_strictMono
#print axioms direction
#print axioms two_bin_example

end FrozenBand
