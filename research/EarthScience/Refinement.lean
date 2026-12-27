import FrozenBand
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Refinement of a fitted band

Refit any finite group of positive-mass bins at one positive amount.
The coarse model averages their exponential transmissions before refitting.
-/

open MeasureTheory Filter Set
open PhyslibExt.EarthScience.Malkmus

namespace FrozenBand

variable {u v c : ℝ} {ι : Type*} [Fintype ι]

/-! ## A. An arbitrary weighted split -/

private lemma fitted {g h : ℝ} (hu : 0 < u) (hg : 0 < g) (hh : 0 < h) :
    g * Real.exp (-(1 / u * Real.log (g / h)) * u) = h := by
  rw [neg_mul, mul_right_comm, one_div, inv_mul_cancel₀ hu.ne', one_mul,
    Real.exp_neg, Real.exp_log (div_pos hg hh), inv_div, mul_div_cancel₀ _ hg.ne']

private lemma weighted_larger {w k : ι → ℝ} (hw : ∀ i, 0 < w i) (hu : 0 < u) (huv : u < v)
    (hf : (∑ i, w i) * Real.exp (-c * u) = ∑ i, w i * Real.exp (-k i * u)) :
    (∑ i, w i) * Real.exp (-c * v) ≤ (∑ i, w i * Real.exp (-k i * v)) ∧
    ((∑ i, w i) * Real.exp (-c * v) = (∑ i, w i * Real.exp (-k i * v)) ↔ ∀ i, k i = c) := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hn : 0 ≤ᵐ[Measure.count] w := ae_of_all _ fun i => (hw i).le
  have h := larger_amount (K := k) (c := c) hu huv hn .of_finite .of_finite .of_finite
    (by simpa only [integral_count] using hf)
  have hne (i) : w i ≠ 0 := (hw i).ne'
  simpa only [integral_count, Measure.ae_count_iff, hne, false_or] using h

/-- A positive-weight split preserving the fit at `u > 0` raises transmission above
that amount and lowers it below. At positive `v` equality requires either the fitting
amount or every child coefficient to equal the parent coefficient. -/
theorem weighted_split [Nonempty ι] {w k : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hu : 0 < u) (hv : 0 < v)
    (hf : (∑ i, w i) * Real.exp (-c * u) = ∑ i, w i * Real.exp (-k i * u)) :
    let coarse := (∑ i, w i) * Real.exp (-c * v)
    let fine := ∑ i, w i * Real.exp (-k i * v)
    (u < v → coarse ≤ fine) ∧ (v < u → fine ≤ coarse) ∧
      (coarse = fine ↔ u = v ∨ ∀ i, k i = c) := by
  dsimp only
  refine ⟨fun h => (weighted_larger hw hu h hf).1, ?_, ?_⟩
  · intro hvu
    have hg : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    have hh : 0 < ∑ i, w i * Real.exp (-k i * v) :=
      Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) Finset.univ_nonempty
    have hd := fitted hv hg hh
    have h := (weighted_larger (k := k) hw hv hvu hd).1
    rw [← hf] at h
    have hn := (mul_le_mul_iff_left₀ hu).mp
      (Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hg).mp h))
    rw [← hd]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hn hv.le)) hg.le
  · constructor
    · intro h
      rcases lt_trichotomy u v with hlt | he | hgt
      · exact Or.inr ((weighted_larger hw hu hlt hf).2.mp h)
      · exact Or.inl he
      · exact Or.inr ((weighted_larger hw hv hgt h).2.mp hf)
    · rintro (rfl | he)
      · exact hf
      · simp only [he, Finset.sum_mul]

/-! ## B. Separation of the continuous bins -/

variable {n : ℕ} {b : Fin (n + 1) → ℝ} {S B : ℝ}

private lemma bounds (hm : StrictMono b) (i : Fin (n + 1)) :
    MeasurableSet (bin b i) ∧
    ∀ x ∈ bin b i, b i < x ∧ ∀ j, i < j → x ≤ b j := by
  cases i using Fin.lastCases with
  | last =>
    rw [bin, Fin.lastCases_last]
    exact ⟨measurableSet_Ioi, fun _ h => ⟨h, fun j hj => (Fin.le_last j).not_gt hj |>.elim⟩⟩
  | cast i =>
    rw [bin, Fin.lastCases_castSucc]
    exact ⟨measurableSet_Ioc, fun _ h => ⟨h.1, fun j hj =>
      h.2.trans (hm.monotone (Fin.castSucc_lt_iff_succ_le.mp hj))⟩⟩

/-- For positive band parameters and fitting amount, strict cuts starting at zero
give strictly increasing fitted coefficients, including the unbounded final bin. -/
theorem coefficient_order (hS : 0 < S) (hB : 0 < B) (hu : 0 < u)
    (hb : b 0 = 0) (hm : StrictMono b) :
    StrictMono (fun i => meanCoefficient S B u (bin b i)) := by
  have hp := (transmission_preserved hS hB hu hb hm).1
  have hg (i) := (hp i).1.trans_le (hp i).2
  have hi (i) : IntegrableOn (density S B) (bin b i) :=
    Integrable.of_integral_ne_zero (hg i).ne'
  have ht (i) : IntegrableOn (fun k => density S B k * Real.exp (-k * u)) (bin b i) :=
    Integrable.of_integral_ne_zero (hp i).1.ne'
  have hn (i k) (hk : k ∈ bin b i) : 0 < density S B k := density_pos hS hB
    ((hb.symm.trans_le (hm.monotone (Fin.zero_le i))).trans_lt ((bounds hm i).2 k hk).1)
  have he (i) : deltaG S B (bin b i) * Real.exp (-meanCoefficient S B u (bin b i) * u)
      = deltaH S B u (bin b i) := fitted hu (hg i) (hp i).1
  intro i j hij
  have hleft : deltaG S B (bin b i) * Real.exp (-b j * u) ≤ deltaH S B u (bin b i) := by
    rw [deltaG, ← integral_mul_const]
    refine setIntegral_mono_on ((hi i).mul_const _) (ht i) (bounds hm i).1 ?_
    intro k hk
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (((bounds hm i).2 k hk).2 j hij)) hu.le)) (hn i k hk).le
  have hright : deltaH S B u (bin b j) < deltaG S B (bin b j) * Real.exp (-b j * u) := by
    let μ := volume.restrict (bin b j)
    have hlt : ∀ᵐ k ∂μ, density S B k * Real.exp (-k * u) <
        density S B k * Real.exp (-b j * u) :=
      (ae_restrict_mem (bounds hm j).1).mono fun k hk =>
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right
          (neg_lt_neg ((bounds hm j).2 k hk).1) hu)) (hn j k hk)
    have hl := hlt.mono fun _ h => h.le
    rw [deltaG, ← integral_mul_const]
    refine lt_of_le_of_ne (integral_mono_ae (ht j) ((hi j).mul_const _) hl) ?_
    intro eq
    have hae := (integral_eq_iff_of_ae_le (ht j) ((hi j).mul_const _) hl).mp eq
    have hz : density S B =ᵐ[μ] 0 := (hlt.and hae).mono fun _ h => (h.1.ne h.2).elim
    exact (hg j).ne' ((integral_congr_ae hz).trans (integral_zero ℝ ℝ (μ := μ)))
  rw [← he i] at hleft
  rw [← he j] at hright
  exact (neg_le_neg_iff.mp ((mul_le_mul_iff_left₀ hu).mp
    (Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ (hg i)).mp hleft)))).trans_lt
      (neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ hu).mp
        (Real.exp_lt_exp.mp ((mul_lt_mul_iff_right₀ (hg j)).mp hright))))

/-! ## C. Merging a selected group, leaving every other term unchanged -/

/-- Replace the chosen contributions with the exact logarithmic fit of their union. -/
noncomputable def merged (S B : ℝ) (b : Fin (n + 1) → ℝ) (pick : ι ↪ Fin (n + 1))
    (u v : ℝ) : ℝ :=
  let I := ⋃ j, bin b (pick j)
  frozen S B b u v - (∑ j, deltaG S B (bin b (pick j)) *
    Real.exp (-meanCoefficient S B u (bin b (pick j)) * v)) +
    deltaG S B I * Real.exp (-meanCoefficient S B u I * v)

/-- For a group of at least two distinct bins and positive amounts, refitting the
parts puts their full band prediction strictly between the merged prediction and the
integrated transmission off the fit. The absolute error improves exactly off the fit. -/
theorem refinement [Nontrivial ι] (hS : 0 < S) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (hb : b 0 = 0) (hm : StrictMono b) (pick : ι ↪ Fin (n + 1)) :
    let T := ∫ k in Ioi (0 : ℝ), density S B k * Real.exp (-k * v)
    let R := frozen S B b u v
    let C := merged S B b pick u v
    (u < v → C < R ∧ R < T) ∧ (v < u → T < R ∧ R < C) ∧
    (u = v → C = R ∧ R = T) ∧ (|R - T| < |C - T| ↔ u ≠ v) := by
  intro T R C
  let s := fun j => bin b (pick j)
  let I := ⋃ j, s j
  let w := fun j => deltaG S B (s j)
  let k := fun j => meanCoefficient S B u (s j)
  let c := meanCoefficient S B u I
  have hp (i) := (transmission_preserved hS hB hu hb hm).1 (pick i)
  have hw (i) : 0 < w i := (hp i).1.trans_le (hp i).2
  have hs (i) := (bounds hm (pick i)).1
  have hd : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    have h {i j} (hij : pick i < pick j) : Disjoint (s i) (s j) := by
      refine disjoint_left.mpr fun x hi hj => ?_
      exact ((bounds hm (pick j)).2 x hj).1.not_ge
        (((bounds hm (pick i)).2 x hi).2 (pick j) hij)
    intro i j hij
    rcases lt_or_gt_of_ne (pick.injective.ne hij) with hij | hji
    · exact h hij
    · exact (h hji).symm
  have hg : deltaG S B I = ∑ i, w i :=
    integral_iUnion_fintype (s := s) hs hd fun i => Integrable.of_integral_ne_zero (hw i).ne'
  have hh : deltaH S B u I = ∑ i, deltaH S B u (s i) :=
    integral_iUnion_fintype (s := s) hs hd fun i => Integrable.of_integral_ne_zero (hp i).1.ne'
  have hfit : (∑ i, w i) * Real.exp (-c * u) = ∑ i, w i * Real.exp (-k i * u) := by
    have hm₁ : 0 < deltaG S B I := by
      rw [hg]
      exact Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    have hm₂ : 0 < deltaH S B u I := by
      rw [hh]
      exact Finset.sum_pos (fun i _ => (hp i).1) Finset.univ_nonempty
    rw [← hg, show deltaG S B I * Real.exp (-c * u) = deltaH S B u I from fitted hu hm₁ hm₂, hh]
    exact Finset.sum_congr rfl fun i _ => (fitted hu (hw i) (hp i).1).symm
  have hsplit := weighted_split hw hu hv hfit
  have hne : ¬ ∀ i, k i = c := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    intro h
    exact hij (pick.injective ((coefficient_order hS hB hu hb hm).injective
      ((h i).trans (h j).symm)))
  let Q := (∑ i, w i) * Real.exp (-c * v)
  let P := ∑ i, w i * Real.exp (-k i * v)
  have hC : C = R - P + Q := by
    change R - P + deltaG S B I * Real.exp (-c * v) =
      R - P + ((∑ i, w i) * Real.exp (-c * v))
    rw [hg]
  have he : Q = P ↔ u = v := hsplit.2.2.trans (or_iff_left hne)
  have h := direction hS hB hu hv hb hm
  have hl (huv : u < v) : C < R ∧ R < T := by
    have hlt : Q < P := lt_of_le_of_ne (hsplit.1 huv) (he.not.mpr huv.ne)
    exact ⟨by linarith only [hC, hlt], h.1.mpr huv⟩
  have hr (hvu : v < u) : T < R ∧ R < C := by
    have hlt : P < Q := lt_of_le_of_ne (hsplit.2.1 hvu) fun heq => hvu.ne' (he.mp heq.symm)
    exact ⟨h.2.2.mpr hvu, by linarith only [hC, hlt]⟩
  have hz (huv : u = v) : C = R ∧ R = T :=
    ⟨by rw [hC, he.mpr huv, sub_add_cancel], h.2.1.mpr huv⟩
  refine ⟨hl, hr, hz, ?_⟩
  constructor
  · intro hlt huv
    exact hlt.ne (congrArg (fun x => |x - T|) (hz huv).1.symm)
  · intro huv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · obtain ⟨a, d⟩ := hl hlt
      rw [abs_of_neg (sub_neg.mpr d), abs_of_neg (sub_neg.mpr (a.trans d))]
      linarith only [a]
    · obtain ⟨a, d⟩ := hr hgt
      rw [abs_of_pos (sub_pos.mpr a), abs_of_pos (sub_pos.mpr (a.trans d))]
      linarith only [d]

#print axioms weighted_split
#print axioms coefficient_order
#print axioms refinement

end FrozenBand
