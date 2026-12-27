import Quantitative
import MathlibExt.Analysis.Numerical.GodunovOrderBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sharp undershoot budget for an affine-exact update

For a fixed stencil, negative coefficient mass is exactly the possible
one-step undershoot of data in [0,1]. It also controls how far quadratic
reproduction can improve on nonnegative interpolation.
-/

open Finset MathlibExt.Analysis.Numerical.GodunovOrderBarrier

namespace SignedStencil

noncomputable section

variable {s : Finset ℤ} {c u : ℤ → ℝ} {k i : ℤ} {t Q : ℝ}

/-- Negative mass of a finite coefficient family. -/
def negativeMass (s : Finset ℤ) (c : ℤ → ℝ) : ℝ :=
  ∑ i ∈ s, max (-c i) 0

/-- Squared offset error with signed weights. It can be negative. -/
def defect (s : Finset ℤ) (c : ℤ → ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, c i * ((i : ℝ) - (k + t)) ^ 2

/-- Product of the two signed distances to the bracketing nodes. -/
def gap (k i : ℤ) : ℝ := ((i : ℝ) - k) * ((i : ℝ) - k - 1)

theorem gap_nonneg (k i : ℤ) : 0 ≤ gap k i := by
  unfold gap
  rcases le_or_gt i k with h | h
  · have h₁ : (i : ℝ) ≤ k := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h₁ : (k : ℝ) + 1 ≤ i := by exact_mod_cast (show k+1 ≤ i by omega)
    exact mul_nonneg (by linarith) (by linarith)

/-- A lower bound for every input in the unit interval. -/
theorem undershoot (s : Finset ℤ) (c : ℤ → ℝ) (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1)
    (j : ℤ) : -negativeMass s c ≤ update s c u j := by
  rw [negativeMass, ← sum_neg_distrib, update]
  refine sum_le_sum fun i _ => ?_
  rcases le_total (c i) 0 with h | h
  · rw [max_eq_left (neg_nonneg.mpr h), neg_neg]
    linarith only [mul_le_mul_of_nonpos_left (hu (j+i)).2 h]
  · rw [max_eq_right (neg_nonpos.mpr h), neg_zero]
    exact mul_nonneg h (hu _).1

/-- The lower bound is an exact minimum, even with binary input data. -/
theorem attain (s : Finset ℤ) (c : ℤ → ℝ) (j : ℤ) :
    ∃ u : ℤ → ℝ, (∀ n, u n = 0 ∨ u n = 1) ∧ update s c u j = -negativeMass s c := by
  refine ⟨fun n => if c (n-j) < 0 then 1 else 0, ?_, ?_⟩
  · intro n
    by_cases h : c (n-j) < 0 <;> simp [h]
  · rw [update, negativeMass, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [add_sub_cancel_left]
    split
    · rename_i h
      rw [max_eq_left (neg_nonneg.mpr h.le), neg_neg, mul_one]
    · rename_i h
      rw [max_eq_right (neg_nonpos.mpr (not_lt.mp h)), neg_zero, mul_zero]

/-- Matching upper endpoint for a normalized update. -/
theorem overshoot (h₀ : ∑ i ∈ s, c i = 1) (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1)
    (j : ℤ) : update s c u j ≤ 1 + negativeMass s c := by
  have hy : ∀ n, 1 - u n ∈ Set.Icc (0 : ℝ) 1 :=
    fun n => ⟨sub_nonneg.mpr (hu n).2, sub_le_self _ (hu n).1⟩
  have hl := undershoot s c (u := fun n => 1 - u n) hy j
  unfold update at hl ⊢
  simp only [mul_sub, mul_one, sum_sub_distrib, h₀] at hl
  linarith only [hl]

/-- If all gap factors are at most Q, negative weights can cancel at most
Q times their total magnitude from the unavoidable positive defect. -/
theorem tradeoff (h₀ : ∑ i ∈ s, c i = 1)
    (h₁ : ∑ i ∈ s, (i : ℝ) * c i = k + t)
    (hQ : ∀ i ∈ s, gap k i ≤ Q) :
    t * (1 - t) ≤ defect s c k t + Q * negativeMass s c := by
  rw [defect, LatticeVariance.identity s c k t h₀ h₁, negativeMass, mul_sum,
    add_assoc, ← sum_add_distrib]
  refine le_add_of_nonneg_right (sum_nonneg ?_)
  intro i hi
  have h := mul_le_mul_of_nonneg_right (hQ i hi) (le_max_right (-c i) 0)
  have hh := mul_nonneg (gap_nonneg k i)
    (show 0 ≤ c i + max (-c i) 0 by linarith only [le_max_left (-c i) 0])
  unfold gap at h hh
  linarith only [h, hh]

/-- Connect the pointwise quadratic reproduction predicate in the ATLAS
module to a vanishing second central moment. -/
theorem zero_defect (hq : ReproducesQuadratics s c (-(k + t))) :
    defect s c k t = 0 := by
  have h := hq 0 0 1 (-(k+t)) 1
  have he (i : ℤ) : (i : ℝ) - (k+t) = -(k+t) + (i : ℝ) := by ring
  unfold defect
  simp_rw [he]
  simpa using h

/-- Any exact quadratic update risks at least this much overshoot or undershoot. -/
theorem necessary (hq : ReproducesQuadratics s c (-(k + t)))
    (hQ : ∀ i ∈ s, gap k i ≤ Q) (hp : 0 < Q) :
    t * (1 - t) / Q ≤ negativeMass s c := by
  obtain ⟨h₀, h₁, _⟩ := (reproducesQuadratics_iff_moments _ _ _).mp hq
  rw [neg_neg] at h₁
  have h := tradeoff h₀ h₁ hQ
  rwa [zero_defect hq, zero_add, mul_comm Q, ← div_le_iff₀ hp] at h

/-- Two interpolation nodes and a compensating negative weight at j. -/
def weights (k j : ℤ) (t e : ℝ) (i : ℤ) : ℝ :=
  (if i = k then 1 - t - e * ((j : ℝ) - k - 1) else 0) +
  (if i = k+1 then t + e * ((j : ℝ) - k) else 0) -
  (if i = j then e else 0)

variable {j : ℤ} {e : ℝ}

private theorem eval_weights (hk : k ∈ s) (hn : k+1 ∈ s) (hj : j ∈ s) (t e : ℝ)
    (f : ℤ → ℝ) :
    (∑ i ∈ s, f i * weights k j t e i) =
      f k * (1 - t - e * ((j : ℝ) - k - 1)) +
      f (k+1) * (t + e * ((j : ℝ) - k)) - f j * e := by
  simp [weights, mul_sub, mul_add, mul_ite, sum_add_distrib, sum_sub_distrib, hk, hn, hj]

/-- The signed family preserves constants and affine data, and has an
explicit quadratic defect for every compensation level. -/
theorem family_moments (hk : k ∈ s) (hn : k+1 ∈ s) (hj : j ∈ s) (t e : ℝ) :
    (∑ i ∈ s, weights k j t e i) = 1 ∧
    (∑ i ∈ s, (i : ℝ) * weights k j t e i) = k + t ∧
    defect s (weights k j t e) k t = t * (1 - t) - e * gap k j := by
  have hm := eval_weights hk hn hj t e (fun _ => 1)
  simp only [one_mul] at hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    ring
  · rw [eval_weights hk hn hj t e (fun i => (i : ℝ))]
    push_cast
    ring
  · unfold defect gap
    conv_lhs => enter [2, i]; rw [mul_comm]
    rw [eval_weights hk hn hj t e (fun i => ((i : ℝ) - (k + t)) ^ 2)]
    push_cast
    ring

/-- At or below the exactness threshold, both bracketing weights remain
nonnegative. The remote coefficient has the entire negative mass. -/
theorem family_mass (hj : j ∈ s) (hj' : 0 < gap k j) (he : 0 ≤ e)
    (h : e * gap k j ≤ t * (1 - t)) :
    negativeMass s (weights k j t e) = e := by
  have hjk : j ≠ k := by
    rintro rfl
    simp [gap] at hj'
  have hjn : j ≠ k + 1 := by
    rintro rfl
    simp [gap] at hj'
  have h₀ : 0 ≤ 1 - t - e * ((j : ℝ) - k - 1) := by
    have aux : (j : ℝ) - k - 1 ≤ gap k j := by
      unfold gap
      nlinarith [sq_nonneg ((j : ℝ) - k - 1)]
    nlinarith only [h, mul_le_mul_of_nonneg_left aux he, sq_nonneg (1 - t)]
  have h₁ : 0 ≤ t + e * ((j : ℝ) - k) := by
    have aux : -((j : ℝ) - k) ≤ gap k j := by
      unfold gap
      nlinarith [sq_nonneg ((j : ℝ) - k)]
    nlinarith only [h, mul_le_mul_of_nonneg_left aux he, sq_nonneg t]
  rw [negativeMass, sum_eq_single_of_mem j hj]
  · simp [weights, hjk, hjn, max_eq_left he]
  · intro i _ hij
    apply max_eq_right
    apply neg_nonpos.mpr
    simp only [weights, ite_eq_right hij, sub_zero]
    split_ifs <;> linarith only [h₀, h₁]

/-- At the threshold the three-point construction reproduces every quadratic. -/
theorem family_exact (hk : k ∈ s) (hn : k+1 ∈ s) (hj : j ∈ s)
    (h : e * gap k j = t * (1 - t)) :
    ReproducesQuadratics s (weights k j t e) (-(k+t)) := by
  obtain ⟨h₀, h₁, _⟩ := family_moments hk hn hj t e
  apply (reproducesQuadratics_iff_moments _ _ _).mpr
  refine ⟨h₀, by rwa [neg_neg], ?_⟩
  rw [eval_weights hk hn hj t e (fun i => (i : ℝ)^2)]
  push_cast
  unfold gap at h
  linarith only [h]

/-- The minimum negative mass at full second-order reproduction. The stencil
must contain both bracket nodes and a node realizing its positive gap bound. -/
theorem minimum_mass (hk : k ∈ s) (hn : k+1 ∈ s) (hj : j ∈ s)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (hp : 0 < gap k j) (hQ : ∀ i ∈ s, gap k i ≤ gap k j) :
    let r := t * (1 - t) / gap k j
    ReproducesQuadratics s (weights k j t r) (-(k+t)) ∧
    negativeMass s (weights k j t r) = r ∧
    ∀ d, ReproducesQuadratics s d (-(k+t)) → r ≤ negativeMass s d := by
  intro r
  have hr : 0 ≤ r := div_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) hp.le
  have eq : r * gap k j = t * (1 - t) := div_mul_cancel₀ _ hp.ne'
  exact ⟨family_exact hk hn hj eq, family_mass hj hp hr eq.le,
    fun _ hq => necessary hq hQ hp⟩

/-- The sharp absolute error when negative mass is capped at a prescribed
budget. Both endpoints and every intermediate budget are covered. -/
theorem minimum_error (hk : k ∈ s) (hn : k+1 ∈ s) (hj : j ∈ s)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hp : 0 < gap k j)
    (hQ : ∀ i ∈ s, gap k i ≤ gap k j) {B : ℝ} (hB : 0 ≤ B) :
    let E := max 0 (t * (1 - t) - B * gap k j)
    (∃ d : ℤ → ℝ, (∑ i ∈ s, d i) = 1 ∧ (∑ i ∈ s, (i : ℝ) * d i) = k + t ∧
      negativeMass s d ≤ B ∧ |defect s d k t| = E) ∧
    (∀ d : ℤ → ℝ, (∑ i ∈ s, d i) = 1 → (∑ i ∈ s, (i : ℝ) * d i) = k + t →
      negativeMass s d ≤ B → E ≤ |defect s d k t|) := by
  intro E
  constructor
  · let r := t * (1 - t) / gap k j
    let e := min B r
    have hr : 0 ≤ r := div_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) hp.le
    have he : 0 ≤ e := le_min hB hr
    have hcap : e * gap k j ≤ t * (1 - t) := (le_div_iff₀ hp).mp (min_le_right B r)
    obtain ⟨h₀, h₁, hd⟩ := family_moments hk hn hj t e
    refine ⟨weights k j t e, h₀, h₁, ?_, ?_⟩
    · rw [family_mass hj hp he hcap]
      exact min_le_left B r
    · rw [hd, abs_of_nonneg (sub_nonneg.mpr hcap)]
      change t * (1 - t) - min B r * gap k j = max 0 _
      rcases le_total B r with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr ((le_div_iff₀ hp).mp h))]
      · have eq : r * gap k j = t * (1 - t) := div_mul_cancel₀ _ hp.ne'
        rw [min_eq_right h, eq, sub_self, max_eq_left (sub_nonpos.mpr ((div_le_iff₀ hp).mp h))]
  · intro d h₀ h₁ hm
    apply max_le (abs_nonneg _)
    have hx := tradeoff h₀ h₁ hQ
    exact le_trans (by linarith only [hx, mul_le_mul_of_nonneg_right hm hp.le])
      (le_abs_self (defect s d k t))

#print axioms minimum_error
#print axioms gap_nonneg
#print axioms undershoot
#print axioms attain
#print axioms overshoot
#print axioms tradeoff
#print axioms zero_defect
#print axioms necessary
#print axioms family_moments
#print axioms family_mass
#print axioms family_exact
#print axioms minimum_mass

end

end SignedStencil
