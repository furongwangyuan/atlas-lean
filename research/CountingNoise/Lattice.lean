import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Which means and variances are possible on the nonnegative integer lattice?

A finite weighted list permits repeated atoms and zero weights. Necessity
comes from consecutive integers. Sufficiency needs at most three atoms.
-/

namespace CountingLattice

noncomputable section

/-- Finite weighted sum of a function of the count. -/
def expect (f : ℕ → ℝ) : List (ℕ × ℝ) → ℝ
  | [] => 0
  | (k,p) :: tail => p * f k + expect f tail

/-- Nonnegative weights with total mass one, mean m and variance v. -/
def Realizes (w : List (ℕ × ℝ)) (m v : ℝ) : Prop :=
  (∀ a ∈ w, 0 ≤ a.2) ∧
  expect (fun _ => 1) w = 1 ∧
  expect (fun k => (k : ℝ)) w = m ∧
  expect (fun k => ((k : ℝ)-m)^2) w = v

/-- Existence of a finite nonnegative integer law. -/
def Feasible (m v : ℝ) : Prop := ∃ w, Realizes w m v

/-- The variance lower bound from the consecutive integers n and n+1. -/
def lower (n : ℕ) (m : ℝ) : ℝ := (m-(n : ℝ))*((n : ℝ)+1-m)

/-- A nonnegative polynomial on the integer lattice. -/
def defect (n k : ℕ) : ℝ := ((k : ℝ)-n)*((k : ℝ)-(n+1))

variable {m v : ℝ} {w : List (ℕ × ℝ)}

private lemma defect_nonneg (n k : ℕ) : 0 ≤ defect n k := by
  unfold defect
  rcases le_or_gt k n with h | h
  · have hc : (k : ℝ) ≤ n := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc) (by linarith only [hc])
  · have hc : (n : ℝ)+1 ≤ k := by exact_mod_cast (show n+1 ≤ k from h)
    exact mul_nonneg (by linarith only [hc]) (sub_nonneg.mpr hc)

private lemma defect_zero (n k : ℕ) : defect n k = 0 ↔ k = n ∨ k = n+1 := by
  rw [defect, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact_mod_cast Iff.rfl

private lemma defect_expect (n : ℕ) (m : ℝ) (w : List (ℕ × ℝ)) :
    expect (defect n) w =
      expect (fun k => ((k : ℝ)-m)^2) w +
      (2*m-2*n-1)*expect (fun k => (k : ℝ)) w +
      ((n : ℝ)*(n+1)-m^2)*expect (fun _ => 1) w := by
  induction w with
  | nil => simp [expect]
  | cons a w ih =>
    obtain ⟨k,p⟩ := a
    simp only [expect, defect] at ih ⊢
    linear_combination ih

private lemma defect_sum (n : ℕ) (hw : ∀ a ∈ w, 0 ≤ a.2) :
    0 ≤ expect (defect n) w ∧
    (expect (defect n) w = 0 ↔ ∀ a ∈ w, 0 < a.2 → a.1 = n ∨ a.1 = n+1) := by
  induction w with
  | nil => simp [expect]
  | cons a w ih =>
    obtain ⟨k,p⟩ := a
    simp only [List.forall_mem_cons] at hw ⊢
    have hp : 0 ≤ p := hw.1
    obtain ⟨hl, he⟩ := ih hw.2
    have hn := mul_nonneg hp (defect_nonneg n k)
    rw [expect]
    refine ⟨add_nonneg hn hl, ?_⟩
    rw [add_eq_zero_iff_of_nonneg hn hl, he, and_congr_left_iff]
    intro _
    change p*defect n k = 0 ↔ 0 < p → k = n ∨ k = n+1
    rw [mul_eq_zero, defect_zero]
    rcases hp.eq_or_lt with h | h
    · simp [← h]
    · simp [h, h.ne']

/-- The variance gap equals the expected lattice polynomial exactly. -/
theorem gap (hw : Realizes w m v) (n : ℕ) :
    v - lower n m = expect (defect n) w := by
  rw [defect_expect n m, hw.2.1, hw.2.2.1, hw.2.2.2, lower]
  ring

theorem bound (hw : Realizes w m v) (n : ℕ) : lower n m ≤ v := by
  rw [← sub_nonneg, gap hw n]
  exact (defect_sum n hw.1).1

/-- Equality permits positive weight only on the two adjacent integers. -/
theorem bound_eq_iff (hw : Realizes w m v) (n : ℕ) :
    v = lower n m ↔ ∀ a ∈ w, 0 < a.2 → a.1 = n ∨ a.1 = n+1 := by
  rw [← sub_eq_zero, gap hw n]
  exact (defect_sum n hw.1).2

/-- The adjacent two-point law, allowing zero mass at an endpoint. -/
def adjacent (n : ℕ) (m : ℝ) : List (ℕ × ℝ) :=
  [(n, (n : ℝ)+1-m), (n+1, m-n)]

theorem adjacent_realizes (n : ℕ) (hl : (n : ℝ) ≤ m) (hr : m ≤ (n : ℝ)+1) :
    Realizes (adjacent n m) m (lower n m) := by
  unfold Realizes adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨sub_nonneg.mpr hr, sub_nonneg.mpr hl⟩
  all_goals
    simp only [expect, Nat.cast_add, Nat.cast_one, lower]
    ring

theorem minimum_attained (hm : 0 ≤ m) : Feasible m (lower ⌊m⌋₊ m) :=
  ⟨_, adjacent_realizes _ (Nat.floor_le hm) (Nat.lt_floor_add_one m).le⟩

theorem lower_maximal (hm : 0 ≤ m) (n : ℕ) : lower n m ≤ lower ⌊m⌋₊ m := by
  obtain ⟨_, hw⟩ := minimum_attained hm
  exact bound hw n

/-- A law on zero and the two integers bracketing the second raw
moment divided by the mean. -/
def threePoint (k : ℕ) (m q : ℝ) : List (ℕ × ℝ) :=
  let a := m*((k : ℝ)+1-q)/k
  let b := m*(q-k)/(k+1)
  [(0, 1-a-b), (k, a), (k+1, b)]

private lemma witness {q : ℝ} {k : ℕ} (hm : 0 < m) (hk : 0 < (k : ℝ))
    (hl : (k : ℝ) ≤ q) (hr : q ≤ (k : ℝ)+1)
    (he : m*q = m^2+v) (hv : lower k m ≤ v) :
    Realizes (threePoint k m q) m v := by
  let a := m*((k : ℝ)+1-q)/k
  let b := m*(q-k)/(k+1)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hr)) hk.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hl)) (by positivity)
  have ea : a*k = m*((k : ℝ)+1-q) := div_mul_cancel₀ _ hk.ne'
  have eb : b*((k : ℝ)+1) = m*(q-k) := div_mul_cancel₀ _ (by positivity)
  have h₁ : a*k+b*((k : ℝ)+1) = m := by linarith only [ea, eb]
  have h₂ : a*(k : ℝ)^2+b*((k : ℝ)+1)^2 = m^2+v := by
    linear_combination (k : ℝ)*ea + ((k : ℝ)+1)*eb + he
  have hc : 0 ≤ 1-a-b := by
    have hd : (1-a-b)*((k : ℝ)*(k+1)) = v-lower k m := by
      unfold lower
      linear_combination h₂ - (2*(k : ℝ)+1)*h₁
    rw [← mul_nonneg_iff_of_pos_right (show 0 < (k : ℝ)*(k+1) by positivity), hd]
    exact sub_nonneg.mpr hv
  change Realizes [(0,1-a-b), (k,a), (k+1,b)] m v
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hc,ha,hb⟩
  · simp only [expect]
    ring
  · simpa only [expect, Nat.cast_zero, Nat.cast_add, Nat.cast_one, mul_zero, add_zero,
      zero_add] using h₁
  · simp only [expect, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    linear_combination h₂ - 2*m*h₁

/-- A constructive witness using at most three distinct nonnegative counts. -/
theorem three_point_realizes (hm : 0 < m) (hv : lower ⌊m⌋₊ m ≤ v) :
    let q := m + v/m
    0 < ⌊q⌋₊ ∧ Realizes (threePoint ⌊q⌋₊ m q) m v := by
  let q := m + v/m
  have he : m*q = m^2+v := by
    unfold q
    field_simp
  have h₀ := (lower_maximal hm.le 0).trans hv
  simp only [lower, Nat.cast_zero] at h₀
  have hq : 1 ≤ q := by
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith only [he, h₀]
  have hk := Nat.floor_pos.mpr hq
  exact ⟨hk, witness hm (by exact_mod_cast hk) (Nat.floor_le (zero_le_one.trans hq))
    (Nat.lt_floor_add_one q).le he ((lower_maximal hm.le _).trans hv)⟩

/-- Exact feasibility at a positive mean. -/
theorem feasible_iff (hm : 0 < m) : Feasible m v ↔ lower ⌊m⌋₊ m ≤ v := by
  constructor
  · rintro ⟨_, hw⟩
    exact bound hw _
  · intro hv
    exact ⟨_, (three_point_realizes hm hv).2⟩

/-- The criterion in terms of the fractional part of the mean. -/
theorem feasible_iff_fraction (hm : 0 < m) :
    Feasible m v ↔ (m-(⌊m⌋₊ : ℝ))*(1-(m-(⌊m⌋₊ : ℝ))) ≤ v := by
  rw [feasible_iff hm, lower, show (⌊m⌋₊ : ℝ)+1-m = 1-(m-(⌊m⌋₊ : ℝ)) by ring]

/-- Equivalent supporting inequalities in the second factorial moment. -/
theorem feasible_iff_all (hm : 0 < m) :
    Feasible m v ↔ ∀ n : ℕ, 2*(n : ℝ)*m - (n : ℝ)*((n : ℝ)+1) ≤ v-m+m^2 := by
  constructor
  · rintro ⟨_, hw⟩ n
    have h := bound hw n
    unfold lower at h
    linarith only [h]
  · intro h
    rw [feasible_iff hm, lower]
    linarith only [h ⌊m⌋₊]


end

end CountingLattice

#print axioms CountingLattice.gap
#print axioms CountingLattice.bound
#print axioms CountingLattice.bound_eq_iff
#print axioms CountingLattice.adjacent_realizes
#print axioms CountingLattice.minimum_attained
#print axioms CountingLattice.lower_maximal
#print axioms CountingLattice.three_point_realizes
#print axioms CountingLattice.feasible_iff
#print axioms CountingLattice.feasible_iff_fraction
#print axioms CountingLattice.feasible_iff_all
