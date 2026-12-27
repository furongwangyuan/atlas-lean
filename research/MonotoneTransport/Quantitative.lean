import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A local quantitative companion to the linear order barrier. -/

namespace LatticeVariance

open Finset

/-- The exact excess in the second central moment over two-point interpolation. -/
theorem identity (s : Finset ℤ) (c : ℤ → ℝ) (k : ℤ) (t : ℝ)
    (h₀ : ∑ i ∈ s, c i = 1)
    (h₁ : ∑ i ∈ s, (i : ℝ) * c i = k + t) :
    ∑ i ∈ s, c i * ((i : ℝ) - (k + t)) ^ 2 =
      t * (1 - t) + ∑ i ∈ s, c i * ((i : ℝ) - k) * ((i : ℝ) - k - 1) := by
  have he : ∀ i : ℤ, c i * ((i : ℝ) - (k + t)) ^ 2 =
      ((1 - 2 * t) * ((i : ℝ) * c i) + ((k : ℝ) * (2 * t - 1) + t ^ 2) * c i) +
        c i * ((i : ℝ) - k) * ((i : ℝ) - k - 1) := by
    intro i
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h₀, h₁]
  ring

/-- Mass outside the two grid points bracketing the mean costs at least twice its size. -/
theorem concentration (s : Finset ℤ) (c : ℤ → ℝ) (k : ℤ) (t : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (h₀ : ∑ i ∈ s, c i = 1)
    (h₁ : ∑ i ∈ s, (i : ℝ) * c i = k + t) :
    t * (1 - t) + 2 * ∑ i ∈ s.filter (fun i => i ≠ k ∧ i ≠ k + 1), c i ≤
      ∑ i ∈ s, c i * ((i : ℝ) - (k + t)) ^ 2 := by
  rw [identity s c k t h₀ h₁, sum_filter, mul_sum]
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro i hi
  have h := hc i hi
  by_cases hEq : i = k ∨ i = k + 1
  · rcases hEq with e | e
    · subst i
      simp
    · subst i
      simp
  have hne : i ≠ k ∧ i ≠ k + 1 := not_or.mp hEq
  rw [ite_eq_left hne, mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h
  have d : i - k ≤ -1 ∨ 2 ≤ i - k := by omega
  rcases d with a | b
  · have ha : (i : ℝ) - k ≤ -1 := by exact_mod_cast a
    nlinarith
  · have hb : 2 ≤ (i : ℝ) - k := by exact_mod_cast b
    nlinarith

/-- At half a cell the uniform lower bound on the second moment defect is one quarter. -/
example (s : Finset ℤ) (c : ℤ → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (h₀ : ∑ i ∈ s, c i = 1) (h₁ : ∑ i ∈ s, (i : ℝ) * c i = -1/2) :
    1/4 ≤ ∑ i ∈ s, c i * ((i : ℝ) + 1/2) ^ 2 := by
  have hm : ∑ i ∈ s, (i : ℝ) * c i = ((-1 : ℤ) : ℝ) + 1/2 := by rw [h₁]; norm_num
  have h := concentration s c (-1) (1/2) hc h₀ hm
  have hmass : 0 ≤ ∑ i ∈ s.filter (fun i => i ≠ -1 ∧ i ≠ -1 + 1), c i :=
    sum_nonneg fun i hi => hc i (mem_filter.mp hi).1
  rw [show ((-1 : ℤ) : ℝ) + 1/2 = -(1/2) by norm_num] at h
  simp_rw [sub_neg_eq_add] at h
  refine le_trans ?_ h
  refine le_add_of_le_of_nonneg (by norm_num) ?_
  exact mul_nonneg (by norm_num) hmass


/-- Equality characterizes support on the bracketing pair, allowing zero coefficients. -/
theorem equality_iff (s : Finset ℤ) (c : ℤ → ℝ) (k : ℤ) (t : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (h₀ : ∑ i ∈ s, c i = 1)
    (h₁ : ∑ i ∈ s, (i : ℝ) * c i = k + t) :
    ∑ i ∈ s, c i * ((i : ℝ) - (k + t)) ^ 2 = t * (1 - t) ↔
      ∀ i ∈ s, i ≠ k → i ≠ k + 1 → c i = 0 := by
  constructor
  · intro h
    have hb := concentration s c k t hc h₀ h₁
    rw [h] at hb
    have hn : ∀ i ∈ s.filter (fun i => i ≠ k ∧ i ≠ k + 1), 0 ≤ c i :=
      fun i hi => hc i (mem_filter.mp hi).1
    have hz : ∑ i ∈ s.filter (fun i => i ≠ k ∧ i ≠ k + 1), c i = 0 :=
      le_antisymm (by linarith) (sum_nonneg hn)
    intro i hi ha hb'
    exact (sum_eq_zero_iff_of_nonneg hn).mp hz i (mem_filter.mpr ⟨hi, ha, hb'⟩)
  · intro h
    rw [identity s c k t h₀ h₁, add_eq_left]
    refine sum_eq_zero ?_
    intro i hi
    by_cases ha : i = k
    · simp [ha]
    by_cases hb : i = k + 1
    · simp [hb]
    simp [h i hi ha hb]

/-- Interpolation attains the lower bound for each prescribed offset. -/
theorem realized (k : ℤ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ c : ℤ → ℝ, (∀ i ∈ ({k, k+1} : Finset ℤ), 0 ≤ c i) ∧
      (∑ i ∈ ({k, k+1} : Finset ℤ), c i) = 1 ∧
      (∑ i ∈ ({k, k+1} : Finset ℤ), (i : ℝ) * c i) = k + t ∧
      (∑ i ∈ ({k, k+1} : Finset ℤ), c i * ((i : ℝ) - (k + t)) ^ 2) = t * (1 - t) := by
  refine ⟨fun i => if i = k then 1 - t else t, ?_, ?_, ?_, ?_⟩
  · intro i _
    change 0 ≤ if i = k then 1 - t else t
    split
    · exact sub_nonneg.mpr hu
    · exact ht
  all_goals
    simp [show k ≠ k + 1 by omega, show k + 1 ≠ k by omega]
  all_goals ring

/-- No larger uniform coefficient than two can multiply the mass off the bracketing pair. -/
theorem sharp (B : ℝ)
    (h : ∀ (s : Finset ℤ) (c : ℤ → ℝ), (∀ i ∈ s, 0 ≤ c i) →
      (∑ i ∈ s, c i) = 1 → (∑ i ∈ s, (i : ℝ) * c i) = 1 / 2 →
      1 / 4 + B * ∑ i ∈ s.filter (fun i => i ≠ 0 ∧ i ≠ 1), c i ≤
        ∑ i ∈ s, c i * ((i : ℝ) - 1/2) ^ 2) : B ≤ 2 := by
  have b := h {-1, 2} (fun _ => 1 / 2) (by intros; norm_num) (by norm_num) (by norm_num)
  rw [sum_filter] at b
  norm_num at b
  linarith

#print axioms equality_iff
#print axioms realized
#print axioms sharp

#print axioms identity
#print axioms concentration
end LatticeVariance
