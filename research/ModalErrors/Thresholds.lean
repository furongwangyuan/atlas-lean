import Tail
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Minimal odd-mode counts for normalized inverse-square tails

Two adjacent tests suffice by strict monotonicity. The general certificate
uses only rational inequalities, independent of the size of the partial sum.
-/

open Real

namespace OddTail

private lemma lower {m : ℕ} (hm : 0 < m) :
    3 * (m : ℝ) / (12 * (m : ℝ)^2 + 1) < tail m := by
  have ha : approx 1 m < tail m := (enclosure 0 hm).1
  apply lt_of_eq_of_lt _ ha
  change _ = (2*(2*(((0 : ℕ) : ℝ)+1)+1)*m*2 + (((0 : ℕ) : ℝ)+1)^4*0) /
    (4*(2*(2*(((0 : ℕ) : ℝ)+1)+1)*m*(2*m) + (((0 : ℕ) : ℝ)+1)^4*1))
  norm_num
  field_simp
  ring

private lemma upper {m : ℕ} (hm : 0 < m) :
    tail m < 1 / (4 * (m : ℝ)) :=
  (enclosure 0 hm).2.trans_le (approx_bounds 0 (by exact_mod_cast hm : 0 < (m : ℝ))).2

private lemma adjacent {k : ℕ} {t a b : ℝ} (ht : 0 < t)
    (ha : a < tail k) (hb : tail (k+1) < b)
    (hl : t * 3.14159265358979323847 ^ 2 < 8 * a)
    (hu : 8 * b < t * 3.14159265358979323846 ^ 2) (m : ℕ) :
    (8/π^2 * tail m < t ↔ k+1 ≤ m) ∧
    (8/π^2 * tail m ≤ t ↔ k+1 ≤ m) := by
  have hanti : Antitone (fun n => 8/π^2 * tail n) := by
    intro i j h
    exact mul_le_mul_of_nonneg_left (tail_strictAnti.antitone h) (by positivity)
  rcases lt_or_ge k m with hk | hk
  · have h : 8/π^2 * tail (k+1) < t := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact ((mul_lt_mul_of_pos_left hb (by norm_num : (0:ℝ) < 8)).trans hu).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2) ht.le)
    have hp : 8/π^2 * tail m < t := (hanti (show k+1 ≤ m from hk)).trans_lt h
    exact ⟨iff_of_true hp hk, iff_of_true hp.le hk⟩
  · have h : t < 8/π^2 * tail k := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 2)
        ht.le).trans_lt hl).trans (mul_lt_mul_of_pos_left ha (by norm_num))
    have hp : t < 8/π^2 * tail m := h.trans_le (hanti hk)
    exact ⟨iff_of_false hp.not_gt (not_lt.mpr hk), iff_of_false hp.not_ge (not_lt.mpr hk)⟩

/-- Rational tests for a proposed positive predecessor k. The lower test
uses order one at k and the upper test uses order zero at k+1. -/
theorem cutoff_certificate {k : ℕ} {t : ℝ} (hk : 0 < k) (ht : 0 < t)
    (hl : t * 3.14159265358979323847 ^ 2 < 8 * (3 * (k : ℝ) / (12 * (k : ℝ)^2 + 1)))
    (hu : 8 * (1 / (4 * ((k : ℝ)+1))) < t * 3.14159265358979323846 ^ 2) (m : ℕ) :
    (8/π^2 * tail m < t ↔ k+1 ≤ m) ∧
    (8/π^2 * tail m ≤ t ↔ k+1 ≤ m) := by
  have hb := upper (Nat.succ_pos k)
  rw [Nat.cast_succ] at hb
  exact adjacent ht (lower hk) hb hl hu m

theorem cutoff_tenth (m : ℕ) :
    (8/π^2 * tail m < 1/10 ↔ 2 ≤ m) ∧
    (8/π^2 * tail m ≤ 1/10 ↔ 2 ≤ m) := by
  have hb := sub_pos.mp (expansion_error (show 0 < 2 by decide)).1
  exact adjacent (k := 1) (t := 1/10) (by norm_num) (lower (by decide)) hb
    (by norm_num) (by norm_num [expansion]) m

theorem cutoff_twentieth (m : ℕ) :
    (8/π^2 * tail m < 1/20 ↔ 5 ≤ m) ∧
    (8/π^2 * tail m ≤ 1/20 ↔ 5 ≤ m) := by
  exact cutoff_certificate (k := 4) (t := 1/20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) m

theorem cutoff_percent (m : ℕ) :
    (8/π^2 * tail m < 1/100 ↔ 21 ≤ m) ∧
    (8/π^2 * tail m ≤ 1/100 ↔ 21 ≤ m) := by
  exact cutoff_certificate (k := 20) (t := 1/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) m

theorem cutoff_per_mille (m : ℕ) :
    (8/π^2 * tail m < 1/1000 ↔ 203 ≤ m) ∧
    (8/π^2 * tail m ≤ 1/1000 ↔ 203 ≤ m) := by
  exact cutoff_certificate (k := 202) (t := 1/1000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) m

theorem cutoff_basis_point (m : ℕ) :
    (8/π^2 * tail m < 1/10000 ↔ 2027 ≤ m) ∧
    (8/π^2 * tail m ≤ 1/10000 ↔ 2027 ≤ m) := by
  exact cutoff_certificate (k := 2026) (t := 1/10000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) m

theorem cutoff_millionth (m : ℕ) :
    (8/π^2 * tail m < 1/1000000 ↔ 202643 ≤ m) ∧
    (8/π^2 * tail m ≤ 1/1000000 ↔ 202643 ≤ m) := by
  exact cutoff_certificate (k := 202642) (t := 1/1000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) m

theorem cutoff_billionth (m : ℕ) :
    (8/π^2 * tail m < 1/1000000000 ↔ 202642368 ≤ m) ∧
    (8/π^2 * tail m ≤ 1/1000000000 ↔ 202642368 ≤ m) := by
  exact cutoff_certificate (k := 202642367) (t := 1/1000000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) m

theorem cutoff_trillionth (m : ℕ) :
    (8/π^2 * tail m < 1/1000000000000 ↔ 202642367285 ≤ m) ∧
    (8/π^2 * tail m ≤ 1/1000000000000 ↔ 202642367285 ≤ m) := by
  exact cutoff_certificate (k := 202642367284) (t := 1/1000000000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) m

/-- A normalized derivative norm has the square root of the relative energy loss. -/
theorem cutoff_norm_percent (m : ℕ) :
    (√(8/π^2 * tail m) < 1/100 ↔ 2027 ≤ m) ∧
    (√(8/π^2 * tail m) ≤ 1/100 ↔ 2027 ≤ m) := by
  have ht : 0 ≤ tail m := tsum_nonneg fun j => (term_pos (j+m)).le
  have hp : (0 : ℝ) ≤ 1/100 := by norm_num
  rw [Real.sqrt_lt (by positivity) hp, Real.sqrt_le_iff, and_iff_right hp,
    show ((1:ℝ)/100)^2 = 1/10000 by norm_num]
  exact cutoff_basis_point m

end OddTail

#print axioms OddTail.cutoff_certificate
#print axioms OddTail.cutoff_tenth
#print axioms OddTail.cutoff_twentieth
#print axioms OddTail.cutoff_percent
#print axioms OddTail.cutoff_per_mille
#print axioms OddTail.cutoff_basis_point
#print axioms OddTail.cutoff_millionth
#print axioms OddTail.cutoff_billionth
#print axioms OddTail.cutoff_trillionth
#print axioms OddTail.cutoff_norm_percent
