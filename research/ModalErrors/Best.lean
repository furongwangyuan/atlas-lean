import Tail

/-!
# Unique optimal support and the exact cost of replacing odd modes

A support is a finite set of indices j, standing for physical mode numbers
2j+1. A replacement removes one index from the initial block of m indices
and adds one index outside the block. The optimal alternative with k
replacements retains the first m-k indices and then the next k after the
original cutoff.
-/

namespace OddTail

open Finset

noncomputable section

variable {m k : ℕ} {s t : Finset ℕ}

/-- The inverse-square weights strictly decrease with the mode index. -/
theorem term_strictAnti : StrictAnti term := by
  intro i j hij
  have h : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have ha : 0 < 2 * (i : ℝ) + 1 := by positivity
  have hb : 2 * (i : ℝ) + 1 < 2 * (j : ℝ) + 1 := by linarith only [h]
  apply one_div_lt_one_div_of_lt (pow_pos ha 2)
  linarith only [mul_pos (sub_pos.mpr hb) (add_pos ha (ha.trans hb))]

private lemma separated (hc : s.card = t.card) (ht : ∀ j ∈ t, j < m)
    (hs : ∀ j ∈ s \ t, m ≤ j) :
    (∑ j ∈ s, term j) ≤ ∑ j ∈ t, term j ∧
      ((∑ j ∈ s, term j) = ∑ j ∈ t, term j ↔ s = t) := by
  by_cases h : s = t
  · subst s
    exact ⟨le_rfl, iff_of_true rfl rfl⟩
  have hn : (t \ s).Nonempty :=
    sdiff_nonempty.mpr fun he => h (eq_of_subset_of_card_le he hc.le).symm
  have he : (s \ t).card = (t \ s).card := card_sdiff_comm hc
  have hlt : (∑ j ∈ s \ t, term j) < ∑ j ∈ t \ s, term j := by
    calc
      _ ≤ ∑ _j ∈ s \ t, term m := sum_le_sum fun j hj => term_strictAnti.antitone (hs j hj)
      _ = ∑ _j ∈ t \ s, term m := by rw [sum_const, sum_const, he]
      _ < _ := sum_lt_sum_of_nonempty hn fun j hj =>
        term_strictAnti (ht j (mem_sdiff.mp hj).1)
  have hstrict : (∑ j ∈ s, term j) < ∑ j ∈ t, term j := by
    rw [← sub_pos, ← sum_sdiff_sub_sum_sdiff]
    exact sub_pos.mpr hlt
  exact ⟨hstrict.le, iff_of_false hstrict.ne h⟩

/-- The first m indices uniquely maximize the weight among all supports of size m. -/
theorem prefix_optimal (hc : s.card = m) :
    (∑ j ∈ s, term j) ≤ ∑ j ∈ range m, term j ∧
      ((∑ j ∈ s, term j) = ∑ j ∈ range m, term j ↔ s = range m) :=
  separated (hc.trans (card_range m).symm) (fun _ hj => mem_range.mp hj)
    (fun _ hj => Nat.le_of_not_lt (fun h => (mem_sdiff.mp hj).2 (mem_range.mpr h)))

/-- Best support when exactly k of the m initial indices are replaced. -/
def replacement (m k : ℕ) : Finset ℕ :=
  range (m-k) ∪ (range (m+k) \ range m)

private lemma block_size (m k : ℕ) : (range (m+k) \ range m).card = k := by
  rw [card_sdiff_of_subset (range_mono (Nat.le_add_right m k)), card_range, card_range]
  omega

private lemma separated_blocks (m k : ℕ) :
    Disjoint (range (m-k)) (range (m+k) \ range m) :=
  disjoint_left.mpr fun _ hj hj' =>
    (mem_sdiff.mp hj').2 (range_mono (Nat.sub_le m k) hj)

/-- For k ≤ m the proposed support has the required size and replacement count. -/
theorem replacement_size (hk : k ≤ m) :
    (replacement m k).card = m ∧ (replacement m k \ range m).card = k := by
  constructor
  · rw [replacement, card_union_of_disjoint (separated_blocks m k), card_range, block_size,
      Nat.sub_add_cancel hk]
  · have h : replacement m k \ range m = range (m+k) \ range m := by
      ext j
      simp only [replacement, mem_sdiff, mem_union, mem_range]
      omega
    rw [h, block_size]

/-- Prescribing the number of replacements still gives a unique optimal support.
The optimal low and high parts are two separate initial blocks. -/
theorem replacement_optimal (hc : s.card = m) (hk : (s \ range m).card = k) :
    (∑ j ∈ s, term j) ≤ ∑ j ∈ replacement m k, term j ∧
      ((∑ j ∈ s, term j) = ∑ j ∈ replacement m k, term j ↔ s = replacement m k) := by
  have hlow : (s ∩ range m).card = m-k := by
    have h := card_sdiff_add_card_inter s (range m)
    omega
  obtain ⟨hl,hl'⟩ := prefix_optimal hlow
  have hhigh : ∀ j ∈ (s \ range m) \ (range (m+k) \ range m), m+k ≤ j := by
    intro j hj
    simp only [mem_sdiff, mem_range] at hj
    omega
  obtain ⟨hu,hu'⟩ := separated (hk.trans (block_size m k).symm)
    (fun _ hj => mem_range.mp (mem_sdiff.mp hj).1) hhigh
  have hs : (∑ j ∈ s, term j) =
      (∑ j ∈ s ∩ range m, term j) + ∑ j ∈ s \ range m, term j := by
    rw [add_comm, ← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have hr : (∑ j ∈ replacement m k, term j) =
      (∑ j ∈ range (m-k), term j) + ∑ j ∈ range (m+k) \ range m, term j :=
    sum_union (separated_blocks m k)
  constructor
  · rw [hs,hr]
    exact add_le_add hl hu
  · constructor
    · intro h
      rw [hs,hr] at h
      have he := hl'.mp (le_antisymm hl (by linarith only [hu,h]))
      have hf := hu'.mp (le_antisymm hu (by linarith only [hl,h]))
      rw [replacement, ← he, ← hf, union_comm, sdiff_union_inter]
    · rintro rfl
      rfl

/-- Smallest possible weight lost by replacing k modes in a support of size m. -/
def penalty (m k : ℕ) : ℝ := tail (m-k) - 2*tail m + tail (m+k)

private lemma replacement_loss (m k : ℕ) :
    (∑ j ∈ range m, term j) - (∑ j ∈ replacement m k, term j) = penalty m k := by
  rw [replacement, sum_union (separated_blocks m k),
    sum_sdiff_eq_sub (range_mono (Nat.le_add_right m k)), penalty]
  linarith only [split (m-k), split m, split (m+k)]

/-- The sharp lower bound on the loss for any prescribed number of replacements,
together with its unique equality case. -/
theorem shortfall (hc : s.card = m) (hk : (s \ range m).card = k) :
    penalty m k ≤ (∑ j ∈ range m, term j) - (∑ j ∈ s, term j) ∧
      ((∑ j ∈ range m, term j) - (∑ j ∈ s, term j) = penalty m k ↔ s = replacement m k) := by
  obtain ⟨hl,he⟩ := replacement_optimal hc hk
  rw [← replacement_loss, sub_right_inj]
  exact ⟨sub_le_sub_left hl _, he⟩

/-- The second difference of tails can be evaluated with only k finite,
strictly positive differences when 0 < k ≤ m. -/
theorem penalty_finite (hk : k ≤ m) :
    penalty m k = ∑ j ∈ range k, (term (m-k+j) - term (m+j)) := by
  have h₁ := split (m-k+k)
  have h₂ := split (m+k)
  rw [sum_range_add, Nat.sub_add_cancel hk] at h₁
  rw [sum_range_add] at h₂
  rw [penalty, sum_sub_distrib]
  linarith only [h₁,h₂,split (m-k),split m]

/-- A cheaper estimate charges every replacement at least the adjacent
weight difference at the cutoff. -/
theorem penalty_linear (hk : k ≤ m) :
    (k : ℝ) * (term (m-1) - term m) ≤ penalty m k := by
  rw [penalty_finite hk]
  calc
    _ = ∑ _j ∈ range k, (term (m-1) - term m) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      exact sub_le_sub (term_strictAnti.antitone (by omega))
        (term_strictAnti.antitone (Nat.le_add_right m j))

/-- Every nonempty replacement has a strictly positive cost. -/
theorem penalty_pos (hp : 0 < k) (hk : k ≤ m) : 0 < penalty m k :=
  (mul_pos (Nat.cast_pos.mpr hp)
    (sub_pos.mpr (term_strictAnti (show m-1 < m by omega)))).trans_le (penalty_linear hk)

/-- The marginal cost of the next replacement exchanges the last remaining
low index for the next high index. -/
theorem penalty_step (hk : k < m) :
    penalty m (k+1) - penalty m k = term (m-k-1) - term (m+k) := by
  have h := remove_one (m-k-1)
  rw [show m-k-1+1 = m-k by omega] at h
  unfold penalty
  rw [show m-(k+1) = m-k-1 by omega, ← Nat.add_assoc]
  linarith only [h, remove_one (m+k)]

/-- The sharp penalty increases strictly through the full replacement count. -/
theorem penalty_increasing {l : ℕ} (hkl : k < l) (hl : l ≤ m) :
    penalty m k < penalty m l := by
  have step (n : ℕ) (h : n < m) : penalty m n < penalty m (n+1) := by
    rw [← sub_pos, penalty_step h, sub_pos]
    exact term_strictAnti (by omega)
  change k+1 ≤ l at hkl
  induction l, hkl using Nat.le_induction with
  | base => exact step k hl
  | succ n _ ih => exact (ih (by omega)).trans (step n hl)

/-- The same best alternative remains unique if the replacement count is only
bounded below. -/
theorem at_least_shortfall (hc : s.card = m) (hk : k ≤ (s \ range m).card) :
    penalty m k ≤ (∑ j ∈ range m, term j) - (∑ j ∈ s, term j) ∧
      ((∑ j ∈ range m, term j) - (∑ j ∈ s, term j) = penalty m k ↔ s = replacement m k) := by
  rcases eq_or_lt_of_le hk with he | hl
  · exact shortfall hc he.symm
  have hn : (s \ range m).card ≤ m := (card_le_card sdiff_subset).trans_eq hc
  have hs := (penalty_increasing hl hn).trans_le (shortfall hc rfl).1
  refine ⟨hs.le, iff_of_false hs.ne' ?_⟩
  intro h
  have hm := (replacement_size (hl.le.trans hn)).2
  rw [← h] at hm
  exact hl.ne hm.symm

/-- A sufficiently small loss certifies that fewer than k original modes
have been replaced, without identifying the retained support. -/
theorem replacement_certificate (hc : s.card = m)
    (hl : (∑ j ∈ range m, term j) - (∑ j ∈ s, term j) < penalty m k) :
    (s \ range m).card < k :=
  lt_of_not_ge fun hn => (not_le.mpr hl) (at_least_shortfall hc hn).1

end

end OddTail

#print axioms OddTail.term_strictAnti
#print axioms OddTail.prefix_optimal
#print axioms OddTail.replacement_size
#print axioms OddTail.replacement_optimal
#print axioms OddTail.shortfall
#print axioms OddTail.penalty_finite
#print axioms OddTail.penalty_linear
#print axioms OddTail.penalty_pos
#print axioms OddTail.penalty_step
#print axioms OddTail.penalty_increasing
#print axioms OddTail.at_least_shortfall
#print axioms OddTail.replacement_certificate
