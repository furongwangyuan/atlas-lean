import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational enclosures for the inverse-square tail on positive odd modes

The index m counts retained odd modes. The next mode number is 2m+1.
All series bounds start from a polynomial identity for two adjacent
values of a rational approximant.
-/

open Filter Topology

namespace OddTail

noncomputable section

/-- Contribution of odd mode 2j+1, without the physical constant. -/
def term (j : ℕ) : ℝ := 1 / (2 * (j : ℝ) + 1)^2

/-- The missing modal weight after m odd modes. -/
def tail (m : ℕ) : ℝ := ∑' j : ℕ, term (j+m)

/-- Every term is positive, including mode one. -/
theorem term_pos (j : ℕ) : 0 < term j := by unfold term; positivity

private lemma summable_all : Summable term := by
  apply summable_of_sum_range_le (c := 2) (fun n => (term_pos n).le)
  intro n
  have he : (∑ j ∈ Finset.range n, term j) + 2/((n : ℝ)+1) ≤ 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hs : term n + 2/((n : ℝ)+1+1) ≤ 2/((n : ℝ)+1) := by
        unfold term
        have hn : 0 ≤ (n : ℝ) := by positivity
        field_simp
        nlinarith only [hn]
      linarith only [ih, hs]
  exact le_trans (le_add_of_nonneg_right (by positivity)) he

/-- All shifts are summable. -/
theorem summable (m : ℕ) : Summable (fun j => term (j+m)) :=
  (summable_nat_add_iff m).mpr summable_all

/-- Decomposition into the retained partial sum and the missing tail. -/
theorem split (m : ℕ) : (∑ j ∈ Finset.range m, term j) + tail m = tail 0 := by
  simpa only [tail, add_zero] using summable_all.sum_add_tsum_nat_add m

/-- The exact one-mode change. -/
theorem remove_one (m : ℕ) : tail m - tail (m+1) = term m := by
  have h := split (m+1)
  rw [Finset.sum_range_succ] at h
  linarith only [h, split m]

/-- Retaining more odd modes strictly reduces the missing weight. -/
theorem tail_strictAnti : StrictAnti tail := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact sub_pos.mp ((term_pos n).trans_eq (remove_one n).symm)

/-- The omission tends to zero as the number of retained modes tends to infinity. -/
theorem tail_limit : Tendsto tail atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∑ j ∈ Finset.range n, term j) atTop (𝓝 (tail 0)) := by
    simpa only [tail, add_zero] using summable_all.hasSum.tendsto_sum_nat
  have ht := (tendsto_const_nhds (x := tail 0)).sub h
  rw [sub_self] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => by simpa only [sub_eq_iff_eq_add, add_comm] using (split n).symm

/-- Numerator and denominator of successive rational approximants, stored as pairs. -/
private abbrev Col := ℝ × ℝ

private def combine (a b : ℝ) (u v : Col) : Col := (a*u.1+b*v.1, a*u.2+b*v.2)

/-- The current and preceding columns. The second seed represents index minus one. -/
private def table (x : ℝ) : ℕ → Col × Col
  | 0 => ((2, 2*x), (0, 1))
  | n+1 =>
    let k := (n:ℝ)+1
    let prev := table x n
    (combine (2*(2*k+1)*x) (k^4) prev.1 prev.2, prev.1)

/-- Polynomial P of the chosen order. -/
def numerator (n : ℕ) (x : ℝ) := (table x n).1.1

/-- Polynomial Q of the chosen order. -/
def denominator (n : ℕ) (x : ℝ) := (table x n).1.2

/-- Odd orders give lower bounds and even orders give upper bounds. -/
def approx (n : ℕ) (x : ℝ) := numerator n x / (4 * denominator n x)

/-- Signed fourth power of the factorial. -/
def signedFactor (n : ℕ) : ℝ := (-1:ℝ)^n * (n.factorial : ℝ)^4

private lemma factor_next (n : ℕ) :
    signedFactor (n+1) = -((n:ℝ)+1)^4 * signedFactor n := by
  unfold signedFactor
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (-1:ℝ) n]
  ring

private def cross (x : ℝ) (u v : Col) : ℝ :=
  (2*x+1)^2 * (u.1*v.2 - u.2*v.1) - 4*u.2*v.2

private lemma cross_left (x a b : ℝ) (u v w : Col) :
    cross x (combine a b u v) w = a*cross x u w + b*cross x v w := by
  unfold cross combine
  dsimp only
  ring

private lemma cross_right (x a b : ℝ) (u v w : Col) :
    cross x w (combine a b u v) = a*cross x w u + b*cross x w v := by
  unfold cross combine
  dsimp only
  ring

private lemma table_identity (n : ℕ) (x : ℝ) :
    let u := table x n
    let v := table (x+1) n
    let k := (n:ℝ)+1
    let d := signedFactor n
    cross x u.1 v.1 = 4*k^4*d ∧
    cross x u.1 v.2 = 2*((2*x-n)^2 + k^2)*d ∧
    cross x u.2 v.1 = -2*((2*x+n+2)^2 + k^2)*d ∧
    cross x u.2 v.2 = -4*d := by
  induction n with
  | zero =>
    simp only [table, Nat.cast_zero, signedFactor, Nat.factorial_zero, Nat.cast_one, cross]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    simp only [table, cross_left, cross_right, h₁, h₂, h₃, h₄, factor_next, Nat.cast_succ]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The residual after clearing denominators is independent of the cutoff x. -/
theorem residual_polynomial (n : ℕ) (x : ℝ) :
    (2*x+1)^2 *
        (numerator n x * denominator n (x+1) - denominator n x * numerator n (x+1))
      - 4*denominator n x*denominator n (x+1) =
        4 * ((n:ℝ)+1)^4 * signedFactor n :=
  (table_identity n x).1

private lemma determinant_table (n : ℕ) (x : ℝ) :
    let u := table x n
    u.1.1*u.2.2 - u.1.2*u.2.1 = 2*signedFactor n := by
  induction n with
  | zero => norm_num [table, signedFactor]
  | succ n ih =>
    dsimp only at ih
    simp only [table, combine, factor_next]
    linear_combination -((n:ℝ)+1)^4 * ih

/-- The determinant controls the width between two consecutive orders. -/
theorem determinant (n : ℕ) (x : ℝ) :
    numerator (n+1) x * denominator n x - denominator (n+1) x * numerator n x =
      2*signedFactor (n+1) :=
  determinant_table (n+1) x

private def Good (x : ℝ) (u : Col) : Prop :=
  0 ≤ u.1 ∧ 0 < u.2 ∧ x*u.1 ≤ u.2

private lemma combine_good {x a b : ℝ} {u v : Col} (ha : 0 < a) (hb : 0 ≤ b)
    (hu : Good x u) (hv : Good x v) : Good x (combine a b u v) := by
  refine ⟨add_nonneg (mul_nonneg ha.le hu.1) (mul_nonneg hb hv.1),
    add_pos_of_pos_of_nonneg (mul_pos ha hu.2.1) (mul_nonneg hb hv.2.1.le), ?_⟩
  simp only [combine]
  linarith only [mul_le_mul_of_nonneg_left hu.2.2 ha.le, mul_le_mul_of_nonneg_left hv.2.2 hb]

private lemma good_table (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Good x (table x n).1 ∧ Good x (table x n).2 := by
  induction n with
  | zero =>
    simp only [table, Good]
    exact ⟨⟨by norm_num, by positivity, by linarith⟩,
      by norm_num, by norm_num, by norm_num⟩
  | succ n ih =>
    simp only [table]
    exact ⟨combine_good (by positivity) (by positivity) ih.1 ih.2, ih.1⟩

/-- The recurrence cannot produce a pole at a positive cutoff. -/
theorem denominator_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < denominator n x :=
  (good_table n hx).1.2.1

/-- Every rational approximant lies between zero and the first upper bound. -/
theorem approx_bounds (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ approx n x ∧ approx n x ≤ 1/(4*x) := by
  have hq := denominator_pos n hx
  have hp : 0 ≤ numerator n x := (good_table n hx).1.1
  have hr : x*numerator n x ≤ denominator n x := (good_table n hx).1.2.2
  unfold approx
  exact ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hr])⟩

/-- Exact one-step remainder, with a sign that depends only on the order. -/
theorem residual (n : ℕ) {x : ℝ} (hx : 0 < x) :
    approx n x - approx n (x+1) - 1/(2*x+1)^2 =
      ((n:ℝ)+1)^4 * signedFactor n /
        ((2*x+1)^2 * denominator n x * denominator n (x+1)) := by
  have hq := denominator_pos n hx
  have hq' := denominator_pos n (show 0 < x+1 by positivity)
  unfold approx
  field_simp
  linear_combination residual_polynomial n x

/-- Consecutive approximants differ by a single signed fraction. -/
theorem difference (n : ℕ) {x : ℝ} (hx : 0 < x) :
    approx (n+1) x - approx n x =
      signedFactor (n+1) / (2 * denominator (n+1) x * denominator n x) := by
  have hq := denominator_pos n hx
  have hq' := denominator_pos (n+1) hx
  unfold approx
  field_simp
  linarith only [determinant n x]

private def err (n m : ℕ) : ℝ :=
  (-1:ℝ)^n * (approx n ((m:ℝ)+1) - tail (m+1))

private lemma err_decreases (n : ℕ) : StrictAnti (err n) := by
  apply strictAnti_nat_of_succ_lt
  intro m
  have hx : 0 < (m:ℝ)+1 := by positivity
  have hq := denominator_pos n hx
  have hq' := denominator_pos n (show 0 < (m:ℝ)+1+1 by positivity)
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  let x := (m:ℝ)+1
  have hid : err n m - err n (m+1) =
      (-1:ℝ)^n * (approx n x - approx n (x+1) - (tail (m+1) - tail (m+1+1))) := by
    unfold err x
    rw [Nat.cast_succ]
    ring
  apply sub_pos.mp
  rw [hid, remove_one, term, Nat.cast_succ]
  unfold x
  rw [residual n hx, signedFactor, ← mul_div_assoc]
  have hs : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  rw [show (-1:ℝ)^n * (((n:ℝ)+1)^4 * ((-1:ℝ)^n * (n.factorial:ℝ)^4)) =
    ((n:ℝ)+1)^4 * (n.factorial:ℝ)^4 by
      linear_combination ((n:ℝ)+1)^4 * (n.factorial:ℝ)^4 * hs]
  positivity

private lemma err_limit (n : ℕ) : Tendsto (err n) atTop (𝓝 0) := by
  have hu : Tendsto (fun m : ℕ => approx n ((m:ℝ)+1)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact fun m => (approx_bounds n (show 0 < (m:ℝ)+1 by positivity)).1
    · intro m
      have hm : 0 < (m:ℝ)+1 := by positivity
      exact (approx_bounds n hm).2.trans (one_div_le_one_div_of_le hm (by linarith only [hm]))
  have ht : Tendsto (fun m => tail (m+1)) atTop (𝓝 0) :=
    tail_limit.comp (tendsto_add_atTop_nat 1)
  unfold err
  simpa only [sub_zero, mul_zero] using (hu.sub ht).const_mul ((-1:ℝ)^n)

/-- Alternating strict enclosures for every positive cutoff and every order. -/
theorem signed_error (n : ℕ) {m : ℕ} (hm : 0 < m) :
    0 < (-1:ℝ)^n * (approx n m - tail m) := by
  cases m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ m =>
    have h := err_decreases n
    have hp : 0 ≤ err n (m+1) := h.antitone.le_of_tendsto (b := m+1) (err_limit n)
    rw [Nat.cast_succ]
    exact hp.trans_lt (h (Nat.lt_succ_self m))

/-- Bounds that require no evaluation of the partial sum or the full series. -/
theorem enclosure (k : ℕ) {m : ℕ} (hm : 0 < m) :
    approx (2*k+1) m < tail m ∧ tail m < approx (2*k) m := by
  have hl := signed_error (2*k+1) hm
  have hu := signed_error (2*k) hm
  rw [pow_succ, pow_mul, neg_one_sq, one_pow] at hl
  rw [pow_mul, neg_one_sq, one_pow] at hu
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- Width of the enclosure of orders 2k and 2k+1. -/
theorem width (k : ℕ) {x : ℝ} (hx : 0 < x) :
    approx (2*k) x - approx (2*k+1) x =
      ((2*k+1).factorial:ℝ)^4 / (2 * denominator (2*k+1) x * denominator (2*k) x) := by
  have he := difference (2*k) hx
  rw [signedFactor, pow_succ (-1:ℝ), pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul,
    neg_div] at he
  linarith only [he]

/-- The first five terms of the large-cutoff expansion. -/
def expansion (x : ℝ) : ℝ :=
  1/(4*x) - 1/(48*x^3) + 7/(960*x^5) - 31/(5376*x^7) + 127/(15360*x^9)

private lemma fourth_upper {x : ℝ} (hx : 0 < x) : approx 4 x < expansion x := by
  have hq := denominator_pos 4 hx
  have he : (expansion x - approx 4 x) * (107520*x^9*4*denominator 4 x) =
      43418760*x + 178812000*x^3 := by
    unfold approx expansion
    field_simp
    norm_num [numerator, denominator, table, combine]
    ring
  rw [← sub_pos]
  apply (mul_lt_mul_iff_left₀ (show 0 < 107520*x^9*4*denominator 4 x by positivity)).mp
  rw [zero_mul, he]
  positivity

private lemma fifth_lower {x : ℝ} (hx : 0 < x) :
    expansion x - 2555/(135168*x^11) < approx 5 x := by
  have hq := denominator_pos 5 hx
  have he : (approx 5 x - (expansion x - 2555/(135168*x^11))) *
      (4730880*x^11*4*denominator 5 x) =
      18108562500 + 436921884000*x^2 + 649248160320*x^4 := by
    unfold approx expansion
    field_simp
    norm_num [numerator, denominator, table, combine]
    ring
  rw [← sub_pos]
  apply (mul_lt_mul_iff_left₀ (show 0 < 4730880*x^11*4*denominator 5 x by positivity)).mp
  rw [zero_mul, he]
  positivity

/-- The fifth-order pair strengthens the expansion with an explicit signed remainder. -/
theorem expansion_error {m : ℕ} (hm : 0 < m) :
    0 < expansion m - tail m ∧ expansion m - tail m < 2555/(135168*(m:ℝ)^11) := by
  have hx : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨hl, hu⟩ := enclosure 2 hm
  have h₁ : tail m < expansion m := hu.trans (fourth_upper hx)
  have h₂ : expansion m - 2555/(135168*(m:ℝ)^11) < tail m := (fifth_lower hx).trans hl
  exact ⟨sub_pos.mpr h₁, by linarith only [h₂]⟩

end

end OddTail

#print axioms OddTail.term_pos
#print axioms OddTail.summable
#print axioms OddTail.split
#print axioms OddTail.remove_one
#print axioms OddTail.tail_strictAnti
#print axioms OddTail.tail_limit
#print axioms OddTail.residual_polynomial
#print axioms OddTail.determinant
#print axioms OddTail.denominator_pos
#print axioms OddTail.approx_bounds
#print axioms OddTail.residual
#print axioms OddTail.difference
#print axioms OddTail.signed_error
#print axioms OddTail.enclosure
#print axioms OddTail.width
#print axioms OddTail.expansion_error
