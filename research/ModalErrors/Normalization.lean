import Tail
import Mathlib.NumberTheory.ZetaValues

/-!
# Total weight of the positive odd modes

In the full inverse-square series the even terms carry one quarter of
the weight. Removing them fixes the constant in the retained-plus-tail
identity for any number of retained odd modes, including zero.
-/

namespace OddTail

open Real

/-- The total missing weight at zero retained modes is the odd part of the Basel sum. -/
theorem normalization : tail 0 = π^2 / 8 := by
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ)^2
  have he : HasSum (fun j => f (2*j)) (π^2 / 6 / 4) := by
    have heq : (fun j => f (2*j)) = fun j : ℕ => (1 / (j : ℝ)^2) / 4 := by
      funext j
      simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow, div_div]
      ring
    rw [heq]
    exact hasSum_zeta_two.div_const 4
  have ho : HasSum (fun j => f (2*j+1)) (tail 0) := by
    simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      term, tail, add_zero] using (summable 0).hasSum
  have hs : π^2 / 6 / 4 + tail 0 = π^2 / 6 :=
    (HasSum.even_add_odd (f := f) he ho).unique hasSum_zeta_two
  linarith only [hs]

/-- Summability with the exact limit of the odd-mode series. -/
theorem hasSum_term : HasSum term (π^2 / 8) := by
  rw [← normalization]
  simpa only [tail, add_zero] using (summable 0).hasSum

/-- Explicit inverse-square sum over the positive odd integers. -/
theorem tsum_odd : (∑' j : ℕ, 1 / (2 * (j : ℝ) + 1)^2) = π^2 / 8 :=
  hasSum_term.tsum_eq

/-- The first m positive odd modes and their exact remainder exhaust the total. -/
theorem partial_add_tail (m : ℕ) :
    (∑ j ∈ Finset.range m, term j) + tail m = π^2 / 8 :=
  (split m).trans normalization

/-- The dimensionless retained and omitted shares sum to one. -/
theorem shares_add_one (m : ℕ) :
    8 / π^2 * (∑ j ∈ Finset.range m, term j) + 8 / π^2 * tail m = 1 := by
  rw [← mul_add, partial_add_tail]
  have hp : 0 < π := pi_pos
  field_simp

/-- Midpoint displacement omitted after m odd modes of a length-two string
with initial peak 1/10. The wavenumber of mode 2j+1 is (2j+1)π/2. -/
theorem scaled_residual (m : ℕ) :
    1 / 10 - (∑ j ∈ Finset.range m, 1 / (5 * ((2 * (j : ℝ) + 1) * π / 2)^2)) =
      4 / (5 * π^2) * tail m := by
  have hp : 0 < π := pi_pos
  have hs (j : ℕ) : 1 / (5 * ((2 * (j : ℝ) + 1) * π / 2)^2) = 4 / (5 * π^2) * term j := by
    have hj : 0 < 2 * (j : ℝ) + 1 := by positivity
    unfold term
    field_simp
    norm_num
  simp_rw [hs]
  rw [← Finset.mul_sum, sub_eq_iff_eq_add, ← mul_add, add_comm, partial_add_tail]
  field_simp
  norm_num

end OddTail

#print axioms OddTail.normalization
#print axioms OddTail.hasSum_term
#print axioms OddTail.tsum_odd
#print axioms OddTail.partial_add_tail
#print axioms OddTail.shares_add_one
#print axioms OddTail.scaled_residual
