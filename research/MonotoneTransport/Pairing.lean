import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal cost for consecutive even and odd degrees on paired nodes

Pair the points -r and 1+r, with r nonnegative. The map q(x)=x(x-1)
collapses each pair. Any rule exact through degree 2m yields an exact
degree m rule on q. Every degree m rule on q lifts to one exact through
degree 2m+1, with unchanged sum of absolute weights.
-/

open Finset

namespace PairedTransport

noncomputable section

variable {ι : Type*} {s : Finset ι} {r a b w : ι → ℝ} {t B : ℝ} {m N : ℕ}

/-- A quadratic taking equal values on each pair. -/
def q (x : ℝ) : ℝ := x * (x - 1)

/-- Evaluate the monomial xⁿ q(x)ᵏ. -/
def term (x : ℝ) (n k : ℕ) : ℝ := x ^ n * q x ^ k

/-- Paired weighted evaluation. The left and right weights at a radius
are independent until the lifting formula is imposed. -/
def moment (s : Finset ι) (r a b : ι → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ s, (a i * term (-(r i)) n k + b i * term (1+r i) n k)

/-- Exactness at t for the usual monomial basis. -/
def Exact (s : Finset ι) (r a b : ι → ℝ) (t : ℝ) (N : ℕ) : Prop :=
  ∀ n ≤ N, moment s r a b n 0 = term t n 0

/-- Exactness on the collapsed nodes, with target q(t). -/
def Reduced (s : Finset ι) (r w : ι → ℝ) (t : ℝ) (m : ℕ) : Prop :=
  ∀ k ≤ m, (∑ i ∈ s, w i * q (-(r i)) ^ k) = q t ^ k

theorem term_step (x : ℝ) (n k : ℕ) :
    term x (n+2) k = term x (n+1) k + term x n (k+1) := by
  unfold term
  rw [pow_succ x (n+1), pow_succ x n, pow_succ (q x) k]
  unfold q
  ring

theorem moment_step (s : Finset ι) (r a b : ι → ℝ) (n k : ℕ) :
    moment s r a b (n+2) k =
      moment s r a b (n+1) k + moment s r a b n (k+1) := by
  unfold moment
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [term_step, term_step]
  ring

/-- The ordinary moment conditions imply every mixed moment within the degree. -/
theorem mixed (h : Exact s r a b t N) (n k : ℕ) (hd : n + 2*k ≤ N) :
    moment s r a b n k = term t n k := by
  induction k generalizing n with
  | zero => exact h n (by omega)
  | succ k ih =>
    have h₂ := ih (n+2) (by omega)
    have h₁ := ih (n+1) (by omega)
    rw [moment_step, term_step, h₁] at h₂
    exact add_left_cancel h₂

private theorem same (x : ℝ) : q (1+x) = q (-x) := by
  unfold q
  ring

private theorem zero_row (s : Finset ι) (r a b : ι → ℝ) (k : ℕ) :
    moment s r a b 0 k = ∑ i ∈ s, (a i + b i) * q (-(r i)) ^ k := by
  unfold moment
  refine sum_congr rfl fun i _ => ?_
  simp only [term, same, pow_zero, one_mul, add_mul]

/-- Combining the two coefficients at each radius preserves all powers of q
up to half the original degree. -/
theorem compress (h : Exact s r a b t N) (hd : 2*m ≤ N) :
    Reduced s r (fun i => a i + b i) t m := by
  intro k hk
  have e := mixed h 0 k (by omega)
  rw [zero_row] at e
  simpa only [term, pow_zero, one_mul] using e

/-- Within-pair interpolation fractions for the point t. -/
def left (r : ι → ℝ) (t : ℝ) (i : ι) : ℝ := (1+r i-t)/(1+2*r i)
def right (r : ι → ℝ) (t : ℝ) (i : ι) : ℝ := (t+r i)/(1+2*r i)

theorem row (r : ι → ℝ) (t : ℝ) (i : ι) (h : 0 ≤ r i) :
    left r t i + right r t i = 1 ∧
    left r t i * (-(r i)) + right r t i * (1+r i) = t := by
  have hp : 0 < 1+2*r i := by positivity
  unfold left right
  constructor <;> field_simp <;> ring

private theorem restore (h : Reduced s r w t m) (hr : ∀ i ∈ s, 0 ≤ r i)
    (n k : ℕ) (hd : n + 2*k ≤ 2*m+1) :
    moment s r (fun i => w i * left r t i) (fun i => w i * right r t i) n k =
    term t n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    match n with
    | 0 =>
      rw [zero_row]
      simp only [term, pow_zero, one_mul]
      refine Eq.trans ?_ (h k (by omega))
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_add, (row r t i (hr i hi)).1, mul_one]
    | 1 =>
      have hh := h k (by omega)
      simp only [term, pow_one, moment, same]
      rw [← hh, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have e := (row r t i (hr i hi)).2
      calc
        _ = (left r t i * (-(r i)) + right r t i * (1+r i)) *
            (w i * q (-(r i)) ^ k) := by ring
        _ = _ := by rw [e]
    | j + 2 =>
      rw [moment_step, term_step, ih (j+1) (by omega) k (by omega),
        ih j (by omega) (k+1) (by omega)]

/-- Splitting every coefficient over its two nodes restores an extra degree. -/
theorem lift_rule (h : Reduced s r w t m) (hr : ∀ i ∈ s, 0 ≤ r i) :
    Exact s r (fun i => w i * left r t i) (fun i => w i * right r t i) t (2*m+1) := by
  intro n hn
  exact restore h hr n 0 (by omega)

/-- The two interpolation fractions are nonnegative, so lifting preserves
the sum of absolute coefficients exactly. -/
theorem cost (s : Finset ι) (w : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∑ i ∈ s, (|w i * left r t i| + |w i * right r t i|)) =
    ∑ i ∈ s, |w i| := by
  refine sum_congr rfl fun i hi => ?_
  have h := hr i hi
  have hl : 0 ≤ left r t i := div_nonneg (by linarith) (by positivity)
  have hp : 0 ≤ right r t i := div_nonneg (by positivity) (by positivity)
  rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hp, ← mul_add,
    (row r t i h).1, mul_one]

/-- For a fixed budget, the same reduced problem decides feasibility at
degrees 2m and 2m+1. The statement also covers budgets too small to attain. -/
theorem paired_iff (hr : ∀ i ∈ s, 0 ≤ r i) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h₁ : 2*m ≤ N) (h₂ : N ≤ 2*m+1) :
    (∃ a b : ι → ℝ, Exact s r a b t N ∧
      (∑ i ∈ s, (|a i| + |b i|)) ≤ B) ↔
    (∃ w : ι → ℝ, Reduced s r w t m ∧ (∑ i ∈ s, |w i|) ≤ B) := by
  constructor
  · rintro ⟨a, b, h, hc⟩
    refine ⟨_, compress h h₁, le_trans (sum_le_sum ?_) hc⟩
    exact fun i _ => abs_add_le _ _
  · rintro ⟨w, h, hc⟩
    refine ⟨fun i => w i * left r t i, fun i => w i * right r t i, ?_, ?_⟩
    · exact fun n hn => lift_rule h hr n (hn.trans h₂)
    · rwa [cost s w hr ht hu]

#print axioms term_step
#print axioms moment_step
#print axioms mixed
#print axioms compress
#print axioms row
#print axioms lift_rule
#print axioms cost
#print axioms paired_iff

end

end PairedTransport
