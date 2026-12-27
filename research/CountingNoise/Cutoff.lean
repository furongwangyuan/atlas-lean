import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp efficiency threshold for nonnegative integer counts

Write t for reciprocal source mean and c for the second factorial moment
divided by the squared mean. Nonnegative variance requires t ≥ 1-c. Each
nonnegative integer supplies an additional parabolic lower bound for c.
We reduce the infinite family of inequalities to one explicit threshold.
-/

namespace CountingCutoff

noncomputable section

/-- Normalized constraint supplied by the integer k. -/
def test (k t : ℝ) : ℝ := 2*k*t - k*(k+1)*t^2

def admissible (c t : ℝ) : Prop :=
  1-c ≤ t ∧ ∀ k : ℕ, test k t ≤ c

/-- The active index n satisfies n ≤ 1/(1-c) ≤ n+1. -/
def active (c n : ℝ) : Prop := 1 ≤ n ∧ n*(1-c) ≤ 1 ∧ 1 ≤ (n+1)*(1-c)

def threshold (c n : ℝ) : ℝ :=
  (n + Real.sqrt (n^2 - n*(n+1)*c)) / (n*(n+1))

variable {n c t x y k : ℝ}

theorem index (hc : 0 ≤ c) (h : c < 1) :
    active c (⌊1 / (1-c)⌋₊ : ℝ) := by
  have hp : 0 < 1-c := sub_pos.mpr h
  have hu : 1 ≤ 1/(1-c) := (one_le_div hp).mpr (by linarith)
  have hl : 1 ≤ ⌊1/(1-c)⌋₊ := Nat.le_floor (by simpa using hu)
  exact ⟨by exact_mod_cast hl, (le_div_iff₀ hp).mp (Nat.floor_le (by positivity)),
    (div_le_iff₀ hp).mp (Nat.lt_floor_add_one _).le⟩

theorem test_ceiling (hk : 0 ≤ k) : test k t ≤ k / (k+1) := by
  rw [le_div_iff₀ (by positivity : 0 < k+1)]
  unfold test
  nlinarith only [mul_nonneg hk (sq_nonneg ((k+1)*t-1))]

theorem high (hc : 1 ≤ c) (ht : 0 < t) : admissible c t := by
  refine ⟨by linarith, fun k => (test_ceiling (Nat.cast_nonneg k)).trans ?_⟩
  exact le_trans ((div_le_one (by positivity : (0:ℝ) < k+1)).mpr (by linarith)) hc

theorem negative (hc : c < 0) : ¬ admissible c t := by
  intro h
  have hh := h.2 0
  simp only [test, Nat.cast_zero, mul_zero, zero_mul, sub_zero] at hh
  exact (not_le_of_gt hc) hh

/-- The upper root lies on the decreasing side of this parabola. -/
theorem root (h : active c n) :
    1 ≤ (n+1)*threshold c n ∧ n*threshold c n ≤ 1 ∧ test n (threshold c n) = c := by
  obtain ⟨hn, h₁, h₂⟩ := h
  have np : 0 < n := by linarith
  have hD : 0 ≤ n^2 - n*(n+1)*c := by nlinarith only [mul_le_mul_of_nonneg_left h₂ np.le]
  let d := Real.sqrt (n^2 - n*(n+1)*c)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = n^2 - n*(n+1)*c := Real.sq_sqrt hD
  have hd1 : d ≤ 1 := by
    nlinarith only [hd2, mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ n+1)]
  have he : threshold c n * (n*(n+1)) = n+d := div_mul_cancel₀ _ (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ np
    nlinarith only [he, hd]
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < n+1)
    nlinarith only [he, hd1]
  unfold test
  apply mul_left_cancel₀ (by positivity : n*(n+1) ≠ 0)
  have he' : (threshold c n * (n*(n+1))-n)^2 = n^2 - n*(n+1)*c := by
    rw [he, add_sub_cancel_left, hd2]
  linarith only [he']

/-- At the cutoff the difference from the continuous variance test factors
into two nonnegative terms. -/
theorem gain (h : active c n) :
    threshold c n - (1-c) =
      (1 - n*threshold c n) * ((n+1)*threshold c n-1) := by
  have e := (root h).2.2
  unfold test at e
  linarith only [e]

theorem dominates (h : active c n) : 1-c ≤ threshold c n := by
  obtain ⟨a,b,_⟩ := root h
  rw [← sub_nonneg, gain h]
  exact mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)

theorem improves (h : active c n) (h₁ : n*(1-c) < 1) (h₂ : 1 < (n+1)*(1-c)) :
    1-c < threshold c n := by
  refine lt_of_le_of_ne (dominates h) ?_
  intro he
  have hs := gain h
  rw [← he, sub_self] at hs
  exact (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)).ne hs

private theorem decreasing (hn : 1 ≤ n) (hx : 1 ≤ (n+1)*x) (h : x < y) :
    test n y < test n x := by
  have h₁ : 0 < n := by linarith
  have h₂ : 0 < (n+1)*(x+y)-2 := by
    nlinarith only [hx, mul_pos (by positivity : 0 < n+1) (sub_pos.mpr h)]
  unfold test
  nlinarith only [mul_pos (mul_pos h₁ (sub_pos.mpr h)) h₂]

/-- Only index n can obstruct a candidate on or above the larger root.
For smaller indices even the parabola's global maximum is harmless. -/
theorem all_indices (h : active c n) (ht : threshold c n ≤ t)
    (hk : 0 ≤ k) (gap : k+1 ≤ n ∨ k = n ∨ n+1 ≤ k) : test k t ≤ c := by
  have hn := h.1
  obtain ⟨hx, _, e⟩ := root h
  have htx := hx.trans (mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ n+1))
  have ht0 : 0 ≤ t := by
    by_contra! hneg
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ n+1) hneg.le
    linarith
  have hmain : test n t ≤ c := by
    rcases ht.eq_or_lt with he | he
    · rw [← he, e]
    exact (decreasing hn hx he).le.trans e.le
  rcases gap with hl | rfl | hr
  · have hc : 0 ≤ 1-c := by
      by_contra! hc
      have hf := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ n+1) hc.le
      linarith [h.2.2]
    refine (test_ceiling hk).trans ((div_le_iff₀ (by positivity : 0 < k+1)).mpr ?_)
    nlinarith only [h.2.1, mul_le_mul_of_nonneg_right hl hc]
  · exact hmain
  apply le_trans _ hmain
  have hp : 0 ≤ (k+n+1)*t-2 := by
    nlinarith only [htx, mul_le_mul_of_nonneg_right hr ht0]
  unfold test
  nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0 ≤ k-n) ht0) hp]

/-- The countable family collapses to a sharp closed ray. -/
theorem sharp {N : ℕ} (h : active c N) :
    admissible c t ↔ threshold c N ≤ t := by
  constructor
  · intro had
    by_contra! hlt
    have hx := h.2.2.trans (mul_le_mul_of_nonneg_left had.1 (by positivity))
    have he := (decreasing h.1 hx hlt).trans_le (had.2 N)
    exact (ne_of_lt he) (root h).2.2
  intro ht
  refine ⟨(dominates h).trans ht, fun i => all_indices h ht (Nat.cast_nonneg i) ?_⟩
  rcases lt_trichotomy i N with hi | hi | hi
  · left
    exact_mod_cast Nat.succ_le_of_lt hi
  · exact Or.inr (Or.inl (by rw [hi]))
  right
  right
  exact_mod_cast Nat.succ_le_of_lt hi

theorem low (hc : 0 ≤ c) (hc' : c < 1) :
    admissible c t ↔ threshold c ⌊1/(1-c)⌋₊ ≤ t :=
  sharp (index hc hc')

end

end CountingCutoff

#print axioms CountingCutoff.index
#print axioms CountingCutoff.test_ceiling
#print axioms CountingCutoff.high
#print axioms CountingCutoff.negative
#print axioms CountingCutoff.root
#print axioms CountingCutoff.gain
#print axioms CountingCutoff.dominates
#print axioms CountingCutoff.improves
#print axioms CountingCutoff.all_indices
#print axioms CountingCutoff.sharp
#print axioms CountingCutoff.low
