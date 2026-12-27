import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Energy lost by a monotone transport stencil over a half turn

For prescribed nonnegative unit-mass weights the phase increment is measured
in radians per cell. The half-turn condition concerns positive weights only.
The estimates and physical interpretation are given in `Advection.md`.
-/

namespace LatticeWave

open Finset Real

private lemma cosine_drop {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y + x ≤ π) :
    1 - cos x ≤ cos y - cos (y + x) := by
  have hs : sin (x / 2) ≤ sin ((y + (y + x)) / 2) := by
    rw [← sub_nonneg, sin_sub_sin]
    refine mul_nonneg (mul_nonneg zero_le_two
      (sin_nonneg_of_nonneg_of_le_pi ?_ ?_)) (cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    all_goals linarith only [hx, hy, h]
  have hsin : 0 ≤ sin (x / 2) := by
    apply sin_nonneg_of_nonneg_of_le_pi <;> linarith only [hx, hy, h]
  have hp := mul_le_mul_of_nonneg_right hs hsin
  rw [← sq] at hp
  have hsq := sin_sq_eq_half_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hsq
  rw [cos_sub_cos, show (y - (y + x)) / 2 = -(x / 2) by ring, sin_neg]
  calc
    _ = 2 * sin (x / 2) ^ 2 := by linarith only [hsq]
    _ ≤ 2 * (sin ((y + (y + x)) / 2) * sin (x / 2)) :=
      mul_le_mul_of_nonneg_left hp zero_le_two
    _ = _ := by ring

/-- If the phase over n cells is at most a half turn in magnitude, the
cosine deficit is at least n times the single-cell deficit. -/
theorem cosine_half_turn (n : ℕ) (θ : ℝ) (h : (n : ℝ) * |θ| ≤ π) :
    (n : ℝ) * (1 - cos θ) ≤ 1 - cos ((n : ℝ) * θ) := by
  have aux (x : ℝ) (hx : 0 ≤ x) (m : ℕ) (hm : (m : ℝ) * x ≤ π) :
      (m : ℝ) * (1 - cos x) ≤ 1 - cos ((m : ℝ) * x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.cast_succ, add_mul, one_mul] at hm ⊢
      have hr := cosine_drop hx (mul_nonneg (Nat.cast_nonneg m) hx) hm
      linarith only [hr, ih (by linarith only [hm, hx])]
  have hr := aux |θ| (abs_nonneg θ) n h
  rw [cos_abs, show (n : ℝ) * |θ| = |(n : ℝ) * θ| by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)], cos_abs] at hr
  exact hr

private lemma pair_gap (i j : ℤ) (θ : ℝ) (h : |((i : ℝ) - j) * θ| ≤ π) :
    (1 - cos θ) * |(i : ℝ) - j| ≤ 1 - cos (((i : ℝ) - j) * θ) := by
  have hn : ((i - j).natAbs : ℝ) = |(i : ℝ) - j| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  have hr := cosine_half_turn (i - j).natAbs |θ| (by rwa [abs_abs, hn, ← abs_mul])
  rw [hn, ← abs_mul, cos_abs, cos_abs, mul_comm] at hr
  exact hr

/-- Energy of the input Fourier mode minus that of the output for unit input amplitude. -/
noncomputable def energyLoss (s : Finset ℤ) (c : ℤ → ℝ) (θ : ℝ) : ℝ :=
  1 - ((∑ i ∈ s, c i * cos ((i : ℝ) * θ)) ^ 2 +
    (∑ i ∈ s, c i * sin ((i : ℝ) * θ)) ^ 2)

variable {s : Finset ℤ} {c : ℤ → ℝ} {θ t : ℝ} {k : ℤ}

/-- With normalized weights the squared-gain loss is a weighted sum of
pairwise cosine deficits, even when the weights are signed. -/
theorem energyLoss_eq (h₀ : ∑ i ∈ s, c i = 1) (θ : ℝ) :
    energyLoss s c θ =
      ∑ i ∈ s, c i * ∑ j ∈ s, c j * (1 - cos (((i : ℝ) - j) * θ)) := by
  let C := ∑ i ∈ s, c i * cos ((i : ℝ) * θ)
  let S := ∑ i ∈ s, c i * sin ((i : ℝ) * θ)
  have row (a b : ℝ) :
      (∑ j ∈ s, c j * (1 - (a * cos ((j : ℝ) * θ) + b * sin ((j : ℝ) * θ)))) =
        1 - (a * C + b * S) := by
    calc
      _ = ∑ j ∈ s, (c j - (a * (c j * cos ((j : ℝ) * θ)) +
            b * (c j * sin ((j : ℝ) * θ)))) := by
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h₀]
  have pair (i : ℤ) :
      (∑ j ∈ s, c j * (1 - cos (((i : ℝ) - j) * θ))) =
        1 - (C * cos ((i : ℝ) * θ) + S * sin ((i : ℝ) * θ)) := by
    simp_rw [sub_mul, cos_sub]
    rw [row, mul_comm C, mul_comm S]
  simp_rw [pair]
  rw [row]
  change 1 - (C ^ 2 + S ^ 2) = _
  ring

private lemma lattice_deviation (k i : ℤ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1 - 2*t) * (i : ℝ) + (t - (1 - 2*t) * k) +
      (if i ≠ k ∧ i ≠ k + 1 then 2 * min t (1 - t) else 0) ≤
    |(i : ℝ) - (k + t)| := by
  by_cases h : i ≠ k ∧ i ≠ k + 1
  · rw [ite_eq_left h]
    rcases lt_or_ge i k with hi | hi
    · have hm : (i : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (show i ≤ k - 1 by omega)
      apply le_trans _ (neg_le_abs _)
      linarith only [min_le_right t (1 - t), mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hu)]
    · have hm : (k : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast (show k + 2 ≤ i by omega)
      apply le_trans _ (le_abs_self _)
      linarith only [min_le_left t (1 - t), mul_le_mul_of_nonneg_left hm ht]
  · rw [ite_eq_right h]
    rcases (show i = k ∨ i = k + 1 by omega) with h₁ | h₁
    · rw [h₁]
      apply le_trans _ (neg_le_abs _)
      exact le_of_eq (by ring)
    · rw [h₁, Int.cast_add, Int.cast_one]
      apply le_trans _ (le_abs_self _)
      exact le_of_eq (by ring)

/-- For nonnegative normalized weights, the mean absolute deviation controls
the mass outside the two consecutive offsets bracketing the mean. -/
theorem mean_deviation (hc : ∀ i ∈ s, 0 ≤ c i)
    (h₀ : ∑ i ∈ s, c i = 1) (h₁ : ∑ i ∈ s, (i : ℝ) * c i = k + t)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    2 * (t * (1 - t) + min t (1 - t) *
      ∑ i ∈ s.filter (fun i => i ≠ k ∧ i ≠ k + 1), c i) ≤
    ∑ i ∈ s, c i * |(i : ℝ) - (k + t)| := by
  calc
    _ = ∑ i ∈ s, ((1 - 2*t) * ((i : ℝ) * c i) + (t - (1 - 2*t) * k) * c i +
        2 * min t (1 - t) * (if i ≠ k ∧ i ≠ k + 1 then c i else 0)) := by
      rw [sum_filter, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h₁, h₀]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (lattice_deviation k i ht hu) (hc i hi))
      split_ifs <;> exact le_of_eq (by ring)

/-- A phase range of at most half a turn on the positive support bounds
the loss below by the mean absolute deviation times the one-cell deficit. -/
theorem loss_ge_deviation (hc : ∀ i ∈ s, 0 ≤ c i)
    (h₀ : ∑ i ∈ s, c i = 1) (h₁ : ∑ i ∈ s, (i : ℝ) * c i = k + t)
    (harc : ∀ i ∈ s, 0 < c i → ∀ j ∈ s, 0 < c j → |((i : ℝ) - j) * θ| ≤ π) :
    (1 - cos θ) * (∑ i ∈ s, c i * |(i : ℝ) - (k + t)|) ≤ energyLoss s c θ := by
  rw [energyLoss_eq h₀, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rcases (hc i hi).eq_or_lt with h | hp
  · simp [← h]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hm : (∑ j ∈ s, c j * ((i : ℝ) - j)) = (i : ℝ) - (k + t) := by
    calc
      _ = ∑ j ∈ s, ((i : ℝ) * c j - (j : ℝ) * c j) := sum_congr rfl fun j _ => by ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, h₀, h₁, mul_one]
  have ha := abs_sum_le_sum_abs (fun j => c j * ((i : ℝ) - j)) s
  rw [hm] at ha
  refine (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (cos_le_one θ))).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rcases (hc j hj).eq_or_lt with h | hq
  · simp [← h]
  rw [abs_mul, abs_of_pos hq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pair_gap i j θ (harc i hi hp j hj hq)) hq.le

/-- For nonnegative normalized weights of mean k + t, with t in [0,1] and
pairwise phase differences at most π, the loss is at least the adjacent
interpolation loss plus a penalty for mass outside the bracketing pair. -/
theorem energy_half_turn (hc : ∀ i ∈ s, 0 ≤ c i)
    (h₀ : ∑ i ∈ s, c i = 1) (h₁ : ∑ i ∈ s, (i : ℝ) * c i = k + t)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (harc : ∀ i ∈ s, 0 < c i → ∀ j ∈ s, 0 < c j → |((i : ℝ) - j) * θ| ≤ π) :
    4 * sin (θ / 2) ^ 2 * (t * (1 - t) + min t (1 - t) *
      ∑ i ∈ s.filter (fun i => i ≠ k ∧ i ≠ k + 1), c i) ≤ energyLoss s c θ := by
  have h : 4 * sin (θ / 2) ^ 2 = (1 - cos θ) * 2 := by
    rw [sin_sq_eq_half_sub, show 2 * (θ / 2) = θ by ring]
    ring
  rw [h, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mean_deviation hc h₀ h₁ ht hu)
    (sub_nonneg.mpr (cos_le_one θ))).trans (loss_ge_deviation hc h₀ h₁ harc)

/-- On the stencil {0,m}, the nonzero offset has weight p. -/
noncomputable def twoPoint (p : ℝ) (i : ℤ) : ℝ := if i = 0 then 1 - p else p

/-- On a finite grid stencil the weights are nonnegative with unit sum and mean μ. -/
def HasMean (s : Finset ℤ) (c : ℤ → ℝ) (μ : ℝ) : Prop :=
  (∀ i ∈ s, 0 ≤ c i) ∧ (∑ i ∈ s, c i) = 1 ∧ (∑ i ∈ s, (i : ℝ) * c i) = μ

/-- The two-point stencil with probability p at m has mean m p and its loss
is twice the product of its probabilities times the phase deficit. -/
theorem twoPoint_loss {m : ℤ} (hm : m ≠ 0) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (θ : ℝ) :
    HasMean {0, m} (twoPoint p) (m * p) ∧
    energyLoss {0, m} (twoPoint p) θ = 2 * p * (1 - p) * (1 - cos ((m : ℝ) * θ)) := by
  have h₀ : (∑ i ∈ ({0, m} : Finset ℤ), twoPoint p i) = 1 := by
    rw [sum_pair hm.symm]
    simp [twoPoint, hm]
  refine ⟨⟨?_, h₀, ?_⟩, ?_⟩
  · intro i _
    unfold twoPoint
    split
    · exact sub_nonneg.mpr hu
    · exact hp
  · rw [sum_pair hm.symm]
    simp [twoPoint, hm]
  · rw [energyLoss_eq h₀, sum_pair hm.symm, sum_pair hm.symm, sum_pair hm.symm]
    simp [twoPoint, hm, neg_mul]
    ring

/-- Every phase-span cutoff above π permits a reversal. Both nonnegative
stencils have mean −p. The wider stencil loses strictly less energy. -/
theorem cutoff_sharp {K : ℝ} (hK : π < K) :
    ∃ θ p : ℝ, 0 < θ ∧ θ < π ∧ π < 2 * θ ∧ 2 * θ < K ∧ 0 < p ∧ p < 1 / 2 ∧
      HasMean {0, -1} (twoPoint p) (-p) ∧ HasMean {0, -2} (twoPoint (p / 2)) (-p) ∧
      energyLoss {0, -2} (twoPoint (p / 2)) θ < energyLoss {0, -1} (twoPoint p) θ := by
  obtain ⟨θ, hlo, hhi⟩ := exists_between
    (show π / 2 < min (π - π / 3) (K / 2) by
      exact lt_min (by linarith [pi_pos]) (by linarith))
  obtain ⟨hx, hy⟩ := lt_min_iff.mp hhi
  have hθ : 0 < θ := by linarith [pi_pos]
  have hπ : θ < π := by linarith [pi_pos]
  let p := -cos θ
  have hp : 0 < p := neg_pos.mpr (cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith [pi_pos]))
  have hu : p < 1 / 2 := by
    have hs := cos_lt_cos_of_nonneg_of_le_pi hθ.le (show π - π / 3 ≤ π by linarith [pi_pos]) hx
    rw [cos_pi_sub, cos_pi_div_three] at hs
    dsimp only [p]
    linarith
  obtain ⟨ha, ea⟩ := twoPoint_loss (m := -1) (by decide) hp.le (by linarith) θ
  obtain ⟨hb, eb⟩ := twoPoint_loss (m := -2) (by decide)
    (show 0 ≤ p / 2 by linarith) (by linarith) θ
  rw [show ((-1 : ℤ) : ℝ) * p = -p by norm_num] at ha
  rw [show ((-2 : ℤ) : ℝ) * (p / 2) = -p by push_cast; ring] at hb
  refine ⟨θ, p, hθ, hπ, by linarith, by linarith, hp, hu, ha, hb, ?_⟩
  have hc : cos θ = -p := (neg_neg _).symm
  rw [ea, eb, show ((-1 : ℤ) : ℝ) * θ = -θ by norm_num,
    show ((-2 : ℤ) : ℝ) * θ = -(2 * θ) by norm_num [neg_mul],
    cos_neg, cos_neg, cos_two_mul, hc]
  rw [← sub_pos, show 2 * p * (1 - p) * (1 - -p) -
    2 * (p / 2) * (1 - p / 2) * (1 - (2 * (-p) ^ 2 - 1)) =
    p ^ 2 * (1 - p) * (1 + p) by ring]
  exact mul_pos (mul_pos (pow_pos hp 2) (by linarith)) (by linarith)

#print axioms cosine_half_turn
#print axioms energyLoss_eq
#print axioms mean_deviation
#print axioms loss_ge_deviation
#print axioms energy_half_turn
#print axioms twoPoint_loss
#print axioms cutoff_sharp

end LatticeWave
