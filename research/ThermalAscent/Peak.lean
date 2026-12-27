import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp stability of the maximum speed of a finite thermal

The normalized rise coordinate is x = 1 - cos τ and d > 0 is the fourth power of
the scaled launch radius. Work with the fourth power of speed to avoid roots.
An exact factorization locates the maximum and quantifies the deficit everywhere
on the closed ascent interval, including both endpoints.
-/

namespace ThermalPeak

open Set

noncomputable section

/-- Fourth power of stratified speed, with x in [0,2]. -/
def strat (d x : ℝ) : ℝ := x ^ 2 * (2 - x) ^ 2 / (d + x) ^ 3

/-- Matched-inertia fourth power of uniform speed, with u = τ²/2. -/
def uniform (d u : ℝ) : ℝ := 4 * u ^ 2 / (d + u) ^ 3

/-- The stationarity equation in the coordinate b = 1 - cos τ*. -/
def Peak (d b : ℝ) : Prop := 0 < b ∧ b < 1 ∧ 4 * d * (1 - b) = b * (2 + b)

variable {d b x u : ℝ}

private theorem recover (h : Peak d b) : d = b * (2 + b) / (4 * (1 - b)) := by
  rw [eq_div_iff (by have := h.2.1; positivity : 4 * (1 - b) ≠ 0)]
  linarith [h.2.2]

/-- There is exactly one peak parameter, strictly before neutral buoyancy. -/
theorem peak_exists (hd : 0 < d) : ∃! b, Peak d b := by
  let f : ℝ → ℝ := fun y => y * (2 + y) - 4 * d * (1 - y)
  have hc : Continuous f := by unfold f; fun_prop
  have hh : (0 : ℝ) ∈ Icc (f 0) (f 1) := by
    unfold f
    constructor <;> nlinarith
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hh
  have h : 4 * d * (1 - y) = y * (2 + y) := (sub_eq_zero.mp he).symm
  obtain ⟨hy0, hy1⟩ := hy
  refine ⟨y, ⟨hy0.lt_of_ne ?_, hy1.lt_of_ne ?_, h⟩, ?_⟩
  · intro hh
    rw [← hh] at h
    linarith
  · intro hh
    rw [hh] at h
    linarith
  · intro z hz
    have hp : 0 < 2 + z + y + 4 * d := by linarith [hz.1]
    have eq : (z - y) * (2 + z + y + 4 * d) = 0 := by linarith [hz.2.2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hp.ne')

/-- Increasing the initial radius moves the maximum toward the neutral level. -/
theorem peak_mono {e c : ℝ} (hb : Peak d b) (hc : Peak e c) (hle : d < e) :
    b < c := by
  have hd : 0 < d := by
    rw [recover hb]
    have := hb.1
    have : 0 < 1 - b := by linarith [hb.2.1]
    positivity
  have eq : (c - b) * (2 + c + b + 4 * d) = 4 * (e - d) * (1 - c) := by
    linarith [hb.2.2, hc.2.2]
  have hp : 0 < (c - b) * (2 + c + b + 4 * d) := by
    rw [eq]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hle)) (sub_pos.mpr hc.2.1)
  exact sub_pos.mp (pos_of_mul_pos_left hp (by linarith [hb.1, hc.1]))

/-- The value at the critical point has a rational expression in b alone. -/
theorem peak_value (hb : Peak d b) :
    strat d b = 64 * (1 - b) ^ 3 / (27 * b * (2 - b)) := by
  have hb0 := hb.1
  have hb1 : 0 < 1 - b := by linarith [hb.2.1]
  have hb2 : 0 < 2 - b := by linarith
  have e : d + b = 3 * b * (2 - b) / (4 * (1 - b)) := by
    rw [recover hb]
    field_simp
    ring
  unfold strat
  rw [e]
  field_simp
  ring

private def residual (d b x : ℝ) : ℝ :=
  strat d b * x ^ 2 + (strat d b * (3 * d + 2) + (2 - b) ^ 2) * x +
  2 * (1 - b) * (b + 2) ^ 3 / (27 * (2 - b))

set_option maxHeartbeats 800000 in
private theorem factor (hb : Peak d b) (x : ℝ) :
    strat d b * (d + x) ^ 3 * ((2 - b) ^ 2 - (x - b) ^ 2) -
    (2 - b) ^ 2 * x ^ 2 * (2 - x) ^ 2 =
    (x - b) ^ 2 * (2 - x) * residual d b x := by
  have hb0 := hb.1
  have hb1 : 0 < 1 - b := by linarith [hb.2.1]
  have hb2 : 0 < 2 - b := by linarith
  unfold residual
  rw [peak_value hb, recover hb]
  field_simp
  ring

private theorem value_pos (hd : 0 < d) (hb : Peak d b) : 0 < strat d b := by
  have h := hb.1
  have : 0 < 2 - b := by linarith [hb.2.1]
  unfold strat
  positivity

private theorem residual_pos (hd : 0 < d) (hb : Peak d b) (hx : 0 ≤ x) :
    0 < residual d b x := by
  have hm := value_pos hd hb
  have h := hb.1
  have h1 : 0 < 1 - b := by linarith [hb.2.1]
  have h2 : 0 < 2 - b := by linarith
  unfold residual
  positivity

private theorem gap (hd : 0 < d) (hb : Peak d b) (hx : 0 ≤ x) :
    1 - strat d x / strat d b - (x - b) ^ 2 / (2 - b) ^ 2 =
      (x - b) ^ 2 * (2 - x) * residual d b x /
      (strat d b * (d + x) ^ 3 * (2 - b) ^ 2) := by
  have hp := value_pos hd hb
  have h2 : 0 < 2 - b := by linarith [hb.2.1]
  rw [← factor hb x]
  rw [show strat d x = x ^ 2 * (2 - x) ^ 2 / (d + x) ^ 3 from rfl]
  field_simp
  ring

/-- Sharp fourth-power speed deficit on the closed ascent interval. -/
theorem stability (hd : 0 < d) (hb : Peak d b) (hx : x ∈ Icc (0 : ℝ) 2) :
    (x - b) ^ 2 / (2 - b) ^ 2 ≤ 1 - strat d x / strat d b := by
  obtain ⟨hx0, hx2⟩ := hx
  have hp := value_pos hd hb
  have hr := residual_pos hd hb hx0
  have he : 0 ≤ 2 - x := by linarith
  rw [← sub_nonneg, gap hd hb hx0]
  positivity

/-- The stability inequality is an equality precisely at the peak and at turnover. -/
theorem stability_eq (hd : 0 < d) (hb : Peak d b) (hx : x ∈ Icc (0 : ℝ) 2) :
    1 - strat d x / strat d b = (x - b) ^ 2 / (2 - b) ^ 2 ↔ x = b ∨ x = 2 := by
  have hx0 := hx.1
  have hp := value_pos hd hb
  have h2 : 0 < 2 - b := by linarith [hb.2.1]
  have hr := residual_pos hd hb hx0
  have hc : 0 < strat d b * (d + x) ^ 3 * (2 - b) ^ 2 := by positivity
  rw [← sub_eq_zero, gap hd hb hx0]
  simp [div_eq_zero_iff, hc.ne', mul_eq_zero, hr.ne', sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

/-- Any fixed coefficient in the quadratic deficit bound is limited by the
turnover observation. The stability estimate attains this limit. -/
theorem sharp (hb : Peak d b) {C : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 2, C * (x - b) ^ 2 ≤ 1 - strat d x / strat d b) :
    C ≤ 1 / (2 - b) ^ 2 := by
  have h2 : 0 < 2 - b := by linarith [hb.2.1]
  rw [le_div_iff₀ (by positivity : 0 < (2 - b) ^ 2)]
  simpa [strat] using h 2 ⟨by norm_num, le_rfl⟩

/-- The maximum is strict away from the unique peak. -/
theorem unique_max (hd : 0 < d) (hb : Peak d b) (hx : x ∈ Icc (0 : ℝ) 2)
    (hne : x ≠ b) : strat d x < strat d b := by
  have hp := value_pos hd hb
  have h2 : 0 < 2 - b := by linarith [hb.2.1]
  have hpos := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (pow_pos h2 2)
  apply (div_lt_one hp).mp
  linarith [stability hd hb hx]

/-- Uniform-fluid speed attains its maximum at u = 2d. -/
theorem uniform_value (hd : 0 < d) : uniform d (2 * d) = 16 / (27 * d) := by
  unfold uniform
  field_simp
  ring

/-- A positive remainder gives the sharp stability estimate for the uniform profile. -/
theorem uniform_gap (hd : 0 < d) (hu : 0 ≤ u) :
    1 - uniform d u / uniform d (2 * d) - (u - 2 * d) ^ 2 / (4 * (d + u) ^ 2) =
      3 * u * (u - 2 * d) ^ 2 / (4 * (d + u) ^ 3) := by
  rw [uniform_value hd]
  unfold uniform
  field_simp
  ring

/-- Uniform-fluid stability on the full time interval. -/
theorem uniform_stability (hd : 0 < d) (hu : 0 ≤ u) :
    (u - 2 * d) ^ 2 / (4 * (d + u) ^ 2) ≤ 1 - uniform d u / uniform d (2 * d) := by
  rw [← sub_nonneg, uniform_gap hd hu]
  positivity

/-- Uniform-fluid equality holds only at launch and the speed maximum. -/
theorem uniform_stability_eq (hd : 0 < d) (hu : 0 ≤ u) :
    1 - uniform d u / uniform d (2 * d) = (u - 2 * d) ^ 2 / (4 * (d + u) ^ 2) ↔
      u = 0 ∨ u = 2 * d := by
  have hc : 0 < 4 * (d + u) ^ 3 := by positivity
  rw [← sub_eq_zero, uniform_gap hd hu]
  simp [div_eq_zero_iff, hc.ne', mul_eq_zero, sub_eq_zero]

/-- Comparing the two maxima with a common inertia removes all dimensional scales. -/
theorem peak_ratio (hd : 0 < d) (hb : Peak d b) :
    strat d b / uniform d (2 * d) = (1 - b) ^ 2 * (2 + b) / (2 - b) := by
  have h0 := hb.1
  have h1 : 0 < 1 - b := by linarith [hb.2.1]
  have h2 : 0 < 2 - b := by linarith
  rw [peak_value hb, uniform_value hd, recover hb]
  field_simp
  ring

/-- At fixed inertia, stratification reduces peak speed for any positive release. -/
theorem peak_suppressed (hd : 0 < d) (hb : Peak d b) :
    strat d b < uniform d (2 * d) := by
  have hu : 0 < uniform d (2 * d) := by rw [uniform_value hd]; positivity
  have h2 : 0 < 2 - b := by linarith [hb.2.1]
  rw [← div_lt_one hu, peak_ratio hd hb, div_lt_one h2]
  have hb2 : 0 < 2 - b ^ 2 := by nlinarith [hb.1, hb.2.1]
  nlinarith [mul_pos hb.1 hb2]

#print axioms peak_exists
#print axioms peak_mono
#print axioms peak_value
#print axioms stability
#print axioms stability_eq
#print axioms sharp
#print axioms unique_max
#print axioms uniform_value
#print axioms uniform_gap
#print axioms uniform_stability
#print axioms uniform_stability_eq
#print axioms peak_ratio
#print axioms peak_suppressed

end

end ThermalPeak
