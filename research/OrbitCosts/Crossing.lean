import PhyslibExt.Mechanics.NormalizedTwoImpulse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing of two dimensionless cost curves

We compare the attained two-impulse cost with a limiting scalar cost.
The shift x = √R - 1 gives a polynomial with a strictly increasing
quotient. This separates the sign question from numerical root isolation.
-/

namespace OrbitCrossing

open Real Set
open PhyslibExt.Mechanics.NormalizedTwoImpulse (hohmannSpeed minimumCost)

noncomputable section

variable {x y R : ℝ}

/-- Cost in the limit of unbounded intermediate radius. -/
def limitCost (R : ℝ) : ℝ := (√2 - 1) * (1 + 1 / √R)

/-- Polynomial in the excess of the square root of the radius ratio over one. -/
def poly (x : ℝ) : ℝ :=
  x^6 + 4*x^5 - 20*x^3 - 36*x^2 - 24*x - 4

/-- The normalized polynomial has a simpler monotonicity test. -/
def slopeTest (x : ℝ) : ℝ := x^3 + 4*x^2 - 20 - 36/x - 24/x^2 - 4/x^3

theorem scale (hx : 0 < x) : poly x = x^3 * slopeTest x := by
  unfold poly slopeTest
  field_simp

theorem strictly_increasing : StrictMonoOn slopeTest (Ioi 0) := by
  intro x hx y hy h
  change 0 < x at hx
  change 0 < y at hy
  unfold slopeTest
  gcongr

private theorem bracket :
    ∃ x : ℝ, x ∈ Icc 2.455251868192226405 2.455251868192226406 ∧ poly x = 0 := by
  have h : Continuous poly := by unfold poly; fun_prop
  exact intermediate_value_Icc (by norm_num : (2.455251868192226405 : ℝ) ≤ 2.455251868192226406)
    h.continuousOn (show 0 ∈ Icc _ _ from
      ⟨by norm_num [poly], by norm_num [poly]⟩)

def root : ℝ := bracket.choose

theorem root_range : root ∈ Icc 2.455251868192226405 2.455251868192226406 :=
  bracket.choose_spec.1

theorem root_pos : 0 < root := lt_of_lt_of_le (by norm_num) root_range.1

theorem root_zero : poly root = 0 := bracket.choose_spec.2

def crossover : ℝ := (root+1)^2

theorem crossover_bracket :
    11.9387654726458707 < crossover ∧ crossover < 11.9387654726458708 := by
  have hl := root_range.1
  have hr := root_range.2
  unfold crossover
  constructor <;> nlinarith

private def lhs (s : ℝ) := s^2-1
private def rhs (s : ℝ) := (s+1-√2)*√(1+s^2)
private def core (s : ℝ) := s^3-s^2+s+1

private theorem difference {s : ℝ} (hs : 1 < s) :
    s * √(1+s^2) * (minimumCost (s^2) - limitCost (s^2)) = √2 * (lhs s - rhs s) := by
  have hp : 0 < s := lt_trans zero_lt_one hs
  have hd : 0 < √(1+s^2) := by positivity
  unfold minimumCost hohmannSpeed limitCost lhs rhs
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq hp.le]
  field_simp
  linear_combination -(√(1+s^2)) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

private theorem square_difference (s : ℝ) :
    (lhs s - rhs s) * (lhs s + rhs s) =
      2 * (√2-1) * (core s - 2 * √2 * s^2) := by
  rw [mul_comm, ← sq_sub_sq]
  unfold lhs rhs core
  rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+s^2)]
  linear_combination (3*s^2 - 1) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

private theorem conjugates (s : ℝ) :
    (core s - 2*√2*s^2)*(core s + 2*√2*s^2) = poly (s-1) := by
  rw [mul_comm, ← sq_sub_sq]
  unfold core poly
  linear_combination -(4*s^4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

private theorem compare_square {s : ℝ} (hs : 1 < s) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (minimumCost (s^2) - limitCost (s^2)) * a = slopeTest (s-1) * b := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have htwo : (√2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have ht : (1:ℝ) < √2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hsmall : √2 < (2:ℝ) := by nlinarith
  have ha : 0 < lhs s := by unfold lhs; nlinarith
  have hb : 0 < rhs s := mul_pos (by linarith) (by positivity)
  have hx := sub_pos.mpr hs
  have hu : 0 < core s := by
    unfold core
    nlinarith [mul_pos (sq_pos_of_pos hs0) hx]
  have hd := sub_pos.mpr ht
  refine ⟨s * √(1+s^2) * (lhs s + rhs s) * (core s + 2*√2*s^2),
    2 * √2 * (√2-1) * (s-1)^3, by positivity, by positivity, ?_⟩
  calc
    _ = (s * √(1+s^2) * (minimumCost (s^2) - limitCost (s^2))) *
        (lhs s + rhs s) * (core s + 2*√2*s^2) := by ring
    _ = √2 * ((lhs s - rhs s) * (lhs s + rhs s)) * (core s + 2*√2*s^2) := by
      rw [difference hs]
      ring
    _ = 2 * √2 * (√2-1) * ((core s - 2*√2*s^2)*(core s + 2*√2*s^2)) := by
      rw [square_difference]
      ring
    _ = _ := by rw [conjugates, scale hx]; ring

private theorem ratio_signs {s : ℝ} (hs : 1 < s) :
    (minimumCost (s^2) < limitCost (s^2) ↔ s-1 < root) ∧
    (minimumCost (s^2) = limitCost (s^2) ↔ s-1 = root) ∧
    (limitCost (s^2) < minimumCost (s^2) ↔ root < s-1) := by
  obtain ⟨a,b,ha,hb,he⟩ := compare_square hs
  have hn : slopeTest root = 0 :=
    (mul_eq_zero.mp ((scale root_pos).symm.trans root_zero)).resolve_left (by
      exact pow_ne_zero _ root_pos.ne')
  have hl : s-1 ∈ Ioi (0:ℝ) := sub_pos.mpr hs
  have hr : root ∈ Ioi (0:ℝ) := root_pos
  refine ⟨?_,?_,?_⟩
  · rw [← sub_neg, ← mul_lt_mul_iff_left₀ ha, he, zero_mul,
      ← (strictly_increasing.lt_iff_lt hl hr), hn]
    simpa only [zero_mul] using (show slopeTest (s-1)*b < 0*b ↔ slopeTest (s-1) < 0 from
      mul_lt_mul_iff_left₀ hb)
  · have h : (minimumCost (s^2) - limitCost (s^2)) * a = 0 ↔
        slopeTest (s-1) * b = 0 := by rw [he]
    rw [← strictly_increasing.eq_iff_eq hl hr, hn]
    simpa only [mul_eq_zero, ha.ne', hb.ne', or_false, sub_eq_zero] using h
  · rw [← sub_pos, ← mul_lt_mul_iff_left₀ ha, he, zero_mul,
      ← (strictly_increasing.lt_iff_lt hr hl), hn]
    simpa only [zero_mul] using (show 0*b < slopeTest (s-1)*b ↔ 0 < slopeTest (s-1) from
      mul_lt_mul_iff_left₀ hb)

/-- The two cost curves cross once on the entire domain of radius ratios. -/
theorem cost_signs (hR : 1 < R) :
    (minimumCost R < limitCost R ↔ R < crossover) ∧
    (minimumCost R = limitCost R ↔ R = crossover) ∧
    (limitCost R < minimumCost R ↔ crossover < R) := by
  have hr : 0 < R := zero_lt_one.trans hR
  have hs := Real.sq_sqrt hr.le
  have ht : 1 < √R := by nlinarith [Real.sqrt_nonneg R]
  have h := ratio_signs ht
  rw [hs] at h
  have hp := root_pos
  unfold crossover
  rw [h.1,h.2.1,h.2.2]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro he <;> nlinarith

theorem crossover_gt_one : 1 < crossover := lt_trans (by norm_num) crossover_bracket.1

theorem crossover_cost : minimumCost crossover = limitCost crossover :=
  (cost_signs crossover_gt_one).2.1.mpr rfl

end

end OrbitCrossing

#print axioms OrbitCrossing.scale
#print axioms OrbitCrossing.strictly_increasing
#print axioms OrbitCrossing.root_range
#print axioms OrbitCrossing.root_pos
#print axioms OrbitCrossing.root_zero
#print axioms OrbitCrossing.crossover_bracket
#print axioms OrbitCrossing.cost_signs
#print axioms OrbitCrossing.crossover_gt_one
#print axioms OrbitCrossing.crossover_cost
