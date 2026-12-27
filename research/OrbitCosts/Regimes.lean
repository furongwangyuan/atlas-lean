import Crossing
import Maximum
import Intermediate

/-!
# Finite attainment and the two transition ratios

The sign change of the limiting cost difference is distinct from the
change in the derivative at the other endpoint of the comparison interval.
-/

namespace OrbitRegimes

open Set OrbitCrossing OrbitIntermediate
open PhyslibExt.Mechanics.NormalizedTwoImpulse (minimumCost)

noncomputable section

variable {R t B : ℝ}

theorem order : 9 < crossover ∧ crossover < TwoImpulseMaximum.peak := by
  have hl := crossover_bracket
  have hh := TwoImpulseMaximum.peak_bracket
  constructor <;> linarith only [hl.1, hl.2, hh.1]

/-- The same cubic controls the cost maximum and the endpoint derivative. -/
theorem transition_signs (hR : 1 < R) :
    (transition R < 0 ↔ R < TwoImpulseMaximum.peak) ∧
    (transition R = 0 ↔ R = TwoImpulseMaximum.peak) ∧
    (0 < transition R ↔ TwoImpulseMaximum.peak < R) :=
  TwoImpulseMaximum.cubic_signs (zero_lt_one.trans hR)

theorem endpoint_signs (hR : 1 < R) :
    (minimumCost R < cost R 0 ↔ R < crossover) ∧
    (minimumCost R = cost R 0 ↔ R = crossover) ∧
    (cost R 0 < minimumCost R ↔ crossover < R) := by
  rw [cost_zero hR]
  exact cost_signs hR

theorem left_test (hR : 1 < R) : minimumCost R ≤ cost R 0 ↔ R ≤ crossover :=
  not_lt.symm.trans (((endpoint_signs hR).2.2).not.trans not_lt)

/-- The idealized finite family has a minimum exactly through the first transition. -/
theorem attained_iff (hR : 1 < R) :
    (∃ v, IsLeast (cost R '' Ioc 0 (1 / R)) v) ↔ R ≤ crossover :=
  (finite_min_iff hR).trans (left_test hR)

theorem minimizing_parameter (hR : 1 < R) (hb : R ≤ B) :
    cost R (1 / B) = min (limitCost R) (minimumCost R) ↔
      B = R ∧ R ≤ crossover := by
  have h : limitCost R = cost R 0 := (cost_zero hR).symm
  rw [h, parameter_eq_iff hR hb, left_test hR]

/-- At the threshold the limiting endpoint ties the attained endpoint.
All genuine intermediate members are still strictly more costly. -/
theorem small_ratios (hR : 1 < R) (hr : R ≤ crossover)
    (ht : t ∈ Ioo (0:ℝ) (1/R)) : minimumCost R < cost R t := by
  have he := interior_gt hR ht.1 ht.2
  rwa [min_eq_right ((left_test hR).mpr hr)] at he

theorem above_crossover (hR : crossover < R) :
    IsGLB (cost R '' Ioc 0 (1/R)) (limitCost R) ∧
    ∀ t ∈ Ioc (0:ℝ) (1/R), limitCost R < cost R t := by
  have hr := crossover_gt_one.trans hR
  have hg := (endpoint_signs hr).2.2.mpr hR
  have hz : limitCost R = cost R 0 := (cost_zero hr).symm
  rw [hz]
  constructor
  · have h := finite_glb hr
    rwa [min_eq_left hg.le] at h
  rintro t ⟨ht,hu⟩
  rcases hu.eq_or_lt with h | h
  · rwa [h, cost_right hr]
  have he := interior_gt hr ht h
  rwa [min_eq_left hg.le] at he

theorem increasing_regime (hR : 1 < R) :
    StrictMonoOn (cost R) (Icc 0 (1/R)) ↔ TwoImpulseMaximum.peak ≤ R :=
  (increasing_iff hR).trans
    (not_lt.symm.trans ((transition_signs hR).1.not.trans not_lt))

/-- The second transition includes equality, even though the endpoint
derivative vanishes there. -/
theorem large_ratios (hr : TwoImpulseMaximum.peak ≤ R)
    (ht : t ∈ Ioo (0:ℝ) (1/R)) : cost R t < minimumCost R := by
  have hR := TwoImpulseMaximum.peak_gt_one.trans_le hr
  rw [← cost_right hR]
  exact (increasing_regime hR).mpr hr (Ioo_subset_Icc_self ht)
    ⟨ht.1.le.trans ht.2.le, le_rfl⟩ ht.2

/-- Exact condition for some finite member to improve strictly on the
attained optimum of the two-impulse problem. -/
theorem strict_improvement_iff (hR : 1 < R) :
    (∃ t ∈ Ioo (0:ℝ) (1/R), cost R t < minimumCost R) ↔ crossover < R := by
  constructor
  · rintro ⟨t,ht,he⟩
    exact lt_of_not_ge fun h => he.not_ge (small_ratios hR h ht).le
  intro h
  by_contra! he
  have hb : minimumCost R ∈ lowerBounds (cost R '' Ioc 0 (1/R)) := by
    rintro _ ⟨t,⟨ht,hu⟩,rfl⟩
    rcases hu.eq_or_lt with u | u
    · rw [u, cost_right hR]
    exact he t ⟨ht,u⟩
  exact ((cost_signs hR).2.2.mpr h).not_ge ((above_crossover h).1.2 hb)

end

end OrbitRegimes

#print axioms OrbitRegimes.order
#print axioms OrbitRegimes.transition_signs
#print axioms OrbitRegimes.endpoint_signs
#print axioms OrbitRegimes.left_test
#print axioms OrbitRegimes.attained_iff
#print axioms OrbitRegimes.minimizing_parameter
#print axioms OrbitRegimes.small_ratios
#print axioms OrbitRegimes.above_crossover
#print axioms OrbitRegimes.increasing_regime
#print axioms OrbitRegimes.large_ratios
#print axioms OrbitRegimes.strict_improvement_iff
