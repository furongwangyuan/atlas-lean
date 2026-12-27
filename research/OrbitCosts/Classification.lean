import Regimes
import Switch
import Scaling

/-!
# Exact classification of the dimensionless endpoint costs

All comparisons below are between sums of speed changes obtained from
the given endpoint equations. The first ratio governs attainability of
the infimum. The second determines when every larger finite intermediate
radius improves strictly on the reference value.
-/

namespace OrbitClassification

open Set OrbitCrossing OrbitRegimes OrbitScaling OrbitSwitch
open PhyslibExt.Mechanics.NormalizedTwoImpulse (minimumCost)

noncomputable section

variable {R B s : ℝ}

/-- Criterion for an attained minimum in the finite family, including B = R. -/
theorem attained (hR : 1 < R) :
    (∃ v, IsLeast (total R '' Ici R) v) ↔ R ≤ crossover :=
  (total_min_iff hR).trans (left_test hR)

theorem equality_at_minimum (hR : 1 < R) (hB : R ≤ B) :
    total R B = min (limitCost R) (minimumCost R) ↔ B = R ∧ R ≤ crossover := by
  rw [total_cost hR hB]
  exact minimizing_parameter hR hB

private theorem reciprocal (hR : 1 < R) (hB : R < B) : 1/B ∈ Ioo (0:ℝ) (1/R) :=
  ⟨one_div_pos.mpr ((zero_lt_one.trans hR).trans hB),
    one_div_lt_one_div_of_lt (zero_lt_one.trans hR) hB⟩

/-- Every strictly larger finite intermediate radius is worse through the first ratio. -/
theorem small (hR : 1 < R) (hr : R ≤ crossover) (hB : R < B) :
    minimumCost R < total R B := by
  rw [total_cost hR hB.le]
  exact small_ratios hR hr (reciprocal hR hB)

/-- An interior tie exists exactly in the open interval between the two ratios. -/
theorem switches (hR : 1 < R) :
    (∃! s, IsSwitch R s) ↔ R ∈ Ioo crossover TwoImpulseMaximum.peak := by
  rw [switch_iff hR, (endpoint_signs hR).2.2, (transition_signs hR).1]
  rfl

/-- The finite equality other than B=R partitions the larger-radius family. -/
theorem mixed (hr : R ∈ Ioo crossover TwoImpulseMaximum.peak) :
    ∃ b : ℝ, R < b ∧ ∀ B : ℝ, R < B →
      (total R B < minimumCost R ↔ b < B) ∧
      (total R B = minimumCost R ↔ B = b) ∧
      (minimumCost R < total R B ↔ B < b) := by
  have hR := crossover_gt_one.trans hr.1
  obtain ⟨u,hu,_⟩ := (switches hR).mpr hr
  have hb : R < 1/u := by
    have h := one_div_lt_one_div_of_lt hu.1.1 hu.1.2
    rwa [one_div_one_div] at h
  refine ⟨1/u,hb,fun B hB => ?_⟩
  rw [total_cost hR hB.le]
  exact reciprocal_comparison hR hu hB

/-- All strictly larger finite intermediate radii improve on the reference
cost at and above the peak ratio. -/
theorem large (hr : TwoImpulseMaximum.peak ≤ R) (hB : R < B) :
    total R B < minimumCost R := by
  have hR := TwoImpulseMaximum.peak_gt_one.trans_le hr
  rw [total_cost hR hB.le]
  exact large_ratios hr (reciprocal hR hB)

/-- The first ratio answers the existential question. -/
theorem some_improve (hR : 1 < R) :
    (∃ B : ℝ, R < B ∧ total R B < minimumCost R) ↔ crossover < R := by
  constructor
  · rintro ⟨B,hB,ht⟩
    exact lt_of_not_ge fun h => ht.not_ge (small hR h hB).le
  intro hr
  rcases lt_or_ge R TwoImpulseMaximum.peak with he | he
  · obtain ⟨b,hb,h⟩ := mixed ⟨hr,he⟩
    have hl : b < b+1 := by linarith
    exact ⟨b+1,hb.trans hl,(h _ (hb.trans hl)).1.mpr hl⟩
  have hl : R < R+1 := by linarith
  exact ⟨R+1,hl,large he hl⟩

/-- The second ratio answers the universal question. -/
theorem all_improve (hR : 1 < R) :
    (∀ B : ℝ, R < B → total R B < minimumCost R) ↔ TwoImpulseMaximum.peak ≤ R := by
  refine ⟨fun h => ?_,fun h _ hb => large h hb⟩
  have hl : R < R+1 := by linarith
  have hr := (some_improve hR).mp ⟨R+1,hl,h _ hl⟩
  by_contra! hp
  obtain ⟨b,hb,he⟩ := mixed ⟨hr,hp⟩
  exact (h b hb).ne ((he b hb).2.1.mpr rfl)

/-- Above the crossing the ideal value has no finite minimizer. -/
theorem unattained (hr : crossover < R) :
    IsGLB (total R '' Ici R) (limitCost R) ∧
    ∀ B : ℝ, R ≤ B → limitCost R < total R B := by
  have hR := crossover_gt_one.trans hr
  constructor
  · rw [image_eq hR]
    exact (above_crossover hr).1
  intro B hB
  rw [total_cost hR hB]
  exact (above_crossover hr).2 _ ((OrbitIntermediate.reciprocal_iff hR).mpr hB)

end

end OrbitClassification

#print axioms OrbitClassification.attained
#print axioms OrbitClassification.equality_at_minimum
#print axioms OrbitClassification.small
#print axioms OrbitClassification.switches
#print axioms OrbitClassification.mixed
#print axioms OrbitClassification.large
#print axioms OrbitClassification.some_improve
#print axioms OrbitClassification.all_improve
#print axioms OrbitClassification.unattained
