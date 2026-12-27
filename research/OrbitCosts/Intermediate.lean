import PhyslibExt.Mechanics.NormalizedTwoImpulse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An idealized cost with a reciprocal intermediate parameter

For a fixed ratio R > 1, the finite domain is 0 < t ≤ 1/R.
The function extends continuously to zero. Its derivative changes sign
at most once, from positive to negative. The right endpoint coincides
with the normalized two-impulse minimum in the imported module.
-/

namespace OrbitIntermediate

open PhyslibExt.Mechanics.NormalizedTwoImpulse (minimumCost hohmannSpeed)
open Real Set Filter Topology

noncomputable section

variable {R t u : ℝ}

/-- Extended scalar cost. Positive t corresponds to the finite parameter B = 1/t. -/
def cost (R t : ℝ) : ℝ :=
  (1 - t) * √(2 / (1 + t)) + √(2 / R) * √(1 + R * t) - 1 - 1 / √R

/-- Polynomial controlling the derivative with respect to t. -/
def score (R t : ℝ) : ℝ :=
  R - 9 - 6 * (R + 1) * t - (3 * R + 1) * t ^ 2

/-- The sign of the derivative at the finite right endpoint. -/
def transition (R : ℝ) : ℝ := R ^ 3 - 15 * R ^ 2 - 9 * R - 1

theorem cost_zero (hR : 1 < R) : cost R 0 = (√2 - 1) * (1 + 1 / √R) := by
  have h := zero_lt_one.trans hR
  unfold cost
  rw [sub_zero, add_zero, div_one, one_mul, mul_zero, add_zero, sqrt_one, mul_one,
    sqrt_div' 2 h.le]
  ring

theorem cost_right (hR : 1 < R) : cost R (1 / R) = minimumCost R := by
  have h := zero_lt_one.trans hR
  have e : 2 / (1 + 1 / R) = 2 * R / (1 + R) := by
    field_simp
    ring
  unfold cost minimumCost hohmannSpeed
  rw [e, mul_one_div_cancel h.ne', show (1 : ℝ) + 1 = 2 by norm_num,
    sqrt_div' 2 h.le, sqrt_div' 1 h.le, sqrt_one, div_mul_eq_mul_div,
    ← sq, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-! ### Rationalizing the derivative -/

private def up (R t : ℝ) : ℝ := √(2 / R) * R / √(1 + R * t)

private def down (t : ℝ) : ℝ := (3 + t) * √(2 / (1 + t)) / (1 + t)

private theorem first_rate (ht : 0 ≤ t) :
    HasDerivAt (fun x : ℝ => (1 - x) * √(2 / (1 + x))) (-(down t) / 2) t := by
  have ha : 0 < 1 + t := by positivity
  have hb : 0 < 2 / (1 + t) := by positivity
  have hd : HasDerivAt (fun x : ℝ => 2 / (1 + x)) (-2 / (1 + t) ^ 2) t := by
    apply ((hasDerivAt_const t (2 : ℝ)).fun_div
      ((hasDerivAt_id' t).const_add 1) ha.ne').congr_deriv
    ring
  have he : HasDerivAt (fun x : ℝ => √(2 / (1 + x))) (-√(2 / (1 + t)) / (2 * (1 + t))) t := by
    apply (hd.sqrt hb.ne').congr_deriv
    field_simp
    rw [sq_sqrt hb.le]
    field_simp
  apply (((hasDerivAt_id' t).const_sub 1).mul he).congr_deriv
  unfold down
  field_simp
  ring

private theorem cost_rate (hR : 1 < R) (ht : 0 ≤ t) :
    HasDerivAt (cost R) ((up R t - down t) / 2) t := by
  have h := zero_lt_one.trans hR
  have hs : 0 < 1 + R * t := by positivity
  have hd : HasDerivAt (fun x => √(1 + R * x)) (R / (2 * √(1 + R * t))) t :=
    ((hasDerivAt_const_mul (x := t) R).const_add 1).sqrt hs.ne'
  apply ((((first_rate ht).add (hd.const_mul √(2 / R))).sub_const 1).sub_const (1 / √R)).congr_deriv
  unfold up
  ring

private theorem sign_factor (hR : 1 < R) (ht : 0 ≤ t) :
    ∃ d : ℝ, 0 < d ∧ deriv (cost R) t * d = score R t := by
  have h := zero_lt_one.trans hR
  have ha : 0 < 1 + t := by positivity
  have hb : 0 < 1 + R * t := by positivity
  have hu : up R t ^ 2 = 2 * R / (1 + R * t) := by
    unfold up
    rw [div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hb.le]
    field_simp
  have hd : down t ^ 2 = 2 * (3 + t) ^ 2 / (1 + t) ^ 3 := by
    unfold down
    rw [div_pow, mul_pow, sq_sqrt (by positivity)]
    field_simp
  refine ⟨(up R t + down t) * (1 + R * t) * (1 + t) ^ 3, ?_, ?_⟩
  · unfold up down
    positivity
  · rw [(cost_rate hR ht).deriv]
    calc
      _ = (up R t ^ 2 - down t ^ 2) / 2 * (1 + R * t) * (1 + t) ^ 3 := by ring
      _ = score R t := by
        rw [hu, hd]
        unfold score
        field_simp
        ring

/-- All three signs agree, including the two possible stationary endpoints. -/
theorem derivative_sign (hR : 1 < R) (ht : 0 ≤ t) :
    (0 < deriv (cost R) t ↔ 0 < score R t) ∧
    (deriv (cost R) t = 0 ↔ score R t = 0) ∧
    (deriv (cost R) t < 0 ↔ score R t < 0) := by
  obtain ⟨d, hd, he⟩ := sign_factor hR ht
  have hn (x : ℝ) : x * d < 0 ↔ x < 0 := by
    rw [← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hd, neg_pos]
  simp only [← he, mul_pos_iff_of_pos_right hd, hn, mul_eq_zero, hd.ne', or_false,
    iff_self, and_self]

/-! ### Strict monotonicity and the single possible turning point -/

theorem score_anti (hR : 1 < R) : StrictAntiOn (score R) (Ici 0) := by
  intro x hx y hy hxy
  have h := zero_lt_one.trans hR
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hp : 0 < (y - x) * (6 * (R + 1) + (3 * R + 1) * (x + y)) :=
    mul_pos (sub_pos.mpr hxy) (by positivity)
  unfold score
  linarith only [hp]

theorem score_right (hR : 1 < R) :
    score R (1 / R) = transition R / R ^ 2 := by
  have h := zero_lt_one.trans hR
  unfold score transition
  field_simp
  ring

private theorem cost_continuous (hR : 1 < R) (ht : 0 ≤ t) {b : ℝ} :
    ContinuousOn (cost R) (Icc t b) :=
  fun _ hx => (cost_rate hR (ht.trans hx.1)).continuousAt.continuousWithinAt

private theorem increasing_to (hR : 1 < R) (ht : 0 ≤ t) (he : 0 ≤ score R t) :
    StrictMonoOn (cost R) (Icc 0 t) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cost_continuous hR le_rfl)
  rw [interior_Icc]
  intro x hx
  exact (derivative_sign hR hx.1.le).1.mpr (he.trans_lt (score_anti hR hx.1.le ht hx.2))

private theorem decreasing_from (hR : 1 < R) (ht : 0 ≤ t) (he : score R t ≤ 0) (b : ℝ) :
    StrictAntiOn (cost R) (Icc t b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cost_continuous hR ht)
  rw [interior_Icc]
  intro x hx
  have hx0 := ht.trans hx.1.le
  exact (derivative_sign hR hx0).2.2.mpr ((score_anti hR ht hx0 hx.1).trans_le he)

/-- A zero derivative at the limit point R = 9 preserves strict decrease. -/
theorem decreasing (hR : 1 < R) (hs : R ≤ 9) :
    StrictAntiOn (cost R) (Icc 0 (1 / R)) := by
  apply decreasing_from hR le_rfl
  simpa [score] using sub_nonpos.mpr hs

/-- A zero derivative at the right endpoint preserves strict increase. -/
theorem increasing (hR : 1 < R) (hs : 0 ≤ transition R) :
    StrictMonoOn (cost R) (Icc 0 (1 / R)) := by
  have h := zero_lt_one.trans hR
  apply increasing_to hR (by positivity)
  rw [score_right hR]
  exact div_nonneg hs (sq_nonneg _)

/-- An interior stationary point exists exactly in the mixed regime. -/
theorem stationary_iff (hR : 1 < R) :
    (∃ v ∈ Ioo (0 : ℝ) (1 / R), deriv (cost R) v = 0) ↔ 9 < R ∧ transition R < 0 := by
  have h := zero_lt_one.trans hR
  have hr := one_div_pos.mpr h
  have ht : score R 0 = R - 9 := by simp [score]
  constructor
  · rintro ⟨v, hv, he⟩
    have hz := (derivative_sign hR hv.1.le).2.1.mp he
    have hl := score_anti hR (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hv.1.le hv.1
    have hu := score_anti hR hv.1.le hr.le hv.2
    rw [hz, ht] at hl
    rw [score_right hR, hz] at hu
    exact ⟨sub_pos.mp hl, by simpa only [zero_mul] using (div_lt_iff₀ (by positivity : 0 < R ^ 2)).mp hu⟩
  · rintro ⟨hl, hu⟩
    have hc : Continuous (score R) := by unfold score; fun_prop
    have h₀ : 0 < score R 0 := ht.symm ▸ sub_pos.mpr hl
    have h₁ : score R (1 / R) < 0 := by
      rw [score_right hR]
      exact div_neg_of_neg_of_pos hu (by positivity)
    obtain ⟨v, hv, hz⟩ := intermediate_value_Ioo' hr.le hc.continuousOn
      (show (0 : ℝ) ∈ Ioo (score R (1 / R)) (score R 0) from ⟨h₁, h₀⟩)
    exact ⟨v, hv, (derivative_sign hR hv.1.le).2.1.mpr hz⟩

/-- Any interior stationary point is the unique strict global maximum. -/
theorem peak (hR : 1 < R) (ht : t ∈ Ioo (0 : ℝ) (1 / R)) (he : deriv (cost R) t = 0) :
    StrictMonoOn (cost R) (Icc 0 t) ∧ StrictAntiOn (cost R) (Icc t (1 / R)) ∧
    ∀ u ∈ Icc (0 : ℝ) (1 / R), u ≠ t → cost R u < cost R t := by
  have hz := (derivative_sign hR ht.1.le).2.1.mp he
  have hl := increasing_to hR ht.1.le hz.ge
  have hr := decreasing_from hR ht.1.le hz.le (1 / R)
  refine ⟨hl, hr, ?_⟩
  intro x hx hne
  rcases hne.lt_or_gt with h | h
  · exact hl ⟨hx.1, h.le⟩ ⟨ht.1.le, le_rfl⟩ h
  · exact hr ⟨le_rfl, ht.2.le⟩ ⟨h.le, hx.2⟩ h

/-- Strict comparison with the lower endpoint on every nonnegative subinterval. -/
theorem strict_endpoint (hR : 1 < R) {a b : ℝ} (ha : 0 ≤ a) (ht : a < t) (hu : t < b) :
    min (cost R a) (cost R b) < cost R t := by
  have hn := ha.trans ht.le
  rcases le_total 0 (score R t) with he | he
  · have h := increasing_to hR hn he
    exact (min_le_left _ _).trans_lt (h ⟨ha, ht.le⟩ ⟨hn, le_rfl⟩ ht)
  · have h := decreasing_from hR hn he b
    exact (min_le_right _ _).trans_lt (h ⟨le_rfl, hu.le⟩ ⟨hu.le, le_rfl⟩ hu)

/-- No interior cost can be as low as the smaller endpoint cost. -/
theorem interior_gt (hR : 1 < R) (ht : 0 < t) (hu : t < 1 / R) :
    min (cost R 0) (minimumCost R) < cost R t := by
  rw [← cost_right hR]
  exact strict_endpoint hR le_rfl ht hu

theorem no_local_min (hR : 1 < R) (ht : 0 < t) (hu : t < 1 / R) :
    ¬ IsLocalMinOn (cost R) (Ioc 0 (1 / R)) t := by
  intro h
  have h₀ : ∀ᶠ x in 𝓝 t, cost R t ≤ cost R x := h.isLocalMin (Ioc_mem_nhds ht hu)
  have hl : ∀ᶠ x in 𝓝[<] t, x ∈ Ioo 0 t ∧ cost R t ≤ cost R x :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht)).and (h₀.filter_mono nhdsWithin_le_nhds)
  have hr : ∀ᶠ x in 𝓝[>] t, x ∈ Ioo t (1 / R) ∧ cost R t ≤ cost R x :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT hu)).and (h₀.filter_mono nhdsWithin_le_nhds)
  obtain ⟨a, ha, hca⟩ := hl.exists
  obtain ⟨b, hb, hcb⟩ := hr.exists
  exact (strict_endpoint hR ha.1.le ha.2 hb.1).not_ge (le_min hca hcb)

/-! ### Infimum, attainment and the open end -/

/-- The excluded endpoint is approached from within the finite domain. -/
theorem limit_zero (hR : 1 < R) :
    Tendsto (cost R) (𝓝[>] 0) (𝓝 (cost R 0)) :=
  (cost_rate hR le_rfl).continuousAt.continuousWithinAt

theorem finite_lower (hR : 1 < R) (ht : 0 < t) (hu : t ≤ 1 / R) :
    min (cost R 0) (minimumCost R) ≤ cost R t := by
  rcases hu.eq_or_lt with he | he
  · rw [he, cost_right hR]
    exact min_le_right _ _
  · exact (interior_gt hR ht he).le

/-- The finite infimum is attained only at the right endpoint, including a tie. -/
theorem finite_eq_iff (hR : 1 < R) (ht : 0 < t) (hu : t ≤ 1 / R) :
    cost R t = min (cost R 0) (minimumCost R) ↔
      t = 1 / R ∧ minimumCost R ≤ cost R 0 := by
  rcases hu.eq_or_lt with he | he
  · rw [he, cost_right hR, eq_comm, min_eq_right_iff, and_iff_right rfl]
  · exact iff_of_false (interior_gt hR ht he).ne' (fun h => he.ne h.1)

/-- The smaller extended endpoint is the greatest lower bound of the finite costs. -/
theorem finite_glb (hR : 1 < R) :
    IsGLB (cost R '' Ioc 0 (1 / R)) (min (cost R 0) (minimumCost R)) := by
  have hp := one_div_pos.mpr (zero_lt_one.trans hR)
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact finite_lower hR hx.1 hx.2
  · intro b hb
    apply le_min
    · apply ge_of_tendsto (limit_zero hR)
      filter_upwards [Ioo_mem_nhdsGT hp] with x hx
      exact hb ⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩
    · exact hb ⟨1 / R, ⟨hp, le_rfl⟩, cost_right hR⟩

/-- There is no minimizing finite parameter when the limit cost is strictly smaller. -/
theorem finite_min_iff (hR : 1 < R) :
    (∃ v, IsLeast (cost R '' Ioc 0 (1 / R)) v) ↔ minimumCost R ≤ cost R 0 := by
  have hp := one_div_pos.mpr (zero_lt_one.trans hR)
  constructor
  · rintro ⟨v, hv⟩
    have he := hv.isGLB.unique (finite_glb hR)
    obtain ⟨x, hx, hxe⟩ := hv.1
    exact ((finite_eq_iff hR hx.1 hx.2).mp (hxe.trans he)).2
  · intro h
    refine ⟨minimumCost R, ⟨1 / R, ⟨hp, le_rfl⟩, cost_right hR⟩, ?_⟩
    rw [← min_eq_right h]
    exact (finite_glb hR).1

/-- The reciprocal parameter identifies exactly the finite scalar domain. -/
theorem reciprocal_iff (hR : 1 < R) {B : ℝ} :
    1 / B ∈ Ioc 0 (1 / R) ↔ R ≤ B := by
  have h := zero_lt_one.trans hR
  constructor
  · rintro ⟨hb, he⟩
    exact (one_div_le_one_div (one_div_pos.mp hb) h).mp he
  · intro hb
    exact ⟨one_div_pos.mpr (h.trans_le hb), one_div_le_one_div_of_le h hb⟩

/-- The compactified problem includes the extra endpoint when it is optimal. -/
theorem closed_eq_iff (hR : 1 < R) (ht : 0 ≤ t) (hu : t ≤ 1 / R) :
    cost R t = min (cost R 0) (minimumCost R) ↔
      (t = 0 ∧ cost R 0 ≤ minimumCost R) ∨
      (t = 1 / R ∧ minimumCost R ≤ cost R 0) := by
  rcases ht.eq_or_lt with he | he
  · subst t
    have hp := one_div_pos.mpr (zero_lt_one.trans hR)
    rw [eq_comm, min_eq_left_iff]
    simp only [hp.ne, false_and, or_false, true_and]
  · rw [finite_eq_iff hR he hu]
    simp only [he.ne', false_and, false_or]

/-- Finite equality in the original reciprocal coordinate. -/
theorem parameter_eq_iff (hR : 1 < R) {B : ℝ} (hb : R ≤ B) :
    cost R (1 / B) = min (cost R 0) (minimumCost R) ↔
      B = R ∧ minimumCost R ≤ cost R 0 := by
  have hf := (reciprocal_iff hR).mpr hb
  rw [finite_eq_iff hR hf.1 hf.2, one_div, one_div, inv_inj]

theorem limit_infty (hR : 1 < R) :
    Tendsto (fun B => cost R (1 / B)) atTop (𝓝 ((√2 - 1) * (1 + 1 / √R))) := by
  rw [← cost_zero hR]
  have hi : Tendsto (fun B : ℝ => 1 / B) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero
  exact (cost_rate hR le_rfl).continuousAt.tendsto.comp hi

/-- The decreasing regime ends at the horizontal derivative at zero. -/
theorem decreasing_iff (hR : 1 < R) :
    StrictAntiOn (cost R) (Icc 0 (1 / R)) ↔ R ≤ 9 := by
  refine ⟨?_, decreasing hR⟩
  intro h
  by_contra! hs
  have hp := one_div_pos.mpr (zero_lt_one.trans hR)
  have h₀ : (0 : ℝ) ∈ Icc 0 (1 / R) := ⟨le_rfl, hp.le⟩
  have h₁ : 1 / R ∈ Icc 0 (1 / R) := ⟨hp.le, le_rfl⟩
  rcases le_or_gt 0 (transition R) with he | he
  · exact (h h₀ h₁ hp).not_ge (increasing hR he h₀ h₁ hp).le
  · obtain ⟨v, hv, hd⟩ := (stationary_iff hR).mpr ⟨hs, he⟩
    have hi := (peak hR hv hd).2.2 0 h₀ hv.1.ne
    exact hi.not_ge (h h₀ ⟨hv.1.le, hv.2.le⟩ hv.1).le

/-- The increasing regime begins at the horizontal derivative at the finite endpoint. -/
theorem increasing_iff (hR : 1 < R) :
    StrictMonoOn (cost R) (Icc 0 (1 / R)) ↔ 0 ≤ transition R := by
  refine ⟨?_, increasing hR⟩
  intro h
  by_contra! hs
  have hp := one_div_pos.mpr (zero_lt_one.trans hR)
  have h₀ : (0 : ℝ) ∈ Icc 0 (1 / R) := ⟨le_rfl, hp.le⟩
  have h₁ : 1 / R ∈ Icc 0 (1 / R) := ⟨hp.le, le_rfl⟩
  rcases le_or_gt R 9 with he | he
  · exact (h h₀ h₁ hp).not_ge (decreasing hR he h₀ h₁ hp).le
  · obtain ⟨v, hv, hd⟩ := (stationary_iff hR).mpr ⟨he, hs⟩
    have hi := (peak hR hv hd).2.2 (1 / R) h₁ hv.2.ne'
    exact hi.not_ge (h ⟨hv.1.le, hv.2.le⟩ h₁ hv.2).le

#print axioms cost_zero
#print axioms cost_right
#print axioms derivative_sign
#print axioms score_anti
#print axioms score_right
#print axioms decreasing
#print axioms increasing
#print axioms stationary_iff
#print axioms peak
#print axioms strict_endpoint
#print axioms interior_gt
#print axioms no_local_min
#print axioms limit_zero
#print axioms finite_lower
#print axioms finite_eq_iff
#print axioms finite_glb
#print axioms finite_min_iff
#print axioms reciprocal_iff
#print axioms closed_eq_iff
#print axioms parameter_eq_iff
#print axioms limit_infty
#print axioms decreasing_iff
#print axioms increasing_iff

end

end OrbitIntermediate
