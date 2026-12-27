import Intermediate
import Crossing

/-!
# Quantitative approximation of the open endpoint

Rationalization gives an exact two-term formula and global, signed
remainder bounds for the idealized scalar cost. The expansion also
describes the unattained infimum above the crossover.
-/

namespace OrbitLimitRate

open Real Set Filter Topology
open OrbitIntermediate OrbitCrossing
open PhyslibExt.Mechanics.NormalizedTwoImpulse (minimumCost)

noncomputable section

variable {R t B : ℝ}

/-- Coefficient of the reciprocal parameter. -/
def linear (R : ℝ) : ℝ := √2 / 2 * (√R - 3)

/-- Coefficient of the squared reciprocal parameter. -/
def quadratic (R : ℝ) : ℝ := √2 / 8 * (7 - R*√R)

private def f (s : ℝ) : ℝ := (3*s+4) / (2*s*(s+1)^2)

private def g (s : ℝ) : ℝ := 1 / (2*(s+1)^2)

/-- Continuous coefficient of the exact quadratic remainder at zero. -/
def correction (R t : ℝ) : ℝ :=
  √2 * (f (√(1+t)) - R*√R*g (√(1+R*t)))

private lemma first_root (ht : 0 ≤ t) :
    (1-t)/√(1+t) = 1 - 3*t/2 + t^2*f (√(1+t)) := by
  let s := √(1+t)
  have hs : 0 < s := by unfold s; positivity
  have he : t = s^2-1 := by unfold s; rw [sq_sqrt (by positivity)]; ring
  change (1-t)/s = 1 - 3*t/2 + t^2*f s
  rw [he]
  unfold f
  field_simp
  ring

private lemma second_root (ht : 0 ≤ t) :
    √(1+t) = 1 + t/2 - t^2*g (√(1+t)) := by
  let s := √(1+t)
  have hs : 0 < s := by unfold s; positivity
  have he : t = s^2-1 := by unfold s; rw [sq_sqrt (by positivity)]; ring
  change s = 1 + t/2 - t^2*g s
  rw [he]
  unfold g
  field_simp
  ring

/-- Exact expansion on the entire nonnegative half-line. -/
theorem expansion (hR : 1 < R) (ht : 0 ≤ t) :
    cost R t - limitCost R = linear R*t + correction R t*t^2 := by
  have hr := zero_lt_one.trans hR
  have hs : 0 < √R := by positivity
  have he : √2 / √R * √(1+R*t) =
      √2 / √R + √2*√R*t/2 - √2*R*√R*t^2*g (√(1+R*t)) := by
    conv_lhs => rw [second_root (mul_nonneg hr.le ht)]
    field_simp
    rw [sq_sqrt hr.le]
    ring
  unfold cost limitCost linear correction
  rw [sqrt_div' 2 (by positivity : 0 ≤ 1+t), sqrt_div' 2 hr.le, he,
    show (1-t)*(√2/√(1+t)) = √2*((1-t)/√(1+t)) by ring, first_root ht]
  ring

/-- Explicit value after the exact remainder is continued to the origin. -/
theorem correction_zero (R : ℝ) : correction R 0 = quadratic R := by
  unfold correction f g quadratic
  rw [mul_zero, add_zero, sqrt_one]
  ring

private lemma correction_continuous (R : ℝ) : ContinuousAt (correction R) 0 := by
  unfold correction f g
  fun_prop (disch := norm_num)

private lemma root_ge_one (ht : 0 ≤ t) : 1 ≤ √(1+t) := by
  simpa only [sqrt_one] using sqrt_le_sqrt (le_add_of_nonneg_right ht : 1 ≤ 1+t)

private lemma f_bounds {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ f s ∧ f s ≤ 7/8 ∧ 7/8 - 11/16*(s^2-1) ≤ f s := by
  have hp := zero_lt_one.trans_le hs
  unfold f
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_,
    (le_div_iff₀ (by positivity)).mpr ?_⟩
  · linarith only [mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ 7*s^2+21*s+16 by positivity)]
  · linarith only [mul_nonneg (sq_nonneg (s-1))
      (show 0 ≤ 11*s^3+44*s^2+63*s+32 by positivity)]

private lemma g_bounds {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ g s ∧ g s ≤ 1/8 ∧ 1/8 - (s^2-1)/16 ≤ g s := by
  have hp := zero_lt_one.trans_le hs
  unfold g
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_,
    (le_div_iff₀ (by positivity)).mpr ?_⟩
  · linarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s+3 by positivity)]
  · linarith only [mul_nonneg (sq_nonneg (s-1))
      (show 0 ≤ s^2+4*s+5 by positivity)]

/-- Global one-sided bounds after subtracting the linear term. -/
theorem quadratic_bounds (hR : 1 < R) (ht : 0 ≤ t) :
    -(√2*R*√R/8)*t^2 ≤ cost R t - limitCost R - linear R*t ∧
    cost R t - limitCost R - linear R*t ≤ (7*√2/8)*t^2 := by
  have hr := zero_lt_one.trans hR
  obtain ⟨hf, hf', _⟩ := f_bounds (root_ge_one ht)
  obtain ⟨hg, hg', _⟩ := g_bounds (root_ge_one (mul_nonneg hr.le ht))
  have ha : 0 ≤ √2*R*√R := by positivity
  rw [expansion hR ht, add_sub_cancel_left]
  unfold correction
  constructor <;> apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
  · linarith only [mul_nonneg (Real.sqrt_nonneg 2) hf,
      mul_le_mul_of_nonneg_left hg' ha]
  · linarith only [mul_le_mul_of_nonneg_left hf' (Real.sqrt_nonneg 2), mul_nonneg ha hg]

/-- A uniform cubic remainder for the entire half-line t ≥ 0. -/
theorem cubic_bounds (hR : 1 < R) (ht : 0 ≤ t) :
    -(11*√2/16)*t^3 ≤ cost R t - limitCost R - linear R*t - quadratic R*t^2 ∧
    cost R t - limitCost R - linear R*t - quadratic R*t^2 ≤ (√2*R^2*√R/16)*t^3 := by
  have hr := zero_lt_one.trans hR
  obtain ⟨_, hf, hf'⟩ := f_bounds (root_ge_one ht)
  obtain ⟨_, hg, hg'⟩ := g_bounds (root_ge_one (mul_nonneg hr.le ht))
  rw [sq_sqrt (by positivity), add_sub_cancel_left] at hf' hg'
  have ha : 0 ≤ √2*R*√R := by positivity
  have hl : -(11*√2/16)*t ≤ correction R t - quadratic R := by
    unfold correction quadratic
    linarith only [mul_le_mul_of_nonneg_left hf' (Real.sqrt_nonneg 2),
      mul_le_mul_of_nonneg_left hg ha]
  have hu : correction R t - quadratic R ≤ (√2*R^2*√R/16)*t := by
    unfold correction quadratic
    linarith only [mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg 2),
      mul_le_mul_of_nonneg_left hg' ha]
  rw [expansion hR ht]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg t)]
  · linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg t)]

private lemma inv_limit : Tendsto (fun B : ℝ => 1/B) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero

private lemma correction_limit (R : ℝ) :
    Tendsto (fun B : ℝ => correction R (1/B)) atTop (𝓝 (quadratic R)) := by
  rw [← correction_zero]
  exact (correction_continuous R).tendsto.comp inv_limit

/-- Exact large-parameter coefficient of the gap. -/
theorem first_limit (hR : 1 < R) :
    Tendsto (fun B : ℝ => B * (cost R (1/B) - limitCost R)) atTop
      (𝓝 (√2/2 * (√R-3))) := by
  have h := (tendsto_const_nhds (x := linear R)).add ((correction_limit R).mul inv_limit)
  rw [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [expansion hR (by positivity : 0 ≤ 1/B)]
  field_simp

/-- The next coefficient determines the first nonzero power in the
exceptional case where the reciprocal term vanishes. -/
theorem second_limit (hR : 1 < R) :
    Tendsto (fun B : ℝ => B^2 * (cost R (1/B) - limitCost R - linear R/B)) atTop
      (𝓝 (quadratic R)) := by
  apply (correction_limit R).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [expansion hR (by positivity : 0 ≤ 1/B)]
  field_simp
  ring

/-- At R = 9 the gap is negative to leading order, with quadratic decay. -/
theorem nine_limit :
    Tendsto (fun B : ℝ => B^2 * (cost 9 (1/B) - limitCost 9)) atTop
      (𝓝 (-(5*√2/2))) := by
  have hs : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hl : linear 9 = 0 := by rw [linear, hs, sub_self, mul_zero]
  have hq : quadratic 9 = -(5*√2/2) := by rw [quadratic, hs]; ring
  simpa only [hl, zero_div, sub_zero, hq] using second_limit (by norm_num : (1 : ℝ) < 9)

/-- Positive leading coefficient for every ratio above the crossover. -/
theorem linear_pos (hR : crossover < R) : 0 < linear R := by
  have hr := crossover_gt_one.trans hR
  have hp := zero_lt_one.trans hr
  have h₉ : 9 < R := by linarith only [crossover_bracket.1, hR]
  have hs : 3 < √R := by nlinarith only [Real.sq_sqrt hp.le, Real.sqrt_nonneg R, h₉]
  exact mul_pos (by positivity) (sub_pos.mpr hs)

/-- The positive reciprocal term is asymptotically exact above the crossover. -/
theorem relative_limit (hR : crossover < R) :
    Tendsto (fun B : ℝ => (cost R (1/B) - limitCost R)/(linear R/B)) atTop (𝓝 1) := by
  have h : Tendsto (fun B : ℝ => B*(cost R (1/B)-limitCost R)/linear R) atTop
      (𝓝 (linear R/linear R)) :=
    (first_limit (crossover_gt_one.trans hR)).div_const _
  rw [div_self (linear_pos hR).ne'] at h
  apply h.congr'
  filter_upwards with B
  rw [div_div_eq_mul_div, mul_comm]

private lemma correction_neg (hR : 9 ≤ R) (ht : 0 ≤ t) (hu : t ≤ 1/R) :
    correction R t ≤ -(13*√2/16) := by
  have hr : 0 < R := by linarith only [hR]
  have hs : 3 ≤ √R := by nlinarith only [Real.sq_sqrt hr.le, Real.sqrt_nonneg R, hR]
  have ha : 27 ≤ R*√R := by
    have h := mul_le_mul hR hs (by norm_num) hr.le
    linarith only [h]
  have hc := (le_div_iff₀ hr).mp hu
  have hf := (f_bounds (root_ge_one ht)).2.1
  have hg := (g_bounds (root_ge_one (mul_nonneg hr.le ht))).2.2
  rw [sq_sqrt (by positivity), add_sub_cancel_left] at hg
  have hi : 1/16 ≤ g (√(1+R*t)) := by linarith only [hg, hc]
  have hk := mul_le_mul ha hi (by norm_num) (by positivity)
  have hm : f (√(1+t)) - R*√R*g (√(1+R*t)) ≤ -(13/16) := by
    linarith only [hf, hk]
  unfold correction
  linarith only [mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg 2)]

/-- On the full original domain for R ≥ 9 the reciprocal term is a strict
upper bound. Its excess is between two positive multiples of B⁻². -/
theorem finite_sandwich (hR : 9 ≤ R) (hB : R ≤ B) :
    linear R/B - (√2*R*√R/8)/B^2 ≤ cost R (1/B) - limitCost R ∧
    cost R (1/B) - limitCost R ≤ linear R/B - (13*√2/16)/B^2 := by
  have hr : 1 < R := by linarith only [hR]
  obtain ⟨ht, hu⟩ := (reciprocal_iff hr).mpr hB
  have hl := (quadratic_bounds hr ht.le).1
  have hh := mul_le_mul_of_nonneg_right (correction_neg hR ht.le hu) (sq_nonneg (1/B))
  have he := expansion hr ht.le
  simp only [div_pow, one_pow, mul_one_div, neg_div] at hl hh he
  constructor
  · linarith only [hl]
  · linarith only [hh, he]

/-- Every finite member lies strictly between the limiting cost and its
first-order approximation in the unattained regime. -/
theorem finite_gap (hR : crossover < R) (hB : R ≤ B) :
    0 < cost R (1/B) - limitCost R ∧
    cost R (1/B) - limitCost R < linear R/B := by
  have hr := crossover_gt_one.trans hR
  have h₉ : 9 ≤ R := by linarith only [crossover_bracket.1, hR]
  have hp := (zero_lt_one.trans hr).trans_le hB
  have hc := (cost_signs hr).2.2.mpr hR
  have hz : cost R 0 = limitCost R := cost_zero hr
  have hm : min (cost R 0) (minimumCost R) = limitCost R := by
    rw [hz, min_eq_left hc.le]
  obtain ⟨ht, hu⟩ := (reciprocal_iff hr).mpr hB
  constructor
  · have hl := finite_lower hr ht hu
    rw [hm] at hl
    apply sub_pos.mpr (lt_of_le_of_ne hl ?_)
    intro he
    have hh := (parameter_eq_iff hr hB).mp (he.symm.trans hm.symm)
    exact hc.not_ge (hh.2.trans_eq hz)
  · exact (finite_sandwich h₉ hB).2.trans_lt (sub_lt_self _ (by positivity))

/-- In the original B coordinate the limiting value is the infimum and
is never attained above the crossover. -/
theorem unattained (hR : crossover < R) :
    IsGLB ((fun B : ℝ => cost R (1/B)) '' Ici R) (limitCost R) ∧
    limitCost R ∉ (fun B : ℝ => cost R (1/B)) '' Ici R := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact (sub_pos.mp (finite_gap hR hB).1).le
  · intro b hb
    apply ge_of_tendsto (limit_infty (crossover_gt_one.trans hR))
    filter_upwards [eventually_ge_atTop R] with B hB
    exact hb ⟨B, hB, rfl⟩
  · rintro ⟨B, hB, he⟩
    exact (sub_pos.mp (finite_gap hR hB).1).ne' he

/-- The first-order coefficient is the least possible constant in a
global reciprocal upper bound over all B ≥ R above the crossover. -/
theorem optimal_coefficient (hR : crossover < R) (c : ℝ) :
    (∀ B : ℝ, R ≤ B → cost R (1/B) - limitCost R ≤ c/B) ↔ linear R ≤ c := by
  have hr := crossover_gt_one.trans hR
  constructor
  · intro h
    apply le_of_tendsto (first_limit hr)
    filter_upwards [eventually_ge_atTop R] with B hB
    rw [mul_comm]
    exact (le_div_iff₀ ((zero_lt_one.trans hr).trans_le hB)).mp (h B hB)
  · intro h B hB
    exact (finite_gap hR hB).2.le.trans
      (div_le_div_of_nonneg_right h ((zero_lt_one.trans hr).trans_le hB).le)

end

end OrbitLimitRate

#print axioms OrbitLimitRate.expansion
#print axioms OrbitLimitRate.correction_zero
#print axioms OrbitLimitRate.quadratic_bounds
#print axioms OrbitLimitRate.cubic_bounds
#print axioms OrbitLimitRate.first_limit
#print axioms OrbitLimitRate.second_limit
#print axioms OrbitLimitRate.nine_limit
#print axioms OrbitLimitRate.linear_pos
#print axioms OrbitLimitRate.relative_limit
#print axioms OrbitLimitRate.finite_sandwich
#print axioms OrbitLimitRate.finite_gap
#print axioms OrbitLimitRate.unattained
#print axioms OrbitLimitRate.optimal_coefficient
