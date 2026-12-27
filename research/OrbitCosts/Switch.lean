import Intermediate

/-!
# Finite crossover in the normalized intermediate-parameter model

The compactified interval runs from zero to 1/R. Its right endpoint
already has the two-impulse minimum cost. A switch is a second equality
strictly inside this interval. All comparisons refer to the scalar model.
-/

namespace OrbitSwitch

open PhyslibExt.Mechanics.NormalizedTwoImpulse (minimumCost)
open OrbitIntermediate Real Set

variable {R s t a b B : ℝ}

/-- An interior equality, excluding both the limit at zero and the automatic right endpoint. -/
def IsSwitch (R s : ℝ) : Prop :=
  s ∈ Ioo (0 : ℝ) (1/R) ∧ cost R s = minimumCost R

private lemma cheaper (hR : 1 < R) (hs : IsSwitch R s) (ht : 0 ≤ t) (hts : t < s) :
    cost R t < minimumCost R := by
  have h := strict_endpoint hR ht hts hs.1.2
  rw [cost_right hR, hs.2] at h
  exact lt_of_not_ge fun hn => h.not_ge (le_min hn le_rfl)

private lemma dearer (hR : 1 < R) (hs : IsSwitch R s) (hst : s < t) (ht : t < 1/R) :
    minimumCost R < cost R t := by
  have h := strict_endpoint hR hs.1.1.le hst ht
  rwa [cost_right hR, hs.2, min_self] at h

/-- The switch determines the strict comparisons throughout the open interval. -/
theorem comparison (hR : 1 < R) (hs : IsSwitch R s) (ht : t ∈ Ioo (0 : ℝ) (1/R)) :
    (cost R t < minimumCost R ↔ t < s) ∧
    (cost R t = minimumCost R ↔ t = s) ∧
    (minimumCost R < cost R t ↔ s < t) := by
  rcases lt_trichotomy t s with h | h | h
  · have hl := cheaper hR hs ht.1.le h
    exact ⟨iff_of_true hl h, iff_of_false hl.ne h.ne, iff_of_false hl.not_gt h.not_gt⟩
  · subst t
    rw [hs.2]
    simp
  · have hu := dearer hR hs h ht.2
    exact ⟨iff_of_false hu.not_gt h.not_gt, iff_of_false hu.ne' h.ne', iff_of_true hu h⟩

/-- Any two interior equalities coincide. -/
theorem unique_switch (hR : 1 < R) (hs : IsSwitch R s) (ht : IsSwitch R t) : t = s :=
  (comparison hR hs ht.1).2.1.mp ht.2

/-- A strict bracket on the cost difference certifies an interior equality. -/
theorem switch_of_bracket (hR : 1 < R) (ha : 0 ≤ a) (hb : b ≤ 1/R) (hab : a ≤ b)
    (hl : cost R a < minimumCost R) (hu : minimumCost R < cost R b) :
    ∃ s ∈ Ioo a b, IsSwitch R s := by
  have hc : ContinuousOn (cost R) (Icc a b) := by
    intro x hx
    have hp := zero_lt_one.trans hR
    have hx' := ha.trans hx.1
    apply ContinuousAt.continuousWithinAt
    unfold cost
    fun_prop (disch := positivity)
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo hab hc
    (show minimumCost R ∈ Ioo _ _ from ⟨hl,hu⟩)
  exact ⟨s,hs,⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩,he⟩

private lemma above_nine (hR : 1 < R) (hgap : cost R 0 < minimumCost R) : 9 < R := by
  by_contra! hl
  have hp := one_div_pos.mpr (zero_lt_one.trans hR)
  have h := decreasing hR hl ⟨le_rfl,hp.le⟩ ⟨hp.le,le_rfl⟩ hp
  rw [cost_right hR] at h
  exact h.not_ge hgap.le

/-- An interior switch forces the strict endpoint gap and negative transition sign. -/
theorem necessary (hR : 1 < R) (hs : IsSwitch R s) :
    cost R 0 < minimumCost R ∧ transition R < 0 := by
  refine ⟨cheaper hR hs le_rfl hs.1.1, ?_⟩
  by_contra! hn
  have h := increasing hR hn (Ioo_subset_Icc_self hs.1)
    ⟨hs.1.1.le.trans hs.1.2.le,le_rfl⟩ hs.1.2
  rw [hs.2, cost_right hR] at h
  exact lt_irrefl _ h

/-- The lower open-end cost and decreasing right branch force exactly one interior switch. -/
theorem existsUnique_switch (hR : 1 < R) (hgap : cost R 0 < minimumCost R)
    (hsg : transition R < 0) : ∃! s, IsSwitch R s := by
  obtain ⟨v,hv,hd⟩ := (stationary_iff hR).mpr ⟨above_nine hR hgap,hsg⟩
  have hm := (peak hR hv hd).2.2 (1/R) ⟨hv.1.le.trans hv.2.le,le_rfl⟩ hv.2.ne'
  rw [cost_right hR] at hm
  obtain ⟨s,_,hs⟩ := switch_of_bracket hR le_rfl hv.2.le hv.1.le hgap hm
  exact ⟨s,hs,fun _ => unique_switch hR hs⟩

/-- Exact criterion for an interior crossover, including the two strict boundary tests. -/
theorem switch_iff (hR : 1 < R) :
    (∃! s, IsSwitch R s) ↔ cost R 0 < minimumCost R ∧ transition R < 0 := by
  constructor
  · rintro ⟨s,hs,_⟩
    exact necessary hR hs
  · rintro ⟨hl,hu⟩
    exact existsUnique_switch hR hl hu

/-- The crossing is transverse. It always precedes the stationary point in t. -/
theorem crossing_rate (hR : 1 < R) (hs : IsSwitch R s) :
    0 < deriv (cost R) s := by
  obtain ⟨hl,hu⟩ := necessary hR hs
  obtain ⟨v,hv,hd⟩ := (stationary_iff hR).mpr ⟨above_nine hR hl,hu⟩
  have hlt : s < v := by
    by_contra! hn
    have h := (peak hR hv hd).2.1 ⟨hn,hs.1.2.le⟩ ⟨hv.2.le,le_rfl⟩ hs.1.2
    rw [cost_right hR, hs.2] at h
    exact lt_irrefl _ h
  exact (derivative_sign hR hs.1.1.le).1.mpr
    (((derivative_sign hR hv.1.le).2.1.mp hd).symm.trans_lt
      (score_anti hR hs.1.1.le hv.1.le hlt))

/-- In the reciprocal coordinate the more favorable side is above the switch. -/
theorem reciprocal_comparison (hR : 1 < R) (hs : IsSwitch R s) (hB : R < B) :
    (cost R (1/B) < minimumCost R ↔ 1/s < B) ∧
    (cost R (1/B) = minimumCost R ↔ B = 1/s) ∧
    (minimumCost R < cost R (1/B) ↔ B < 1/s) := by
  have hp := zero_lt_one.trans hR
  have hb := hp.trans hB
  have ht : 1/B ∈ Ioo (0 : ℝ) (1/R) :=
    ⟨one_div_pos.mpr hb, one_div_lt_one_div_of_lt hp hB⟩
  obtain ⟨ha,he,hc⟩ := comparison hR hs ht
  have hq := one_div_pos.mpr hs.1.1
  refine ⟨ha.trans ?_,he.trans ?_,hc.trans ?_⟩
  · simpa only [one_div_one_div] using one_div_lt_one_div hb hq
  · simp only [one_div]
    exact inv_eq_iff_eq_inv
  · simpa only [one_div_one_div] using one_div_lt_one_div hq hb

/-- Including the finite right endpoint adds precisely one equality. -/
theorem finite_equalities (hR : 1 < R) (hs : IsSwitch R s) (ht : t ∈ Ioc (0 : ℝ) (1/R)) :
    cost R t = minimumCost R ↔ t = s ∨ t = 1/R := by
  rcases ht.2.eq_or_lt with h | h
  · rw [h,cost_right hR]
    simp
  · rw [(comparison hR hs ⟨ht.1,h⟩).2.1, or_iff_left h.ne]

/-! ### A rational certificate at R = 12 -/

private noncomputable def unit : ℝ := 1 / 10^25

private lemma compare_squares {x y : ℝ} (hy : 0 ≤ y) (h : x^2 < y^2) : x < y :=
  lt_of_not_ge fun hn => h.not_ge (pow_le_pow_left₀ hy hn 2)

private lemma enclose (t a b : ℝ) (h : 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧
    a^2 < (1-t)^2*(2/(1+t)) ∧ (1-t)^2*(2/(1+t)) < (a+unit)^2 ∧
    b^2 < (2/12)*(1+12*t) ∧ (2/12)*(1+12*t) < (b+unit)^2) :
    a+b < cost 12 t + 1 + 1/√12 ∧ cost 12 t + 1 + 1/√12 < a+b+2*unit := by
  obtain ⟨ht,hu,ha,hb,hal,hau,hbl,hbu⟩ := h
  have he : 0 < unit := by unfold unit; positivity
  have hp : 0 ≤ 1-t := sub_nonneg.mpr hu
  have ha' : ((1-t)*√(2/(1+t)))^2 = (1-t)^2*(2/(1+t)) := by
    rw [mul_pow, sq_sqrt (by positivity)]
  have hb' : (√(2/12)*√(1+12*t))^2 = (2/12)*(1+12*t) := by
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  rw [← ha'] at hal hau
  rw [← hb'] at hbl hbu
  have h₁ := compare_squares (by positivity) hal
  have h₂ := compare_squares (by positivity) hau
  have h₃ := compare_squares (by positivity) hbl
  have h₄ := compare_squares (by positivity) hbu
  unfold cost
  exact ⟨by linarith only [h₁,h₃], by linarith only [h₂,h₄]⟩

private lemma right_check :
    1.2455047375590553256718521 + 0.5773502691896257645091487 <
      cost 12 (1/12) + 1 + 1/√12 ∧
    cost 12 (1/12) + 1 + 1/√12 <
      1.2455047375590553256718521 + 0.5773502691896257645091487 + 2*unit :=
  enclose _ _ _ (by norm_num [unit])

private lemma left_check : cost 12 0.0012257602081063973707 < minimumCost 12 := by
  have h := (enclose 0.0012257602081063973707 1.4116151897527104028289299
    0.4112398169959706873520596 (by norm_num [unit])).2
  rw [← cost_right (show (1:ℝ) < 12 by norm_num)]
  have hc := h.trans (lt_trans (by norm_num [unit]) right_check.1)
  exact lt_of_add_lt_add_right (lt_of_add_lt_add_right hc)

private lemma upper_check : minimumCost 12 < cost 12 0.0012257602081063973708 := by
  have h := (enclose 0.0012257602081063973708 1.4116151897527104028287181
    0.4112398169959706873523027 (by norm_num [unit])).1
  rw [← cost_right (show (1:ℝ) < 12 by norm_num)]
  have hc := right_check.2.trans (lt_trans (by norm_num [unit]) h)
  exact lt_of_add_lt_add_right (lt_of_add_lt_add_right hc)

/-- The exact comparison at two rational test points certifies an interior switch at twelve. -/
theorem switch_twelve : ∃! s, IsSwitch 12 s := by
  obtain ⟨s,_,hs⟩ := switch_of_bracket (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) left_check upper_check
  exact ⟨s,hs,fun _ => unique_switch (by norm_num) hs⟩

/-- The reciprocal-coordinate switch is enclosed in an interval of width 10⁻²². -/
theorem twelve_bracket (hs : IsSwitch 12 s) :
    0.0012257602081063973707 < s ∧ s < 0.0012257602081063973708 := by
  have hR : (1:ℝ) < 12 := by norm_num
  exact ⟨(comparison hR hs (t := 0.0012257602081063973707) (by constructor <;> norm_num)).1.mp
      left_check,
    (comparison hR hs (t := 0.0012257602081063973708) (by constructor <;> norm_num)).2.2.mp
      upper_check⟩

/-- The corresponding dimensionless parameter is enclosed by reversing the reciprocal bounds. -/
theorem twelve_reciprocal (hs : IsSwitch 12 s) :
    815.8202504752861664 < 1/s ∧ 1/s < 815.8202504752861666 := by
  obtain ⟨hl,hu⟩ := twelve_bracket hs
  exact ⟨lt_trans (by norm_num) (one_div_lt_one_div_of_lt hs.1.1 hu),
    (one_div_lt_one_div_of_lt (by norm_num) hl).trans (by norm_num)⟩

end OrbitSwitch

#print axioms OrbitSwitch.comparison
#print axioms OrbitSwitch.unique_switch
#print axioms OrbitSwitch.switch_of_bracket
#print axioms OrbitSwitch.necessary
#print axioms OrbitSwitch.existsUnique_switch
#print axioms OrbitSwitch.switch_iff
#print axioms OrbitSwitch.crossing_rate
#print axioms OrbitSwitch.reciprocal_comparison
#print axioms OrbitSwitch.finite_equalities
#print axioms OrbitSwitch.switch_twelve
#print axioms OrbitSwitch.twelve_bracket
#print axioms OrbitSwitch.twelve_reciprocal
