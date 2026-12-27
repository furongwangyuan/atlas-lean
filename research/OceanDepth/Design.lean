import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Where to put the middle depth

For three measurements with exact depths and uniform additive uncertainty
in wind transport, the worst-case amplification for the quadratic coefficient
is a rational function of the middle depth. Its unique minimizer lies between
the geometric and arithmetic means. A single signed perturbation then stays
in the unit error band at every depth in the entire measurement interval.
-/

open Set

namespace OceanDesign

variable {a b c x : ℝ}

/-- Positive numerator of the amplification factor. -/
noncomputable def numer (a c x : ℝ) : ℝ := (x + a) * (x + c)

/-- Denominator on the open depth interval. -/
noncomputable def denom (a c x : ℝ) : ℝ := (x - a) * (c - x) * ((a + c) * x + a * c)

/-- Worst-case coefficient error per unit of wind error. -/
noncomputable def gain (a c x : ℝ) : ℝ := numer a c x / denom a c x

/-- Polynomial equation selecting the interior design. -/
noncomputable def equation (a c x : ℝ) : ℝ :=
  2 * (x^2 - a*c) * ((a + c) * x + a*c) - numer a c x * ((x - a) * (c - x))

private theorem denom_pos (ha : 0 < a) (hx : x ∈ Ioo a c) : 0 < denom a c x := by
  have h₁ := sub_pos.mpr hx.1
  have h₂ := sub_pos.mpr hx.2
  have h₃ := ha.trans hx.1
  have h₄ := h₃.trans hx.2
  unfold denom
  positivity

private theorem numer_pos (ha : 0 < a) (hx : x ∈ Ioo a c) : 0 < numer a c x := by
  have h₁ := ha.trans hx.1
  have h₂ := h₁.trans hx.2
  unfold numer
  positivity

/-- An interior solution between the geometric and arithmetic means. -/
theorem equation_exists (ha : 0 < a) (hac : a < c) :
    ∃ b ∈ Ioo a c, Real.sqrt (a*c) < b ∧ b < (a+c)/2 ∧ equation a c b = 0 := by
  have hc := ha.trans hac
  have hs := Real.sq_sqrt (mul_pos ha hc).le
  have hn := Real.sqrt_nonneg (a*c)
  have h₁ : a < Real.sqrt (a*c) := by
    nlinarith [mul_lt_mul_of_pos_left hac ha]
  have h₂ : Real.sqrt (a*c) < (a+c)/2 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hac)]
  have h₃ : (a+c)/2 < c := by linarith
  have hl : equation a c (Real.sqrt (a*c)) < 0 := by
    unfold equation
    rw [hs, sub_self, mul_zero, zero_mul, zero_sub]
    exact neg_neg_of_pos (mul_pos (numer_pos ha ⟨h₁, h₂.trans h₃⟩)
      (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₂.trans h₃))))
  have hr : 0 < equation a c ((a+c)/2) := by
    have he : equation a c ((a+c)/2) =
        ((c-a)/2)^2 * (((a+c)/2)^2 + a*c) := by
      unfold equation numer
      ring
    rw [he]
    have h := sub_pos.mpr hac
    positivity
  have hcont : Continuous (equation a c) := by
    unfold equation numer
    fun_prop
  obtain ⟨y, hy, he⟩ := intermediate_value_Ioo h₂.le hcont.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨hl, hr⟩)
  exact ⟨y, ⟨h₁.trans hy.1, hy.2.trans h₃⟩, hy.1, hy.2, he⟩

/-- A double-root factorization avoids dividing by an endpoint distance. -/
theorem certificate (h : equation a c b = 0) (x : ℝ) :
    b^2 * (numer a c x * denom a c b - numer a c b * denom a c x) =
    (x-b)^2 * ((a+c) * b^2 * x * numer a c b +
      a*c * (denom a c b + a*c * numer a c b)) := by
  have aux : b^2 * (numer a c x * denom a c b - numer a c b * denom a c x) =
      (x-b)^2 * ((a+c) * b^2 * x * numer a c b +
      a*c * (denom a c b + a*c * numer a c b)) +
      b * (a+c) * x * (x-b) * equation a c b := by
    unfold equation numer denom
    ring
  rwa [h, mul_zero, add_zero] at aux

/-- Any interior zero is a strict global minimizer. -/
theorem strict_min (ha : 0 < a) (hb : b ∈ Ioo a c) (h : equation a c b = 0)
    (hx : x ∈ Ioo a c) (hne : x ≠ b) : gain a c b < gain a c x := by
  have db := denom_pos ha hb
  have nb := numer_pos ha hb
  have bx := ha.trans hb.1
  have xx := ha.trans hx.1
  have cc := xx.trans hx.2
  have sq : 0 < (x-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hh : 0 < b^2 * (numer a c x * denom a c b - numer a c b * denom a c x) := by
    rw [certificate h]
    exact mul_pos sq (by positivity)
  rw [gain, gain, div_lt_div_iff₀ db (denom_pos ha hx)]
  exact sub_pos.mp (pos_of_mul_pos_right hh (sq_nonneg b))

/-- There is exactly one such experimental depth. -/
theorem optimal_depth (ha : 0 < a) (hac : a < c) :
    ∃! b, b ∈ Ioo a c ∧ Real.sqrt (a*c) < b ∧ b < (a+c)/2 ∧
      equation a c b = 0 ∧ ∀ x ∈ Ioo a c, x ≠ b → gain a c b < gain a c x := by
  obtain ⟨b, hb, hl, hu, he⟩ := equation_exists ha hac
  refine ⟨b, ⟨hb, hl, hu, he, fun _ => strict_min ha hb he⟩, ?_⟩
  rintro y ⟨hy, _, _, _, hm⟩
  by_contra hne
  exact (strict_min ha hb he hy hne).not_ge (hm b hb (Ne.symm hne)).le

/-- Perturb the wind by this function. The three coefficients of x², x,
and -1/x give the simultaneous signed errors from the inverse formulas. -/
noncomputable def perturbation (a c b x : ℝ) : ℝ :=
  (x^2 + a*c - gain a c b * denom a c x) / ((a+c)*x)

/-- The perturbation alternates at the three observations. -/
theorem alternation (ha : 0 < a) (hb : b ∈ Ioo a c) :
    perturbation a c b a = 1 ∧ perturbation a c b b = -1 ∧
      perturbation a c b c = 1 := by
  have hp := ha.trans hb.1
  have hc := hp.trans hb.2
  constructor
  · rw [perturbation, div_eq_iff (by positivity)]
    unfold denom
    ring
  constructor
  · rw [perturbation, div_eq_iff (by positivity), gain,
      div_mul_cancel₀ _ (denom_pos ha hb).ne']
    unfold numer
    ring
  · rw [perturbation, div_eq_iff (by positivity)]
    unfold denom
    ring

/-- No additional measured depth can detect a larger perturbation within
the stated interval. -/
theorem band (ha : 0 < a) (hb : b ∈ Ioo a c) (h : equation a c b = 0)
    (hx : x ∈ Icc a c) : |perturbation a c b x| ≤ 1 := by
  rcases hx.1.eq_or_lt with hax | hax
  · rw [← hax, (alternation ha hb).1, abs_one]
  rcases hx.2.eq_or_lt with hxc | hxc
  · rw [hxc, (alternation ha hb).2.2, abs_one]
  have xx := ha.trans hax
  have cc := xx.trans hxc
  have hpos : 0 < (a+c)*x := by positivity
  have hd := denom_pos ha (show x ∈ Ioo a c from ⟨hax, hxc⟩)
  have hg : 0 < gain a c b := div_pos (numer_pos ha hb) (denom_pos ha hb)
  have hm : gain a c b * denom a c x ≤ numer a c x := by
    apply (le_div_iff₀ hd).mp
    rcases eq_or_ne x b with hxb | hxb
    · subst x
      exact le_rfl
    exact (strict_min ha hb h ⟨hax, hxc⟩ hxb).le
  rw [perturbation, abs_le, le_div_iff₀ hpos, div_le_iff₀ hpos]
  unfold numer at hm
  constructor
  · linarith only [hm]
  · linarith only [mul_pos hg hd, mul_pos (sub_pos.mpr hax) (sub_pos.mpr hxc)]

#print axioms OceanDesign.equation_exists
#print axioms OceanDesign.certificate
#print axioms OceanDesign.strict_min
#print axioms OceanDesign.optimal_depth
#print axioms OceanDesign.alternation
#print axioms OceanDesign.band

end OceanDesign
