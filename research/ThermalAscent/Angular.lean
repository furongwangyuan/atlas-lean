import Errors
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sharp angular stability from three thermal radii

A finite trigonometric secant bound remains valid at zero frequency.
The algebraic estimates compare two separately admissible data triples.
-/

open Real ThermalInversion

namespace ThermalAngular

noncomputable section

variable {x y z w p q r i u P Q R j v δ : ℝ}

/-- Angle in radians per sampling interval. -/
def angle (z : ℝ) : ℝ := arccos ((z-1)/2)

private lemma half_cos (h : 0 ≤ x) (h' : x ≤ π/3) :
    x * cos (x/2)^2 ≤ sin x := by
  have hu : x/2 < π/2 := by linarith only [h', pi_pos]
  have hc : 0 < cos (x/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos, h], hu⟩
  have ht := le_tan (div_nonneg h (by norm_num)) hu
  calc
    _ = 2 * ((x/2) * cos (x/2)) * cos (x/2) := by ring
    _ ≤ 2 * (tan (x/2) * cos (x/2)) * cos (x/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht hc.le) (by norm_num)) hc.le
    _ = sin x := by rw [tan_mul_cos hc.ne', ← sin_two_mul, mul_div_cancel₀ _ (by norm_num)]

private lemma half_product {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ π/3) :
    a*b * cos ((a+b)/2)^2 ≤ sin a * sin b := by
  have hu : a ≤ π/3 := by linarith only [hs, hb]
  have hv : b ≤ π/3 := by linarith only [hs, ha]
  have hcos : 0 ≤ cos ((a+b)/2) := cos_nonneg_of_mem_Icc
    ⟨by linarith only [ha, hb, pi_pos], by linarith only [hs, pi_pos]⟩
  have he : cos ((a+b)/2) ≤ cos (a/2) * cos (b/2) := by
    rw [add_div, cos_add]
    exact sub_le_self _ (mul_nonneg
      (sin_nonneg_of_nonneg_of_le_pi (div_nonneg ha (by norm_num)) (by linarith only [hu, pi_pos]))
      (sin_nonneg_of_nonneg_of_le_pi (div_nonneg hb (by norm_num)) (by linarith only [hv, pi_pos])))
  calc
    _ ≤ a*b * (cos (a/2)*cos (b/2))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcos he 2) (mul_nonneg ha hb)
    _ = (a * cos (a/2)^2) * (b * cos (b/2)^2) := by ring
    _ ≤ _ := mul_le_mul (half_cos ha hu) (half_cos hb hv) (by positivity)
      (sin_nonneg_of_nonneg_of_le_pi ha (by linarith only [hu, pi_pos]))

/-- The cosine difference controls the squared angle difference, including y = 0. -/
theorem cosine_secant (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ π/3) :
    (x^2-y^2) * (2+2*cos x) ≤ 8*(cos y-cos x) := by
  let a := (x+y)/2
  let b := (x-y)/2
  have ha : 0 ≤ a := by unfold a; linarith only [hy, hyx]
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hyx) (by norm_num)
  have hs : a+b = x := by unfold a b; ring
  have hc : 2+2*cos x = 4 * cos ((a+b)/2)^2 := by
    have he := cos_two_mul (x/2)
    rw [mul_div_cancel₀ _ (by norm_num)] at he
    rw [hs]
    linarith only [he]
  have he : cos x - cos y = -2 * sin a * sin b := cos_sub_cos _ _
  calc
    _ = 16 * (a*b * cos ((a+b)/2)^2) := by rw [hc]; unfold a b; ring
    _ ≤ 16 * (sin a * sin b) := mul_le_mul_of_nonneg_left
      (half_product ha hb (hs.le.trans hx)) (by norm_num)
    _ = _ := by linarith only [he]

private lemma slope_pos (hz : 2 ≤ z) : 1 ≤ slope z := by
  have hp : 0 < z := by linarith only [hz]
  have hd : 1/z ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hz])
  unfold ThermalInversion.slope
  linarith only [hz, hd]

private lemma slope_secant (hz : 2 ≤ z) (hw : w ≤ 3) (hzw : z ≤ w) :
    5*slope z * (w-z) ≤ 3*(z+1)*(slope w-slope z) := by
  have hp : 0 < z := by linarith only [hz]
  have hq := hp.trans_le hzw
  have he : (3*(z+1)*(slope w-slope z) - 5*slope z*(w-z)) * (z*w) =
      (z+1)*(w-z)*((3-w)+2*w*(3-z)) := by
    unfold ThermalInversion.slope
    field_simp
    ring
  apply (mul_le_mul_iff_left₀ (mul_pos hp hq)).mp
  rw [← sub_nonneg, ← sub_mul, he]
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hzw))
    (add_nonneg (sub_nonneg.mpr hw)
      (mul_nonneg (by positivity) (sub_nonneg.mpr (hzw.trans hw))))

private lemma converted_secant (hz : 2 ≤ z) (hw : w ≤ 3) (hzw : z ≤ w) :
    (angle z^2-angle w^2)*(z+1) ≤ 4*(w-z) := by
  have hyx : angle w ≤ angle z := arccos_le_arccos (by linarith only [hzw])
  have hx := (angle_iff hz (hzw.trans hw)).mp (show angle z = _ from rfl)
  have hy := (angle_iff (hz.trans hzw) hw).mp (show angle w = _ from rfl)
  have ht := cosine_secant hy.1 hyx hx.2.1
  rw [show z+1 = 2+2*cos (angle z) by linarith only [hx.2.2]]
  linarith only [ht, hx.2.2, hy.2.2]

/-- The change of squared angle is at most 12/5 times the relative change of slope. -/
theorem angle_secant (hz : 2 ≤ z) (hw : w ≤ 3) (hzw : z ≤ w) :
    5*slope z*(angle z^2-angle w^2) ≤ 12*(slope w-slope z) := by
  have hp : 0 < z+1 := by linarith only [hz]
  have h := converted_secant hz hw hzw
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ slope z by linarith only [slope_pos hz]),
    slope_secant hz hw hzw]

private lemma gap (h : Model p q r i u z) : 0 < q-p := by
  have hz : 0 < z := by linarith only [h.lower]
  rw [h.first, h.second]
  linarith only [mul_pos hz h.inc]

private lemma increment (h : Model p q r i u z) : slope z*(q-p) = r-p := by
  have hz : 0 < z := by linarith only [h.lower]
  rw [h.first, h.second, h.third]
  unfold ThermalInversion.slope
  field_simp
  ring

/-- Perturbations of the three samples bound the change in the linear prediction slope. -/
theorem slope_error (h : Model p q r i u z) (h' : Model P Q R j v w)
    (hp : |p-P| ≤ δ) (hq : |q-Q| ≤ δ) (hr : |r-R| ≤ δ) :
    (slope w-slope z)*(Q-P) ≤ 2*slope z*δ := by
  have hs := slope_pos h.lower
  have ht : 0 ≤ slope z := by linarith only [hs]
  linarith only [increment h, increment h', (abs_le.mp hr).1,
    mul_le_mul_of_nonneg_left (abs_le.mp hq).2 ht,
    mul_le_mul_of_nonneg_left (abs_le.mp hp).1 (sub_nonneg.mpr hs)]

private lemma angle_nonneg (hzw : z ≤ w) : 0 ≤ angle z^2-angle w^2 := by
  have hyx : angle w ≤ angle z := arccos_le_arccos (by linarith only [hzw])
  exact sub_nonneg.mpr (pow_le_pow_left₀ (arccos_nonneg _) hyx 2)

private lemma ordered (h : Model p q r i u z) (h' : Model P Q R j v w) (hzw : z ≤ w)
    (hp : |p-P| ≤ δ) (hq : |q-Q| ≤ δ) (hr : |r-R| ≤ δ) :
    |angle z^2-angle w^2| ≤ (24/5)*δ/min (q-p) (Q-P) := by
  have hpos : 0 < slope z := by linarith only [slope_pos h.lower]
  have hsec := mul_le_mul_of_nonneg_right (angle_secant h.lower h'.upper hzw) (gap h').le
  have hfinal : (angle z^2-angle w^2)*(Q-P) ≤ (24/5)*δ := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [hsec, slope_error h h' hp hq hr]
  have he := angle_nonneg hzw
  rw [abs_of_nonneg he, le_div_iff₀ (lt_min (gap h) (gap h'))]
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) he).trans hfinal

/-- Sharp finite stability bound for the squared angle of two admissible triples. -/
theorem angular_stability (h : Model p q r i u z) (h' : Model P Q R j v w)
    (hp : |p-P| ≤ δ) (hq : |q-Q| ≤ δ) (hr : |r-R| ≤ δ) :
    |angle z^2-angle w^2| ≤ (24/5)*δ/min (q-p) (Q-P) := by
  rcases le_total z w with hz | hw
  · exact ordered h h' hz hp hq hr
  · rw [abs_sub_comm, min_comm]
    exact ordered h' h hw (by rw [abs_sub_comm]; exact hp)
      (by rw [abs_sub_comm]; exact hq) (by rw [abs_sub_comm]; exact hr)

/-- The angle itself has a square-root bound at the uniform-fluid endpoint. -/
theorem angle_error (h : Model p q r i u z) (h' : Model P Q R j v w)
    (hp : |p-P| ≤ δ) (hq : |q-Q| ≤ δ) (hr : |r-R| ≤ δ) :
    |angle z - angle w| ≤ √((24/5)*δ/min (q-p) (Q-P)) := by
  have hb := angular_stability h h' hp hq hr
  apply (Real.le_sqrt (abs_nonneg _) ((abs_nonneg _).trans hb)).mpr
  rw [sq_abs]
  apply le_trans _ hb
  have hz : 0 ≤ angle z := arccos_nonneg _
  have hw : 0 ≤ angle w := arccos_nonneg _
  rcases le_total (angle z) (angle w) with he | he
  · linarith only [neg_le_abs (angle z^2-angle w^2),
      mul_nonneg hz (sub_nonneg.mpr he)]
  · linarith only [le_abs_self (angle z^2-angle w^2),
      mul_nonneg hw (sub_nonneg.mpr he)]

/-- Exact coefficient for the ordered frequency pair z < w. -/
def pairCost (z w : ℝ) : ℝ :=
  2*w*(z^2-1)*(angle z^2-angle w^2) / ((w-z)*(1+z*w))

private lemma den_pos (hz : 2 ≤ z) (hzw : z < w) : 0 < (w-z)*(1+z*w) := by
  have hp : 0 < z := by linarith only [hz]
  have hq := hp.trans hzw
  exact mul_pos (sub_pos.mpr hzw) (by positivity)

/-- The pair-specific bound uses the exact trigonometric secant. -/
theorem pair_bound (h : Model p q r i u z) (h' : Model P Q R j v w) (hzw : z < w)
    (hp : |p-P| ≤ δ) (hq : |q-Q| ≤ δ) (hr : |r-R| ≤ δ) :
    |angle z^2-angle w^2| * min (q-p) (Q-P) ≤ pairCost z w * δ := by
  have hz : 0 < z := by linarith only [h.lower]
  have hw := hz.trans hzw
  have hd := angle_nonneg hzw.le
  rw [abs_of_nonneg hd]
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hd).trans
  unfold pairCost
  rw [div_mul_eq_mul_div, le_div_iff₀ (den_pos h.lower hzw)]
  have he : (w-z)*(1+z*w) = (slope w-slope z)*(z*w) := by
    unfold ThermalInversion.slope
    field_simp
    ring
  rw [he]
  calc
    _ = (angle z^2-angle w^2)*(z*w)*((slope w-slope z)*(Q-P)) := by ring
    _ ≤ (angle z^2-angle w^2)*(z*w)*(2*slope z*δ) :=
      mul_le_mul_of_nonneg_left (slope_error h h' hp hq hr)
        (mul_nonneg hd (mul_pos hz hw).le)
    _ = _ := by
      unfold ThermalInversion.slope
      field_simp

/-- Each pair-specific coefficient is attained at a positive alternating data error. -/
theorem pair_attained (hz : 2 ≤ z) (hzw : z < w) (hw : w ≤ 3) :
    ∃ p q r i u P Q R j v δ : ℝ,
      Model p q r i u z ∧ Model P Q R j v w ∧ 0 < δ ∧
      |p-P| = δ ∧ |q-Q| = δ ∧ |r-R| = δ ∧
      |angle z^2-angle w^2| * min (q-p) (Q-P) = pairCost z w * δ := by
  let d := (w-z)*(1+z*w)/2
  let a := w^2-1
  let b := z^2-1
  let q := (z+1)*a
  let r := z^2*a
  obtain ⟨hd, h, h'⟩ := ThermalErrors.secant_pair hz hzw hw
  have hp : 0 < d := hd
  refine ⟨a, q, r, 0, a, a+d, q-d, r+d, a-b+d, b, d, h, h', hp, ?_, ?_, ?_, ?_⟩
  · rw [show a-(a+d) = -d by ring, abs_neg, abs_of_pos hp]
  · rw [show q-(q-d) = d by ring, abs_of_pos hp]
  · rw [show r-(r+d) = -d by ring, abs_neg, abs_of_pos hp]
  · have he : q-d-(a+d) = w*(z^2-1) := by unfold q a d; ring
    rw [min_eq_right (show q-d-(a+d) ≤ q-a by linarith only [hp]), he,
      abs_of_nonneg (angle_nonneg hzw.le)]
    unfold pairCost d
    have hden := den_pos hz hzw
    rw [← mul_div_assoc, div_mul_cancel₀ _ hden.ne']
    ring

/-- Distinct frequencies never attain the global supremum. -/
theorem pair_strict (hz : 2 ≤ z) (hzw : z < w) (hw : w ≤ 3) : pairCost z w < 24/5 := by
  have hp : 0 < w := by linarith only [hz, hzw]
  have hq : 0 ≤ 2*w*(z-1) := mul_nonneg (by positivity) (by linarith only [hz])
  have hr : 0 < (3-w) + 2*w*(3-z) := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hw)
    (mul_pos (by positivity) (by linarith only [hw, hzw]))
  unfold pairCost
  apply (div_lt_iff₀ (den_pos hz hzw)).mpr
  linarith only [mul_le_mul_of_nonneg_left (converted_secant hz hw hzw.le) hq,
    mul_pos (sub_pos.mpr hzw) hr]

private lemma cost_lower (hz : 2 ≤ z) (hzw : z < 3) :
    6*(z^2-1)/(1+3*z) ≤ pairCost z 3 := by
  have h3 : angle 3 = 0 := by
    unfold angle
    rw [show ((3:ℝ)-1)/2 = 1 by norm_num, arccos_one]
  have hc := (angle_iff hz hzw.le).mp (show angle z = _ from rfl)
  have ht : 3-z ≤ angle z^2 := by
    linarith only [hc.2.2, one_sub_sq_div_two_le_cos (x := angle z)]
  have hp : 0 < 1+3*z := by linarith only [hz]
  have hq : 0 ≤ z^2-1 := by nlinarith only [hz]
  unfold pairCost
  rw [h3, div_le_div_iff₀ hp (den_pos hz hzw)]
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hq hp.le)]

/-- Every smaller constant fails on a pair with one uniform-fluid profile. -/
theorem sharp {C : ℝ} (hC : C < 24/5) :
    ∃ z p q r i u P Q R j v δ : ℝ,
      Model p q r i u z ∧ Model P Q R j v 3 ∧ 0 < δ ∧
      |p-P| = δ ∧ |q-Q| = δ ∧ |r-R| = δ ∧
      C*δ/min (q-p) (Q-P) < |angle z^2-angle 3^2| := by
  let z := max 2 (3-(24/5-C)/4)
  have hz : 2 ≤ z := le_max_left _ _
  have hlt : z < 3 := max_lt (by norm_num) (by linarith only [hC])
  have hmax : 3-(24/5-C)/4 ≤ z := le_max_right _ _
  have hbound : C < pairCost z 3 := by
    apply lt_of_lt_of_le _ (cost_lower hz hlt)
    have hp : 0 < 1+3*z := by linarith only [hz]
    apply (lt_div_iff₀ hp).mpr
    have hb : C ≤ 24/5-4*(3-z) := by linarith only [hmax]
    have hc : 0 < (3-z)*(6*z+2/5) :=
      mul_pos (sub_pos.mpr hlt) (by linarith only [hz])
    linarith only [mul_le_mul_of_nonneg_right hb hp.le, hc]
  obtain ⟨p, q, r, i, u, P, Q, R, j, v, δ, h, h', hd, hp, hq, hr, he⟩ :=
    pair_attained hz hlt le_rfl
  refine ⟨z, p, q, r, i, u, P, Q, R, j, v, δ, h, h', hd, hp, hq, hr, ?_⟩
  rw [div_lt_iff₀ (lt_min (gap h) (gap h')), he]
  exact mul_lt_mul_of_pos_right hbound hd

end

end ThermalAngular

#print axioms ThermalAngular.cosine_secant
#print axioms ThermalAngular.angle_secant
#print axioms ThermalAngular.slope_error
#print axioms ThermalAngular.angular_stability
#print axioms ThermalAngular.angle_error
#print axioms ThermalAngular.pair_bound
#print axioms ThermalAngular.pair_attained
#print axioms ThermalAngular.pair_strict
#print axioms ThermalAngular.sharp
