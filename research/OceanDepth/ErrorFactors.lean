import Design
import Identification
import Mathlib.Tactic.LinearCombination

/-!
# Three simultaneous ocean coefficient error bounds

The depths are exact and the wind transports can change independently by at most ε.
The same alternating wind errors attain all three upper bounds in absolute value.
The signs describe the unconstrained inverse, before physical admissibility checks.
-/

open Set OceanIdentification

namespace OceanDesign

noncomputable section

variable {a b c x u v w p q r : ℝ}

/-- Wind-error amplification for the coefficient of eddy return. -/
def eddyGain (a c b : ℝ) :=
  ((a + c) ^ 2 - a * c) * gain a c b / (a + c) - 1 / (a + c)

/-- Wind-error amplification for the numerator of mixing-driven upwelling. -/
def mixingGain (a c b : ℝ) :=
  a * c / (a + c) + (a * c) ^ 2 * gain a c b / (a + c)

/-- The divided-difference sensitivity is the rational gain from the design problem. -/
theorem gain_eq (ha : 0 < a) (hb : b ∈ Ioo a c) :
    gain a c b = (1 / (b - a) + 1 / (c - b)) / (geometry b c - geometry a b) := by
  have hb₀ := ha.trans hb.1
  have hc := hb₀.trans hb.2
  have hab := sub_pos.mpr hb.1
  have hbc := sub_pos.mpr hb.2
  have hac := sub_pos.mpr (hb.1.trans hb.2)
  rw [(geometry_gap ha hb.1 hb.2).1]
  unfold gain numer denom
  rw [show (a + c) * b + a * c = a * b + a * c + b * c by ring]
  field_simp
  ring

/-- Express both endpoint formulas through the left pair of depths.
This form has only positive terms and makes the signs of the errors explicit. -/
theorem adjacent_gains (ha : 0 < a) (hb : b ∈ Ioo a c) :
    eddyGain a c b = 1 / (b - a) + geometry a b * gain a c b ∧
    mixingGain a c b =
      a ^ 2 / (b - a) + a + a ^ 2 * (geometry a b - a) * gain a c b := by
  have hb₀ := ha.trans hb.1
  have hc := hb₀.trans hb.2
  have hab := sub_pos.mpr hb.1
  have hbc := sub_pos.mpr hb.2
  have hk : ((a + c) ^ 2 - a * c) / (a + c) - geometry a b =
      (c - b) * ((a + c) * b + a * c) / ((a + b) * (a + c)) := by
    unfold geometry
    field_simp
    ring
  have hd : (((a + c) ^ 2 - a * c) / (a + c) - geometry a b) * gain a c b =
      1 / (b - a) + 1 / (a + c) := by
    rw [hk, gain, numer, denom]
    field_simp
    ring
  have he : eddyGain a c b = 1 / (b - a) + geometry a b * gain a c b := by
    unfold eddyGain
    linear_combination hd
  refine ⟨he, ?_⟩
  have hu : mixingGain a c b = a + a ^ 2 * eddyGain a c b - a ^ 3 * gain a c b := by
    unfold mixingGain eddyGain
    field_simp
    ring
  rw [hu, he]
  ring

/-- All three sensitivities are strictly positive in the experimental interval. -/
theorem gains_pos (ha : 0 < a) (hb : b ∈ Ioo a c) :
    0 < gain a c b ∧ 0 < eddyGain a c b ∧ 0 < mixingGain a c b := by
  have hb₀ := ha.trans hb.1
  have hc := hb₀.trans hb.2
  have hab := sub_pos.mpr hb.1
  have hbc := sub_pos.mpr hb.2
  have hg : 0 < gain a c b := by
    unfold gain numer denom
    positivity
  refine ⟨hg, ?_, ?_⟩
  · rw [(adjacent_gains ha hb).1]
    unfold geometry
    positivity
  · unfold mixingGain
    positivity

private lemma difference_bound {i j k l t : ℝ} (hi : |i| ≤ k)
    (hj : |j| ≤ l) (ht : 0 ≤ t) : |i - t * j| ≤ k + t * l := by
  have htj : |i - t * j| ≤ |i| + |t * j| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le i (-(t * j))
  rw [abs_mul, abs_of_nonneg ht] at htj
  exact htj.trans (add_le_add hi (mul_le_mul_of_nonneg_left hj ht))

private lemma slope_bound (ha : 0 < a) (hb : a < b) {e₁ e₂ ε : ℝ}
    (h₁ : |e₁| ≤ ε) (h₂ : |e₂| ≤ ε) :
    |slope a b (u + e₁) (v + e₂) - slope a b u v| ≤ ε / (b - a) := by
  have hp := ha.trans hb
  have hd := sub_pos.mpr ((sq_lt_sq₀ ha.le hp.le).mpr hb)
  have he : slope a b (u + e₁) (v + e₂) - slope a b u v =
      (b * e₂ - a * e₁) / (b ^ 2 - a ^ 2) := by unfold slope; ring
  have h₂' : |b * e₂| ≤ b * ε := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left h₂ hp.le
  rw [he, abs_div, abs_of_pos hd]
  refine (div_le_div_of_nonneg_right (difference_bound h₂' h₁ ha.le) hd.le).trans_eq ?_
  apply (div_eq_div_iff hd.ne' (sub_pos.mpr hb).ne').mpr
  ring

private lemma eddy_difference :
    eddy a b c p q r - eddy a b c u v w =
      (slope a b p q - slope a b u v) -
        geometry a b * (northern a b c p q r - northern a b c u v w) := by
  unfold eddy
  ring

private lemma mixing_difference :
    mixing a b c p q r - mixing a b c u v w =
      a ^ 2 * (slope a b p q - slope a b u v) - a * (p - u) -
      a ^ 2 * (geometry a b - a) * (northern a b c p q r - northern a b c u v w) := by
  unfold mixing supply eddy
  ring

/-- Independent absolute wind errors bounded by ε change each fitted coefficient by
at most ε times its gain. No signs on the original or perturbed fitted triple are needed. -/
theorem identification_bounds (ha : 0 < a) (hb : b ∈ Ioo a c) {e₁ e₂ e₃ ε : ℝ}
    (h₁ : |e₁| ≤ ε) (h₂ : |e₂| ≤ ε) (h₃ : |e₃| ≤ ε) :
    |northern a b c (u + e₁) (v + e₂) (w + e₃) - northern a b c u v w| ≤ ε * gain a c b ∧
    |eddy a b c (u + e₁) (v + e₂) (w + e₃) - eddy a b c u v w| ≤ ε * eddyGain a c b ∧
    |mixing a b c (u + e₁) (v + e₂) (w + e₃) - mixing a b c u v w| ≤ ε * mixingGain a c b := by
  have hn : |northern a b c (u + e₁) (v + e₂) (w + e₃) - northern a b c u v w| ≤
      ε * gain a c b := by
    refine (northern_error ha hb.1 hb.2 h₁ h₂ h₃).trans_eq ?_
    rw [gain_eq ha hb]
    ring
  have hm := slope_bound (u := u) (v := v) ha hb.1 h₁ h₂
  have hk : a < geometry a b := by
    have hp := ha.trans hb.1
    rw [geometry, lt_div_iff₀ (add_pos ha hp)]
    linarith only [pow_pos hp 2]
  refine ⟨hn, ?_, ?_⟩
  · rw [eddy_difference, (adjacent_gains ha hb).1]
    refine (difference_bound hm hn (ha.trans hk).le).trans_eq ?_
    ring
  · have hsq : |a ^ 2 * (slope a b (u + e₁) (v + e₂) - slope a b u v)| ≤
        a ^ 2 * (ε / (b - a)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
      exact mul_le_mul_of_nonneg_left hm (sq_nonneg a)
    have hf := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hk.le)
    rw [mixing_difference, add_sub_cancel_left, (adjacent_gains ha hb).2]
    refine (difference_bound (difference_bound hsq h₁ ha.le) hn hf).trans_eq ?_
    ring

/-- The errors t, -t, t achieve all three absolute bounds at once when ε = |t|.
The changes of the eddy and mixing coefficients have sign opposite to t. -/
theorem identification_corner (ha : 0 < a) (hb : b ∈ Ioo a c) (t : ℝ) :
    northern a b c (u + t) (v - t) (w + t) - northern a b c u v w = t * gain a c b ∧
    eddy a b c (u + t) (v - t) (w + t) - eddy a b c u v w = -(t * eddyGain a c b) ∧
    mixing a b c (u + t) (v - t) (w + t) - mixing a b c u v w = -(t * mixingGain a c b) := by
  have hn : northern a b c (u + t) (v - t) (w + t) - northern a b c u v w =
      t * gain a c b := by
    rw [alternating_wind ha hb.1 hb.2, gain_eq ha hb]
    ring
  have hm : slope a b (u + t) (v - t) - slope a b u v = -(t / (b - a)) := by
    have hp := sub_pos.mpr hb.1
    have hs := add_pos ha (ha.trans hb.1)
    unfold slope
    rw [show b ^ 2 - a ^ 2 = (b - a) * (a + b) by ring]
    field_simp
    ring
  refine ⟨hn, ?_, ?_⟩
  · rw [eddy_difference, hm, hn, (adjacent_gains ha hb).1]
    ring
  · rw [mixing_difference, add_sub_cancel_left, hm, hn, (adjacent_gains ha hb).2]
    ring

/-- The alternating wind field has exactly the three coefficients from the inverse.
A positive mixing gain contributes with a plus sign to wind because U decreases. -/
theorem perturbation_eq (ha : 0 < a) (hc : 0 < c) (hx : 0 < x) :
    perturbation a c b x =
      gain a c b * x ^ 2 - eddyGain a c b * x + mixingGain a c b / x := by
  unfold perturbation denom eddyGain mixingGain
  field_simp
  ring

/-- The design solving the interior equation minimizes each gain strictly. -/
theorem gains_strict_min (ha : 0 < a) (hb : b ∈ Ioo a c) (he : equation a c b = 0)
    (hx : x ∈ Ioo a c) (hne : x ≠ b) :
    gain a c b < gain a c x ∧ eddyGain a c b < eddyGain a c x ∧
      mixingGain a c b < mixingGain a c x := by
  have hc := ha.trans (hb.1.trans hb.2)
  have hg := strict_min ha hb he hx hne
  have hp : 0 < (a + c) ^ 2 - a * c := by
    rw [show (a + c) ^ 2 - a * c = a ^ 2 + a * c + c ^ 2 by ring]
    positivity
  refine ⟨hg, ?_, ?_⟩
  · have hl := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hg hp) (add_pos ha hc)
    unfold eddyGain
    linarith only [hl]
  · have hl := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hg (pow_pos (mul_pos ha hc) 2)) (add_pos ha hc)
    unfold mixingGain
    linarith only [hl]

end

#print axioms gain_eq
#print axioms adjacent_gains
#print axioms gains_pos
#print axioms identification_bounds
#print axioms identification_corner
#print axioms perturbation_eq
#print axioms gains_strict_min

end OceanDesign
