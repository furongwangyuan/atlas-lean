import Errors
import Curvature
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Optimal amplitude constants for thermal ascent

The first increment of the fourth power of radius, times the angular
weight, recovers the amplitude times the square of the sampling interval.
Alternating changes to the readings realize the secant bound. The
one-sided family near the end of ascent forces the global constant.
-/

namespace ThermalAmplitude

open Real Set Topology Filter ThermalInversion ThermalErrors

noncomputable section

variable {z w : ℝ}

/-- Every distinct parameter pair attains its coefficient on alternating changes.
The increment drops strictly and its positive weight cannot increase. -/
theorem extremal_pair (hz : 2 ≤ z) (hzw : z < w) (hw : w ≤ 3) :
    let d := (w - z) * (1 + z * w) / 2
    let u := w ^ 2 - 1
    let v := z ^ 2 - 1
    let q := (z + 1) * u
    let r := z ^ 2 * u
    0 < d ∧ Model u q r 0 u z ∧ Model (u + d) (q - d) (r + d) (u - v + d) v w ∧
      0 < u * weight z - v * weight w ∧
      |u * weight z - v * weight w| / d =
        (2 * (z + w) * weight z + 2 * (z ^ 2 - 1) * (weight z - weight w) / (w - z)) /
          (1 + z * w) := by
  obtain ⟨hd, hm, hm'⟩ := secant_pair hz hzw hw
  have hz' : 0 < z := by linarith
  have hw' : 0 < w := hz'.trans hzw
  have hwz := sub_pos.mpr hzw
  have hv := hm'.inc
  have hu : z ^ 2 - 1 < w ^ 2 - 1 :=
    sub_lt_sub_right (pow_lt_pow_left₀ hzw hz'.le (by decide)) _
  have hf := weight_pos hz (hzw.le.trans hw)
  have hg := weight_antitone hz hzw.le hw
  have hh : 0 < (w ^ 2 - 1) * weight z - (z ^ 2 - 1) * weight w :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left hg hv.le).trans_lt (mul_lt_mul_of_pos_right hu hf))
  refine ⟨hd, hm, hm', hh, ?_⟩
  rw [abs_of_pos hh]
  field_simp
  ring

/-- Diagonal attainment uses the equal-parameter increment bound. -/
theorem extremal_diagonal (hz : 2 ≤ z) (hz' : z ≤ 3) :
    ∃ p q r i u p' q' r' j v d : ℝ,
      Model p q r i u z ∧ Model p' q' r' j v z ∧ 0 < d ∧
      |p' - p| = d ∧ |q' - q| ≤ d ∧ |r' - r| = d ∧
      |v * weight z - u * weight z| / d = 2 * weight z / (z ^ 2 - 1) := by
  obtain ⟨p, q, r, i, u, p', q', r', j, v, d, h, k, _, hd, hp, hq, hr, hu, _⟩ :=
    optimal hz hz' hz hz'
  refine ⟨p, q, r, i, u, p', q', r', j, v, d, h, k, hd, hp, hq, hr, ?_⟩
  rw [← sub_mul, abs_mul, abs_of_pos (weight_pos hz hz'), hu, factor, ite_eq_left rfl]
  have hden : 0 < z ^ 2 - 1 := by nlinarith
  field_simp

/-- As the upper parameter approaches two, the secant slope supplies the
derivative contribution to the limiting coefficient. -/
theorem coefficient_limit :
    Tendsto (fun w : ℝ =>
      (2 * (2 + w) * weight 2 + 2 * (2 ^ 2 - 1) * (weight 2 - weight w) / (w - 2)) /
        (1 + 2 * w))
      (𝓝[>] 2) (𝓝 (2 * π ^ 2 / 45 + 4 * π / (5 * √3))) := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hasDerivAt_weight_two).2.neg
  have hs : Tendsto (fun w : ℝ => (weight 2 - weight w) / (w - 2))
      (𝓝[>] 2) (𝓝 slope) := by
    simpa only [slope_fun_def_field, Pi.neg_apply, neg_neg, ← neg_div, neg_sub] using h
  have hx : Tendsto (fun w : ℝ => w) (𝓝[>] 2) (𝓝 2) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn := ((hx.const_add 2).const_mul 2).mul_const (weight 2)
  have hd := (hx.const_mul 2).const_add 1
  have hh := (hn.add (hs.const_mul (2 * (2 ^ 2 - 1)))).div hd (by norm_num)
  have ht : (2 * (2 + 2) * weight 2 + 2 * (2 ^ 2 - 1) * slope) / (1 + 2 * 2)
      = 2 * π ^ 2 / 45 + 4 * π / (5 * √3) := by
    rw [weight_two, slope]
    ring
  rw [ht] at hh
  simpa only [mul_div_assoc] using! hh

private lemma rescale {p q r i u b : ℝ} (h : Model p q r i u z) (hb : 0 < b) :
    Model (p / b) (q / b) (r / b) (i / b) (u / b) z := by
  refine ⟨div_nonneg h.init hb.le, div_pos h.inc hb, h.lower, h.upper, ?_, ?_, ?_⟩
  · rw [h.first, add_div]
  · rw [h.second, add_div, mul_div_assoc]
  · rw [h.third, add_div, mul_div_assoc]

/-- Every smaller constant fails near the fixed triple (1,3,4).
All three readings change by the same arbitrarily small absolute amount. -/
theorem sharp_amplitude {C η : ℝ}
    (hC : C < 2 * π ^ 2 / 45 + 4 * π / (5 * √3)) (hη : 0 < η) :
    Model 1 3 4 0 1 2 ∧
    ∃ w ε j v : ℝ, 2 < w ∧ w < 3 ∧ 0 < ε ∧ ε < η ∧
      Model (1 + ε) (3 - ε) (4 + ε) j v w ∧
      C * ε < |weight 2 - v * weight w| := by
  constructor
  · constructor <;> norm_num
  have ht := coefficient_limit.eventually (Ioi_mem_nhds hC)
  have hδ : (2 : ℝ) < min 3 (2 + η) := lt_min (by norm_num) (by linarith)
  obtain ⟨w, hw, hc⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hδ)).and ht).exists
  have hl := hw.1
  have hu := (lt_min_iff.mp hw.2).1
  have hx := (lt_min_iff.mp hw.2).2
  obtain ⟨hd, hm, hr, _, he⟩ := extremal_pair le_rfl hl hu.le
  let d := (w - 2) * (1 + 2 * w) / 2
  let u := w ^ 2 - 1
  have ha : 0 < u := hm.inc
  have ho : d / u < w - 2 := by
    rw [div_lt_iff₀ ha]
    have h : (1 + 2 * w) / 2 < u := by unfold u; nlinarith
    unfold d
    linarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr hl)]
  have hv : Model (1 + d / u) (3 - d / u) (4 + d / u)
      ((u - 3 + d) / u) (3 / u) w := by
    have hs := rescale hr ha
    change Model ((u + d) / u) (((2 + 1) * u - d) / u) ((2 ^ 2 * u + d) / u)
      ((u - (2 ^ 2 - 1) + d) / u) ((2 ^ 2 - 1) / u) w at hs
    rw [add_div, div_self ha.ne', sub_div, mul_div_cancel_right₀ _ ha.ne',
      add_div, mul_div_cancel_right₀ _ ha.ne'] at hs
    norm_num at hs
    exact hs
  refine ⟨w, d / u, (u - 3 + d) / u, 3 / u, hl, hu, div_pos hd ha,
    ho.trans (by linarith only [hx]), hv, ?_⟩
  have h₁ : C < |u * weight 2 - 3 * weight w| / d := by
    have h := lt_of_lt_of_eq hc he.symm
    norm_num at h
    exact h
  have h₂ : weight 2 - 3 / u * weight w = (u * weight 2 - 3 * weight w) / u := by
    field_simp
  rw [h₂, abs_div, abs_of_pos ha, ← lt_div_iff₀ (div_pos hd ha), div_div_div_cancel_right₀ ha.ne']
  exact h₁

end

end ThermalAmplitude

#print axioms ThermalAmplitude.extremal_pair
#print axioms ThermalAmplitude.extremal_diagonal
#print axioms ThermalAmplitude.coefficient_limit
#print axioms ThermalAmplitude.sharp_amplitude
