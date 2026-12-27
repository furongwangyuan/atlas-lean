import Errors
import Curvature
import Sampling

/-!
# Amplitude error from finite differences of three observations

For i,u,z reconstructed from the three fourth powers of radii, u * F(z)
is the squared sampling interval times the physical amplitude. The argument
first treats a positive decreasing weight with a bound on its secant slopes.
The physical weight comes from the reciprocal squared sinc function.
-/

namespace ThermalAmplitude

open ThermalInversion ThermalErrors

noncomputable section

variable {p q r i u z p' q' r' j v w ε A S : ℝ}

/-- The upper model's increment times the frequency-parameter separation.
The coefficients are the ones obtained by eliminating the first increment. -/
theorem weighted_secant (h : Model p q r i u z) (k : Model p' q' r' j v w)
    (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) (hr : |r' - r| ≤ ε) :
    v * (w - z) ≤ 2 * (z ^ 2 - 1) / (1 + z * w) * ε := by
  have hz := h.lower
  have hw := k.lower
  have hp0 : 0 < z := by linarith
  have hq0 : 0 < w := by linarith
  have eq : v * (w - z) * (1 + z * w) =
      (z ^ 2 - 1 - z) * (p' - p) - (z ^ 2 - 1) * (q' - q) + z * (r' - r) := by
    rw [h.first, h.second, h.third, k.first, k.second, k.third]
    ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 1 + z * w), eq]
  have a := mul_le_mul_of_nonneg_left (abs_le.mp hp).2
    (by nlinarith only [hz] : 0 ≤ z ^ 2 - 1 - z)
  have b := mul_le_mul_of_nonneg_left (abs_le.mp hq).1
    (by nlinarith only [hz] : 0 ≤ z ^ 2 - 1)
  have c := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 hp0.le
  linarith only [a, b, c]

/-- Pairwise bound for any positive decreasing weight and a valid secant bound. -/
theorem pair_weight (h : Model p q r i u z) (k : Model p' q' r' j v w)
    (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) (hr : |r' - r| ≤ ε)
    (hzw : z < w) {F : ℝ → ℝ} (hf : 0 < F z) (hdec : F w ≤ F z)
    (hs : 0 ≤ S) (hsec : F z - F w ≤ S * (w - z)) :
    |u * F z - v * F w| ≤
      (2 * (z + w) * F z + 2 * (z ^ 2 - 1) * S) / (1 + z * w) * ε := by
  have h1 := (pair_bounds h k hp hq hr).1
  rw [factor, ite_eq_right hzw.ne, abs_sub_comm] at h1
  have h2 := weighted_secant h k hp hq hr
  have ht : v * (F z - F w) ≤ S * (2 * (z ^ 2 - 1) / (1 + z * w) * ε) :=
    calc
      _ ≤ v * (S * (w - z)) := mul_le_mul_of_nonneg_left hsec k.inc.le
      _ = S * (v * (w - z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hs
  rw [show u * F z - v * F w = (u - v) * F z + v * (F z - F w) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos hf, abs_of_nonneg (mul_nonneg k.inc.le (sub_nonneg.mpr hdec))]
  refine (add_le_add (mul_le_mul_of_nonneg_right h1 hf.le) ht).trans_eq ?_
  ring

/-- The sharp uniform coefficient is approached only as both parameters tend to 2. -/
theorem coefficient_bound (hz : 2 ≤ z) (hzw : z < w)
    (ha : 0 < A) (hs : 0 ≤ S) (hsA : S ≤ (3 / 4 : ℝ) * A) :
    (2 * (z + w) * A + 2 * (z ^ 2 - 1) * S) / (1 + z * w) <
      8 / 5 * A + 6 / 5 * S := by
  have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := by linarith
  have hz2 : 0 ≤ z - 2 := by linarith
  have hc : 0 ≤ (2 * z - 1) * A - (z + 2) * S := by
    have e := mul_nonneg (show 0 ≤ z + 2 by linarith) (sub_nonneg.mpr hsA)
    linarith only [e, mul_nonneg hz2 ha.le]
  have he : 0 < (8 * z - 10) * A + 6 * z * S :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) (by positivity)
  rw [div_lt_iff₀ (by positivity : 0 < 1 + z * w)]
  linarith only [mul_nonneg hz2 hc, mul_pos (sub_pos.mpr hzw) he]

private theorem ordered_bound (h : Model p q r i u z) (k : Model p' q' r' j v w)
    (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) (hr : |r' - r| ≤ ε)
    (hε : 0 < ε) (hzw : z ≤ w) {F : ℝ → ℝ} (hf : 0 < F z)
    (hdec : F w ≤ F z) (ha : F z ≤ A) (hs : 0 ≤ S)
    (hsA : S ≤ (3 / 4 : ℝ) * A) (hsec : F z - F w ≤ S * (w - z)) :
    |u * F z - v * F w| < (8 / 5 * A + 6 / 5 * S) * ε := by
  have hz := h.lower
  have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := by linarith
  rcases hzw.eq_or_lt with hsame | hlt
  · subst w
    have h1 := (strict_bounds h k hε hp hq hr).1
    rw [abs_sub_comm] at h1
    rw [← sub_mul, abs_mul, abs_of_pos hf]
    apply (mul_lt_mul_of_pos_right h1 hf).trans_le
    linarith only [mul_le_mul_of_nonneg_right ha hε.le, mul_nonneg hs hε.le]
  · apply (pair_weight h k hp hq hr hlt hf hdec hs hsec).trans_lt
    apply mul_lt_mul_of_pos_right _ hε
    apply lt_of_le_of_lt _ (coefficient_bound hz hlt (hf.trans_le ha) hs hsA)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) le_rfl

/-- A uniform estimate derived from ordered secants, in either order and for
possibly equal frequencies. The weight hypotheses only concern the data range. -/
theorem amplitude_bound (h : Model p q r i u z) (k : Model p' q' r' j v w)
    (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) (hr : |r' - r| ≤ ε) (hε : 0 < ε)
    {F : ℝ → ℝ} (hf : ∀ y, 2 ≤ y → y ≤ 3 → 0 < F y ∧ F y ≤ A)
    (hg : ∀ a b, 2 ≤ a → a ≤ b → b ≤ 3 → F b ≤ F a ∧ F a - F b ≤ S * (b - a))
    (hs : 0 ≤ S) (hsA : S ≤ (3 / 4 : ℝ) * A) :
    |u * F z - v * F w| < (8 / 5 * A + 6 / 5 * S) * ε := by
  rcases le_total z w with hl | hl
  · obtain ⟨hb, ha⟩ := hf z h.lower h.upper
    obtain ⟨hc, hd⟩ := hg z w h.lower hl k.upper
    exact ordered_bound h k hp hq hr hε hl hb hc ha hs hsA hd
  · obtain ⟨hb, ha⟩ := hf w k.lower k.upper
    obtain ⟨hc, hd⟩ := hg w z k.lower hl h.upper
    rw [abs_sub_comm]
    exact ordered_bound k h (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
      (by rwa [abs_sub_comm]) hε hl hb hc ha hs hsA hd

open Real ThermalBalance

/-- Exact upper bound for a specified pair of distinct phase parameters. -/
theorem pair_exact (h : Model p q r i u z) (k : Model p' q' r' j v w)
    (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) (hr : |r' - r| ≤ ε) (hzw : z < w) :
    |u * weight z - v * weight w| ≤
      (2 * (z + w) * weight z +
        2 * (z ^ 2 - 1) * (weight z - weight w) / (w - z)) / (1 + z * w) * ε := by
  have hn := weight_antitone h.lower hzw.le k.upper
  have hd : 0 < w - z := sub_pos.mpr hzw
  have hs := div_nonneg (sub_nonneg.mpr hn) hd.le
  have e : weight z - weight w ≤ (weight z - weight w) / (w - z) * (w - z) :=
    le_of_eq (div_mul_cancel₀ _ hd.ne').symm
  rw [mul_div_assoc]
  exact pair_weight h k hp hq hr hzw (weight_pos h.lower h.upper) hn hs e

/-- The change in scaled amplitude KΔ² is controlled uniformly, even at the
uniform-fluid boundary and as the first two readings approach one another. -/
theorem scaled_bound (h : Model p q r i u z) (k : Model p' q' r' j v w)
    (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) (hr : |r' - r| ≤ ε) (hε : 0 < ε) :
    |u * weight z - v * weight w| < (2 * π ^ 2 / 45 + 4 * π / (5 * √3)) * ε := by
  have hA : ∀ y, 2 ≤ y → y ≤ 3 → 0 < weight y ∧ weight y ≤ π ^ 2 / 9 :=
    fun _ hl hu => ⟨weight_pos hl hu, weight_le hl hu⟩
  have hB : ∀ a b, 2 ≤ a → a ≤ b → b ≤ 3 →
      weight b ≤ weight a ∧ weight a - weight b ≤ slope * (b - a) :=
    fun _ _ hl hm hu => ⟨weight_antitone hl hm hu, weight_lipschitz hl hm hu⟩
  apply (amplitude_bound h k hp hq hr hε hA hB slope_nonneg slope_le).trans_eq
  unfold slope
  field_simp
  ring

variable {μ a γ Δ N N' Ri Ri' B B' : ℝ}
variable {R P H Z f R' P' H' Z' f' : ℝ → ℝ}

private theorem as_model (h : Balances (3 * Δ) μ a γ N Ri B R P H Z f)
    (hn : 0 ≤ N) (hd : 0 < Δ) (hm : 3 * frequency γ N * Δ ≤ π) :
    Model (R Δ ^ 4) (R (2 * Δ) ^ 4) (R (3 * Δ) ^ 4)
      (Ri ^ 4) (increment μ a γ N B Δ) (phaseCode γ N Δ) := by
  obtain ⟨hi, hu, hl, ha, h₁, h₂, h₃⟩ := three_samples h hn hd le_rfl hm
  exact ⟨hi, hu, hl, ha, h₁, h₂, h₃⟩

private theorem scale (h : Balances (3 * Δ) μ a γ N Ri B R P H Z f)
    (hn : 0 ≤ N) (hd : 0 < Δ) (hm : 3 * frequency γ N * Δ ≤ π) :
    B = 3 * μ ^ 2 * γ / (2 * a * Δ ^ 2) *
      (increment μ a γ N B Δ * weight (phaseCode γ N Δ)) := by
  apply (calibration h hn hd hm).2.2.trans
  unfold weight phase
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Dimensional error bound for the integrated launch buoyancy, at a common
sampling interval and common calibrated shape, entrainment and inertia. -/
theorem calibrated_bound (h : Balances (3 * Δ) μ a γ N Ri B R P H Z f)
    (k : Balances (3 * Δ) μ a γ N' Ri' B' R' P' H' Z' f')
    (hn : 0 ≤ N) (hn' : 0 ≤ N') (hd : 0 < Δ)
    (hm : 3 * frequency γ N * Δ ≤ π) (hm' : 3 * frequency γ N' * Δ ≤ π)
    (hp : |R' Δ ^ 4 - R Δ ^ 4| ≤ ε)
    (hq : |R' (2 * Δ) ^ 4 - R (2 * Δ) ^ 4| ≤ ε)
    (hr : |R' (3 * Δ) ^ 4 - R (3 * Δ) ^ 4| ≤ ε) (hε : 0 < ε) :
    |B - B'| < 3 * μ ^ 2 * γ / (2 * a * Δ ^ 2) *
      ((2 * π ^ 2 / 45 + 4 * π / (5 * √3)) * ε) := by
  have h₁ := h.shape
  have h₂ := h.entrainment
  have h₃ := h.inertia
  have hpos : 0 < 3 * μ ^ 2 * γ / (2 * a * Δ ^ 2) := by positivity
  have hb := scaled_bound (as_model h hn hd hm) (as_model k hn' hd hm') hp hq hr hε
  rw [scale h hn hd hm, scale k hn' hd hm', ← mul_sub, abs_mul, abs_of_pos hpos]
  exact mul_lt_mul_of_pos_left hb hpos

#print axioms weighted_secant
#print axioms pair_weight
#print axioms coefficient_bound
#print axioms amplitude_bound
#print axioms pair_exact
#print axioms scaled_bound
#print axioms calibrated_bound

end

end ThermalAmplitude
