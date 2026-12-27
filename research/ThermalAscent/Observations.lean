import Sampling
import Inversion
import Mathlib.Topology.Order.IntermediateValue

/-!
# Physical consistency, calibration and frequency uncertainty

The observations are the fourth powers of the radii at one, two and
three sampling intervals after a known release. The shape, entrainment,
effective inertia and sampling interval are calibrated independently.
-/

namespace ThermalBalance

open Real Set ThermalInversion

variable {T μ a γ N Ri B Δ p q r : ℝ} {R P H Z w : ℝ → ℝ}

/-- Fourth-power observations are realizable by the dimensional balances
exactly when they pass the polynomial consistency test. -/
theorem physical_iff (hm : 0 < μ) (ha : 0 < a) (hg : 0 < γ) (hd : 0 < Δ) :
    Measured μ a γ Δ p q r ↔
    0 < p ∧ p < q ∧ 3 * (q - p) ≤ 2 * (r - p) ∧
      3 * (r - p) ≤ 8 * (q - p) ∧ (q - p) ^ 2 ≤ p * r := by
  change Measured μ a γ Δ p q r ↔ Consistent p q r
  rw [measured_iff hm ha hg hd, consistent_iff]
  constructor
  · rintro ⟨i, u, z, hi, hu, hl, hh, e₁, e₂, e₃⟩
    exact ⟨i, u, z, hi, hu, hl, hh, e₁, e₂, e₃⟩
  · rintro ⟨i, u, z, h⟩
    exact ⟨i, u, z, h.init, h.inc, h.lower, h.upper, h.first, h.second, h.third⟩

private lemma sampled_model (h : Balances T μ a γ N Ri B R P H Z w)
    (hn : 0 ≤ N) (hd : 0 < Δ) (ht : 3 * Δ ≤ T) (hp : 3 * frequency γ N * Δ ≤ π) :
    Model (R Δ ^ 4) (R (2 * Δ) ^ 4) (R (3 * Δ) ^ 4)
      (Ri ^ 4) (increment μ a γ N B Δ) (phaseCode γ N Δ) := by
  obtain ⟨hi, hu, hl, hh, e₁, e₂, e₃⟩ := three_samples h hn hd ht hp
  exact ⟨hi, hu, hl, hh, e₁, e₂, e₃⟩

/-- A trajectory has zero initial volume exactly on this boundary of
the admissible observation set. -/
theorem zero_volume_iff (h : Balances T μ a γ N Ri B R P H Z w)
    (hn : 0 ≤ N) (hd : 0 < Δ) (ht : 3 * Δ ≤ T) (hp : 3 * frequency γ N * Δ ≤ π) :
    (R (2 * Δ) ^ 4 - R Δ ^ 4) ^ 2 = R Δ ^ 4 * R (3 * Δ) ^ 4 ↔ Ri = 0 := by
  rw [boundary (sampled_model h hn hd ht hp)]
  exact ⟨eq_zero_of_pow_eq_zero, by intro hi; rw [hi]; norm_num⟩

/-- Ambient buoyancy frequency corresponding to a transformed phase parameter. -/
noncomputable def buoyancyFrequency (γ Δ z : ℝ) : ℝ :=
  √γ * arccos ((z - 1) / 2) / Δ

/-- Recover the launch radius, ambient frequency and total launch buoyancy
from the three observed radii and the calibrated model coefficients. -/
theorem calibrated_recovery (h : Balances T μ a γ N Ri B R P H Z w)
    (hn : 0 ≤ N) (hd : 0 < Δ) (ht : 3 * Δ ≤ T) (hp : 3 * frequency γ N * Δ ≤ π) :
    let p := R Δ ^ 4
    let q := R (2 * Δ) ^ 4
    let r := R (3 * Δ) ^ 4
    let z := decode ((r - p) / (q - p))
    let u := (q - p) / z
    Ri = √(√(p - u)) ∧ N = buoyancyFrequency γ Δ z ∧
    B = 3 * μ ^ 2 * γ * u / (2 * a * Δ ^ 2 * sinc (arccos ((z - 1) / 2) / 2) ^ 2) := by
  intro p q r z u
  obtain ⟨hz, hu, hi⟩ := reconstruction (sampled_model h hn hd ht hp)
  have hz' : z = phaseCode γ N Δ := hz.symm
  have hu' : u = increment μ a γ N B Δ := by
    unfold u
    rw [hz']
    exact hu.symm
  have hi' : p - u = Ri ^ 4 := by rw [hu']; exact hi.symm
  rw [hi', hu', hz']
  exact calibration h hn hd hp

/-- Equal calibrated readings imply equal launch data and equal trajectories
between and beyond the readings on a common interval of validity. -/
theorem identified {N' Ri' B' : ℝ} {R' P' H' Z' w' : ℝ → ℝ}
    (h : Balances T μ a γ N Ri B R P H Z w)
    (g : Balances T μ a γ N' Ri' B' R' P' H' Z' w')
    (hn : 0 ≤ N) (hn' : 0 ≤ N') (hd : 0 < Δ) (ht : 3 * Δ ≤ T)
    (hp : 3 * frequency γ N * Δ ≤ π) (hp' : 3 * frequency γ N' * Δ ≤ π)
    (e₁ : R Δ ^ 4 = R' Δ ^ 4) (e₂ : R (2 * Δ) ^ 4 = R' (2 * Δ) ^ 4)
    (e₃ : R (3 * Δ) ^ 4 = R' (3 * Δ) ^ 4) :
    Ri = Ri' ∧ N = N' ∧ B = B' ∧
    (∀ t ∈ Icc (0 : ℝ) T, R t = R' t ∧ P t = P' t ∧ H t = H' t ∧ Z t = Z' t) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, w t = w' t) := by
  obtain ⟨hi, hf, hb⟩ := calibrated_recovery h hn hd ht hp
  obtain ⟨hi', hf', hb'⟩ := calibrated_recovery g hn' hd ht hp'
  rw [e₁, e₂, e₃] at hi hf hb
  have ei := hi.trans hi'.symm
  have ef := hf.trans hf'.symm
  have eb := hb.trans hb'.symm
  rw [← ei, ← ef, ← eb] at g
  exact ⟨ei, ef, eb, unique_state hn h g⟩

/-- A single trajectory with ambient frequency `N` must meet all three
fourth-power intervals and remain within the first ascent at sampling. -/
def Fits (b : Box) (μ a γ Δ N : ℝ) : Prop :=
  0 ≤ N ∧ 3 * frequency γ N * Δ ≤ π ∧
  ∃ Ri B R P H Z w, Balances (3 * Δ) μ a γ N Ri B R P H Z w ∧
    R Δ ^ 4 ∈ Icc b.l₁ b.h₁ ∧ R (2 * Δ) ^ 4 ∈ Icc b.l₂ b.h₂ ∧
    R (3 * Δ) ^ 4 ∈ Icc b.l₃ b.h₃

variable {b : Box}

/-- The exact set of physical frequencies is the image of the feasible
phase codes under the calibrated inverse map. -/
theorem fits_iff (hm : 0 < μ) (ha : 0 < a) (hg : 0 < γ) (hd : 0 < Δ) :
    Fits b μ a γ Δ N ↔ ∃ z, b.Feasible z ∧ N = buoyancyFrequency γ Δ z := by
  constructor
  · rintro ⟨hn, hp, Ri, B, R, P, H, Z, w, h, h₁, h₂, h₃⟩
    refine ⟨phaseCode γ N Δ, ?_, (phase_range hg hn hd hp).2.2⟩
    exact ⟨_, _, _, _, _, sampled_model h hn hd le_rfl hp,
      h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2⟩
  · rintro ⟨z, ⟨p, q, r, i, u, m, lp, ph, lq, qh, lr, rh⟩, rfl⟩
    obtain ⟨hn, hp, R, P, H, Z, w, h, e₁, e₂, e₃⟩ :=
      realize hm ha hg hd m.init m.inc m.lower m.upper
    refine ⟨hn, hp, _, _, R, P, H, Z, w, h, ?_, ?_, ?_⟩
    · rw [e₁, ← m.first]
      exact ⟨lp, ph⟩
    · rw [e₂, ← m.second]
      exact ⟨lq, qh⟩
    · rw [e₃, ← m.third]
      exact ⟨lr, rh⟩

private lemma decreasing (γ : ℝ) (hd : 0 < Δ) : Antitone (buoyancyFrequency γ Δ) := by
  intro x y hxy
  have ha := antitone_arccos (show (x - 1) / 2 ≤ (y - 1) / 2 by linarith only [hxy])
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sqrt_nonneg γ)) hd.le

private lemma continuous_frequency (γ Δ : ℝ) : Continuous (buoyancyFrequency γ Δ) :=
  ((((continuous_id.sub continuous_const).div_const _).arccos).const_mul _).div_const _

/-- Exact frequency interval, including singleton, empty and overlapping
observation boxes. Its endpoints reverse the order of the phase codes. -/
theorem physical_interval (hm : 0 < μ) (ha : 0 < a) (hg : 0 < γ) (hd : 0 < Δ) :
    Fits b μ a γ Δ N ↔
    0 < b.h₁ ∧ b.l₁ < b.h₂ ∧ max b.l₁ b.l₂ < b.h₃ ∧ b.lowerEndpoint ≤ b.upperEndpoint ∧
    N ∈ Icc (buoyancyFrequency γ Δ b.upperEndpoint) (buoyancyFrequency γ Δ b.lowerEndpoint) := by
  rw [fits_iff hm ha hg hd]
  constructor
  · rintro ⟨z, hf, rfl⟩
    obtain ⟨h₁, h₂, h₃, hl, hu⟩ := Box.interval_iff.mp hf
    exact ⟨h₁, h₂, h₃, hl.trans hu, decreasing γ hd hu, decreasing γ hd hl⟩
  · rintro ⟨h₁, h₂, h₃, ho, hN⟩
    obtain ⟨z, hz, he⟩ :=
      intermediate_value_Icc' ho (continuous_frequency γ Δ).continuousOn hN
    exact ⟨z, Box.interval_iff.mpr ⟨h₁, h₂, h₃, hz.1, hz.2⟩, he.symm⟩

end ThermalBalance

#print axioms ThermalBalance.physical_iff
#print axioms ThermalBalance.zero_volume_iff
#print axioms ThermalBalance.calibrated_recovery
#print axioms ThermalBalance.identified
#print axioms ThermalBalance.fits_iff
#print axioms ThermalBalance.physical_interval
