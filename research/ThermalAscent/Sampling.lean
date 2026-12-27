import Existence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Three radius readings from dimensional ascent

The sampling interval starts at the known release time. A bounded
phase parameter describes the two observation ratios. Every admissible
set of these sampling parameters has a dimensional realization, also
at the uniform-fluid endpoint.
-/

namespace ThermalBalance

open Real Set

variable {T μ a γ N Ri B Δ : ℝ} {R P H Z w : ℝ → ℝ}

/-- The first increase in the fourth power of the radius. -/
noncomputable def increment (μ a γ N B Δ : ℝ) : ℝ :=
  2 * a * B / (3 * μ ^ 2 * γ) * Δ ^ 2 * sinc (frequency γ N * Δ / 2) ^ 2

/-- A parameter decreasing with the sampling phase during the first ascent. -/
noncomputable def phaseCode (γ N Δ : ℝ) : ℝ := 1 + 2 * cos (frequency γ N * Δ)

private lemma phase_bounds (hg : 0 < γ) (hn : 0 ≤ N) (hd : 0 < Δ)
    (hp : 3 * frequency γ N * Δ ≤ π) :
    0 ≤ frequency γ N * Δ ∧ frequency γ N * Δ ≤ π / 3 := by
  refine ⟨mul_nonneg (div_nonneg hn (sqrt_pos.mpr hg).le) hd.le, ?_⟩
  linarith only [hp]

private lemma positive_sinc {θ : ℝ} (hl : 0 ≤ θ) (hu : θ ≤ π / 3) : 0 < sinc (θ / 2) := by
  apply sinc_pos
  rw [abs_of_nonneg (div_nonneg hl zero_le_two)]
  linarith only [hu, pi_pos]

/-- The transformed frequency ranges from two to three. The inverse formula
includes the uniform-fluid case with zero phase. -/
theorem phase_range (hg : 0 < γ) (hn : 0 ≤ N) (hd : 0 < Δ)
    (hp : 3 * frequency γ N * Δ ≤ π) :
    2 ≤ phaseCode γ N Δ ∧ phaseCode γ N Δ ≤ 3 ∧
    N = √γ * arccos ((phaseCode γ N Δ - 1) / 2) / Δ := by
  obtain ⟨hl, hu⟩ := phase_bounds hg hn hd hp
  have hπ : π / 3 ≤ π := by linarith only [pi_pos]
  have hc := cos_le_cos_of_nonneg_of_le_pi hl hπ hu
  rw [cos_pi_div_three] at hc
  unfold phaseCode
  refine ⟨by linarith only [hc], by linarith only [cos_le_one (frequency γ N * Δ)], ?_⟩
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ two_ne_zero, arccos_cos hl (hu.trans hπ)]
  unfold frequency
  field_simp

private lemma reading_ratios (h : Balances T μ a γ N Ri B R P H Z w)
    (hn : 0 ≤ N) (h₁ : Δ ∈ Icc (0 : ℝ) T) (h₂ : 2 * Δ ∈ Icc (0 : ℝ) T)
    (h₃ : 3 * Δ ∈ Icc (0 : ℝ) T) :
    R (2 * Δ) ^ 4 - Ri ^ 4 = (phaseCode γ N Δ + 1) * (R Δ ^ 4 - Ri ^ 4) ∧
    R (3 * Δ) ^ 4 - Ri ^ 4 = phaseCode γ N Δ ^ 2 * (R Δ ^ 4 - Ri ^ 4) := by
  rcases hn.eq_or_lt with he | hn
  · subst N
    rw [(uniform h h₁).2.2.1, (uniform h h₂).2.2.1, (uniform h h₃).2.2.1]
    simp [phaseCode, frequency]
    constructor <;> ring
  · rw [(stratified h hn h₁).2.2.1, (stratified h hn h₂).2.2.1,
      (stratified h hn h₃).2.2.1, mul_left_comm (frequency γ N) 2,
      mul_left_comm (frequency γ N) 3, cos_two_mul, cos_three_mul]
    unfold phaseCode
    constructor <;> ring

/-- During first ascent the three observed fourth powers determine an
admissible algebraic triple. The third reading may be taken exactly at
the first turning point. -/
theorem three_samples (h : Balances T μ a γ N Ri B R P H Z w)
    (hn : 0 ≤ N) (hd : 0 < Δ) (ht : 3 * Δ ≤ T) (hp : 3 * frequency γ N * Δ ≤ π) :
    let i := Ri ^ 4
    let u := increment μ a γ N B Δ
    let z := phaseCode γ N Δ
    0 ≤ i ∧ 0 < u ∧ 2 ≤ z ∧ z ≤ 3 ∧
    R Δ ^ 4 = i + u ∧ R (2 * Δ) ^ 4 = i + (z + 1) * u ∧ R (3 * Δ) ^ 4 = i + z ^ 2 * u := by
  intro i u z
  have h₁ : Δ ∈ Icc (0 : ℝ) T := ⟨hd.le, by linarith only [hd, ht]⟩
  have h₂ : 2 * Δ ∈ Icc (0 : ℝ) T := ⟨by positivity, by linarith only [hd, ht]⟩
  have h₃ : 3 * Δ ∈ Icc (0 : ℝ) T := ⟨by positivity, ht⟩
  obtain ⟨hl, hu⟩ := phase_bounds h.inertia hn hd hp
  have hs := positive_sinc hl hu
  have hpos : 0 < u := by
    have ha := h.entrainment
    have hb := h.buoyancy
    have hm := h.shape
    have hg := h.inertia
    unfold u increment
    positivity
  obtain ⟨hz, hz', _⟩ := phase_range h.inertia hn hd hp
  have hr : R Δ ^ 4 = i + u := (response hn h h₁).2
  obtain ⟨hr₂, hr₃⟩ := reading_ratios h hn h₁ h₂ h₃
  have hdiff : R Δ ^ 4 - Ri ^ 4 = u := by rw [hr]; exact add_sub_cancel_left _ _
  rw [hdiff] at hr₂ hr₃
  refine ⟨pow_nonneg h.initial _, hpos, hz, hz', hr, ?_, ?_⟩
  · exact (sub_eq_iff_eq_add'.mp hr₂)
  · exact (sub_eq_iff_eq_add'.mp hr₃)

/-- For fixed shape, entrainment, inertia and sampling interval, the
physical inputs can be recovered from the three sampling parameters. -/
theorem calibration (h : Balances T μ a γ N Ri B R P H Z w)
    (hn : 0 ≤ N) (hd : 0 < Δ) (hp : 3 * frequency γ N * Δ ≤ π) :
    let i := Ri ^ 4
    let u := increment μ a γ N B Δ
    let z := phaseCode γ N Δ
    let θ := arccos ((z - 1) / 2)
    Ri = √(√i) ∧ N = √γ * θ / Δ ∧
    B = 3 * μ ^ 2 * γ * u / (2 * a * Δ ^ 2 * sinc (θ / 2) ^ 2) := by
  intro i u z θ
  have hγ := h.inertia
  obtain ⟨hl, hu⟩ := phase_bounds hγ hn hd hp
  have hs := positive_sinc hl hu
  have hθ : θ = frequency γ N * Δ := by
    unfold θ z phaseCode
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ two_ne_zero,
      arccos_cos hl (by linarith only [hu, pi_pos])]
  refine ⟨?_, (phase_range hγ hn hd hp).2.2, ?_⟩
  · unfold i
    rw [show 4 = 2 * 2 by rfl, pow_mul, sqrt_sq (sq_nonneg _), sqrt_sq h.initial]
  · have hm := h.shape
    have ha := h.entrainment
    rw [hθ]
    unfold u increment
    field_simp
    rw [mul_comm Δ (frequency γ N), mul_div_cancel_right₀ _ hs.ne']

/-- Every parameter triple in the algebraic range admits a realization
at the prescribed sampling interval, even at zero volume or zero frequency. -/
theorem realize {i u z : ℝ} (hm : 0 < μ) (ha : 0 < a) (hg : 0 < γ) (hd : 0 < Δ)
    (hi : 0 ≤ i) (hu : 0 < u) (hz : 2 ≤ z) (hz' : z ≤ 3) :
    let θ := arccos ((z - 1) / 2)
    let N := √γ * θ / Δ
    let Ri := √(√i)
    let B := 3 * μ ^ 2 * γ * u / (2 * a * Δ ^ 2 * sinc (θ / 2) ^ 2)
    0 ≤ N ∧ 3 * frequency γ N * Δ ≤ π ∧
    ∃ R P H Z w, Balances (3 * Δ) μ a γ N Ri B R P H Z w ∧
      R Δ ^ 4 = i + u ∧ R (2 * Δ) ^ 4 = i + (z + 1) * u ∧
      R (3 * Δ) ^ 4 = i + z ^ 2 * u := by
  intro θ N Ri B
  have hlo : 0 ≤ θ := arccos_nonneg _
  have hup : θ ≤ π / 3 := by
    have he := arccos_cos (show 0 ≤ π / 3 by positivity)
      (show π / 3 ≤ π by linarith only [pi_pos])
    rw [cos_pi_div_three] at he
    exact (antitone_arccos (show 1 / 2 ≤ (z - 1) / 2 by linarith only [hz])).trans_eq he
  have hθ : frequency γ N * Δ = θ := by
    unfold frequency N
    field_simp
  have hs := positive_sinc hlo hup
  have hn : 0 ≤ N := by unfold N; positivity
  have hp : 3 * frequency γ N * Δ ≤ π := by
    rw [mul_assoc, hθ]
    linarith only [hup]
  have hb : 0 < B := by unfold B; positivity
  have hr : 0 ≤ Ri := sqrt_nonneg _
  have ht : 0 < 3 * Δ := by positivity
  have hex : ∃ R P H Z w, Balances (3 * Δ) μ a γ N Ri B R P H Z w := by
    rcases hn.eq_or_lt with he | hpos
    · rw [← he]
      exact ⟨_, _, _, _, _, uniform_solution ht hm ha hg hr hb⟩
    · have hphase : frequency γ N * (3 * Δ) ≤ π := by
        rw [mul_left_comm, ← mul_assoc]
        exact hp
      exact ⟨_, _, _, _, _, stratified_solution ht hm ha hg hr hb hpos hphase⟩
  obtain ⟨R, P, H, Z, w, h⟩ := hex
  have hcode : phaseCode γ N Δ = z := by
    unfold phaseCode
    rw [hθ]
    unfold θ
    rw [cos_arccos (by linarith only [hz]) (by linarith only [hz'])]
    ring
  have hinc : increment μ a γ N B Δ = u := by
    unfold increment B
    rw [hθ]
    field_simp
  have hi' : Ri ^ 4 = i := by
    unfold Ri
    rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hi]
  refine ⟨hn, hp, R, P, H, Z, w, h, ?_⟩
  obtain ⟨_, _, _, _, hsamples⟩ := three_samples h hn hd le_rfl hp
  simpa only [hi', hinc, hcode] using hsamples

/-- Physical realizability of three fourth powers, with coefficients and
sampling interval fixed and the release magnitude and stratification free. -/
def Measured (μ a γ Δ p q r : ℝ) : Prop :=
  ∃ N Ri B R P H Z w, 0 ≤ N ∧ 3 * frequency γ N * Δ ≤ π ∧
    Balances (3 * Δ) μ a γ N Ri B R P H Z w ∧
    p = R Δ ^ 4 ∧ q = R (2 * Δ) ^ 4 ∧ r = R (3 * Δ) ^ 4

/-- The algebraic observation model has exactly the physically realizable
triples, including both endpoints of the phase range. -/
theorem measured_iff {p q r : ℝ} (hm : 0 < μ) (ha : 0 < a) (hg : 0 < γ) (hd : 0 < Δ) :
    Measured μ a γ Δ p q r ↔ ∃ i u z : ℝ,
      0 ≤ i ∧ 0 < u ∧ 2 ≤ z ∧ z ≤ 3 ∧ p = i + u ∧ q = i + (z + 1) * u ∧ r = i + z ^ 2 * u := by
  constructor
  · rintro ⟨N, Ri, B, R, P, H, Z, w, hn, hp, h, rfl, rfl, rfl⟩
    exact ⟨Ri ^ 4, increment μ a γ N B Δ, phaseCode γ N Δ, three_samples h hn hd le_rfl hp⟩
  · rintro ⟨i, u, z, hi, hu, hz, hz', rfl, rfl, rfl⟩
    obtain ⟨hn, hp, R, P, H, Z, w, h, h₁, h₂, h₃⟩ := realize hm ha hg hd hi hu hz hz'
    exact ⟨_, _, _, R, P, H, Z, w, hn, hp, h, h₁.symm, h₂.symm, h₃.symm⟩

end ThermalBalance

#print axioms ThermalBalance.phase_range
#print axioms ThermalBalance.three_samples
#print axioms ThermalBalance.calibration
#print axioms ThermalBalance.realize
#print axioms ThermalBalance.measured_iff
