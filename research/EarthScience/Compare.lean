import PhyslibExt.EarthScience.PurePlume
import PhyslibExt.EarthScience.StratifiedPlumeHeight
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict interior comparison of two point-source plumes

Local supplement to the two ATLAS plume laws. The proof uses one-sided source limits.
Writing G = √(πM), the strict inequalities
  5π²BQ² < 8αG⁵ < 5π²FQ²
hold throughout ascent. The lower bound controls the radius derivative, the upper
bound controls the fifth power of the derivative of Q^(3/5). The top limit is
used only for the height criterion and the weak-stratification limit. No buoyancy
sign restriction is added.
-/

open PhyslibExt.EarthScience.StratifiedPlume
open Filter Real Set Topology

namespace PlumeComparison

noncomputable section

variable {N F α H z : ℝ} {Q M B : ℝ → ℝ}

/-- The homogeneous law in exactly the normalization of PurePlume. -/
def pureFlux (α F x : ℝ) : ℝ :=
  6 / 5 * (9 / 10 : ℝ) ^ (1 / 3 : ℝ) * π ^ (2 / 3 : ℝ) *
    α ^ (4 / 3 : ℝ) * F ^ (1 / 3 : ℝ) * x ^ (5 / 3 : ℝ)

/-- Speed of the homogeneous reference disk of radius (6/5)αx. -/
def pureSpeed (α F x : ℝ) : ℝ :=
  pureFlux α F x / (π * (6 / 5 * α * x) ^ 2)

private def G (M : ℝ → ℝ) (x : ℝ) := √(π * M x)

/-- A lower comparison tending to zero suffices, even for a singular quotient. -/
private lemma from_lower {f g : ℝ → ℝ}
    (h₀ : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hle : ∀ x ∈ Ioo 0 H, g x ≤ f x)
    (hd : ∀ x ∈ Ioo 0 H, ∃ d, HasDerivAt f d x ∧ 0 < d)
    (hz : z ∈ Ioo 0 H) : 0 < f z := by
  have hmono : StrictMonoOn f (Ioo 0 H) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · intro x hx
      obtain ⟨_, h, _⟩ := hd x hx
      exact h.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_, h, hp⟩ := hd x (interior_subset hx)
      rwa [h.deriv]
  obtain ⟨y, hy, hyz⟩ := exists_between hz.1
  have hiy : y ∈ Ioo 0 H := ⟨hy, hyz.trans hz.2⟩
  have hnonneg : 0 ≤ f y := by
    refine le_of_tendsto h₀ ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with x hx
    have hix : x ∈ Ioo 0 H := ⟨hx.1, hx.2.trans hiy.2⟩
    exact (hle x hix).trans (hmono hix hiy hx.2).le
  exact hnonneg.trans_lt (hmono hiy hz hyz)

private lemma from_zero {f : ℝ → ℝ}
    (h₀ : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ x ∈ Ioo 0 H, ∃ d, HasDerivAt f d x ∧ 0 < d)
    (hz : z ∈ Ioo 0 H) : 0 < f z :=
  from_lower h₀ (fun _ _ => le_rfl) hd hz

private lemma g_pos (u : BalanceAt N α Q M B z) : 0 < G M z :=
  Real.sqrt_pos.mpr (mul_pos pi_pos u.m_pos)

private lemma volume_rate (u : BalanceAt N α Q M B z) :
    HasDerivAt Q (2 * α * G M z) z := u.dQ

private lemma g_rate (u : BalanceAt N α Q M B z) :
    ∃ d, HasDerivAt (G M) d z ∧ 2 * G M z ^ 3 * d = π ^ 2 * B z * Q z := by
  let d := π * (Q z * B z / M z) / (2 * G M z)
  have hM := u.m_pos
  have hg := g_pos u
  refine ⟨d, (u.dM.const_mul π).sqrt (mul_pos pi_pos hM).ne', ?_⟩
  have hsq : G M z ^ 2 = π * M z := Real.sq_sqrt (mul_pos pi_pos hM).le
  have hmul : 2 * G M z * d = π * (Q z * B z / M z) :=
    mul_div_cancel₀ _ (mul_pos zero_lt_two hg).ne'
  rw [show 2 * G M z ^ 3 * d = G M z ^ 2 * (2 * G M z * d) by ring, hmul, hsq]
  field_simp

private lemma buoyancy_lt (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    B z < F := by
  have h₀ : Tendsto (fun x => F - B x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := F)).sub h.sourceB
  refine sub_pos.mp (from_zero (f := fun x => F - B x) h₀ ?_ hz)
  intro x hx
  have u := h.balance x hx
  refine ⟨_, (hasDerivAt_const x F).sub u.dB, ?_⟩
  exact sub_pos.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos h.frequency_pos 2)) u.q_pos)

/-- Two different comparisons with the same source. In particular the left inequality
stays valid when the current buoyancy is negative. -/
theorem flux_bounds (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    5 * π ^ 2 * B z * Q z ^ 2 < 8 * α * √(π * M z) ^ 5 ∧
    8 * α * √(π * M z) ^ 5 < 5 * π ^ 2 * F * Q z ^ 2 := by
  have hg₀ : Tendsto (G M) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun x => √(π * M x)) (𝓝[>] 0) (𝓝 0)
    simpa using (h.sourceM.const_mul π).sqrt
  have ht := (hg₀.pow 5).const_mul (8 * α)
  have ht' := ((h.sourceB.const_mul (5 * π ^ 2)).mul (h.sourceQ.pow 2))
  constructor
  · refine sub_pos.mp (from_zero
      (f := fun x => 8 * α * G M x ^ 5 - 5 * π ^ 2 * B x * Q x ^ 2)
      (by simpa using ht.sub ht') ?_ hz)
    intro x hx
    have u := h.balance x hx
    obtain ⟨d, hd, he⟩ := g_rate u
    have hN := h.frequency_pos
    have hQ := u.q_pos
    refine ⟨5 * π ^ 2 * N ^ 2 * Q x ^ 3, ?_, by positivity⟩
    refine (((hd.fun_pow 5).const_mul (8 * α)).sub
      ((u.dB.const_mul (5 * π ^ 2)).mul ((volume_rate u).fun_pow 2))).congr_deriv ?_
    norm_num
    linear_combination (20 * α * G M x) * he
  · refine sub_pos.mp (from_zero
      (f := fun x => 5 * π ^ 2 * F * Q x ^ 2 - 8 * α * G M x ^ 5)
      (by simpa using ((h.sourceQ.pow 2).const_mul (5 * π ^ 2 * F)).sub ht) ?_ hz)
    intro x hx
    have u := h.balance x hx
    obtain ⟨d, hd, he⟩ := g_rate u
    have hB := sub_pos.mpr (buoyancy_lt h hx)
    have hα := h.entrainment_pos
    have hQ := u.q_pos
    have hg := g_pos u
    refine ⟨20 * α * G M x * π ^ 2 * Q x * (F - B x), ?_, by positivity⟩
    refine ((((volume_rate u).fun_pow 2).const_mul (5 * π ^ 2 * F)).sub
      ((hd.fun_pow 5).const_mul (8 * α))).congr_deriv ?_
    norm_num
    linear_combination -(20 * α * G M x) * he

/-- Strict excess of the reconstructed radius over the homogeneous radius.
The source limit of this ratio of two vanishing quantities is never assumed. -/
theorem radius_lt (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    6 / 5 * α * z < Q z / √(π * M z) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₀ : Tendsto (fun x => -(6 / 5 * α * x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.const_mul (6 / 5 * α)).neg
  refine sub_pos.mp (from_lower (f := fun x => Q x / G M x - 6 / 5 * α * x) h₀ ?_ ?_ hz)
  · intro x hx
    have u := h.balance x hx
    linarith only [div_pos u.q_pos (g_pos u)]
  intro x hx
  have u := h.balance x hx
  obtain ⟨d, hd, he⟩ := g_rate u
  have hg := g_pos u
  refine ⟨_, ((volume_rate u).fun_div hd hg.ne').sub (hasDerivAt_const_mul (6 / 5 * α)), ?_⟩
  apply sub_pos.mpr
  apply (lt_div_iff₀ (pow_pos hg 2)).mpr
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 10 * G M x ^ 3 by positivity)
  have hbound : 5 * π ^ 2 * B x * Q x ^ 2 < 8 * α * G M x ^ 5 := (flux_bounds h hx).1
  linear_combination hbound + 5 * Q x * he

private def K (α F : ℝ) := (6 / 5 : ℝ) ^ 3 * (9 / 10) * (π ^ 2 * F) * α ^ 4

private lemma pure_cube (hα : 0 < α) (hF : 0 < F) (hz : 0 < z) :
    (pureFlux α F z) ^ 3 = K α F * z ^ 5 := by
  have h9 : 0 ≤ (9 / 10 : ℝ) := by norm_num
  unfold pureFlux K
  simp only [mul_pow, ← Real.rpow_mul_natCast h9, ← Real.rpow_mul_natCast pi_pos.le,
    ← Real.rpow_mul_natCast hα.le, ← Real.rpow_mul_natCast hF.le,
    ← Real.rpow_mul_natCast hz.le]
  norm_num
  left
  ring

private lemma slope_bound {q g : ℝ} (hq : 0 < q) (hα : 0 < α)
    (h : 8 * α * g ^ 5 < 5 * π ^ 2 * F * q ^ 2) :
    (2 * α * g * (3 / 5) * q ^ ((3 / 5 : ℝ) - 1)) ^ 5 < K α F := by
  have hc : (q ^ ((3 / 5 : ℝ) - 1)) ^ 5 * q ^ 2 = 1 := by
    rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_natCast q 2, ← Real.rpow_add hq]
    norm_num
  unfold K
  apply (mul_lt_mul_iff_left₀ (pow_pos hq 2)).mp
  linear_combination ((6 / 5) ^ 5 * α ^ 5 * g ^ 5) * hc + ((6 / 5) ^ 5 * α ^ 4 / 8) * h

/-- The stratified volume is strictly below the normalized homogeneous prediction. -/
theorem volume_lt (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    Q z < pureFlux α F z := by
  have hα := h.entrainment_pos
  have hF := h.source_pos
  let c := K α F ^ (1 / 5 : ℝ)
  have hk : 0 < K α F := by
    unfold K
    positivity
  have hc : c ^ 5 = K α F := by
    unfold c
    rw [← Real.rpow_mul_natCast hk.le]
    norm_num
  have hj : Tendsto (fun x => Q x ^ (3 / 5 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    h.sourceQ.rpow_const_nhds_zero (by norm_num)
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₀ : Tendsto (fun x => c * x - Q x ^ (3 / 5 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.const_mul c).sub hj
  have hgap : 0 < c * z - Q z ^ (3 / 5 : ℝ) := by
    refine from_zero (f := fun x => c * x - Q x ^ (3 / 5 : ℝ)) h₀ ?_ hz
    intro x hx
    have u := h.balance x hx
    refine ⟨_, (hasDerivAt_const_mul c).sub
      ((volume_rate u).rpow_const (p := 3 / 5) (.inl u.q_pos.ne')), ?_⟩
    apply sub_pos.mpr
    apply (show Odd (5 : ℕ) from ⟨2, rfl⟩).pow_lt_pow.mp
    rw [hc]
    exact slope_bound u.q_pos hα (flux_bounds h hx).2
  have hlt := (show Odd (5 : ℕ) from ⟨2, rfl⟩).pow_lt_pow.mpr (sub_pos.mp hgap)
  rw [← Real.rpow_mul_natCast (h.balance z hz).q_pos.le, mul_pow, hc] at hlt
  apply (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow_lt_pow.mp
  rw [pure_cube hα hF hz.1]
  norm_num at hlt
  exact hlt

private lemma pure_pos (hα : 0 < α) (hF : 0 < F) (hx : 0 < z) : 0 < pureFlux α F z := by
  unfold pureFlux
  positivity

private lemma pure_rate (hx : 0 < z) :
    HasDerivAt (pureFlux α F) (5 / 3 * pureFlux α F z / z) z := by
  unfold pureFlux
  refine ((Real.hasDerivAt_rpow_const (p := 5 / 3) (.inl hx.ne')).const_mul _).congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne']
  ring

private lemma ratio_derivative (h : IsRisingBranch N F α H Q M B) {x : ℝ}
    (hi : x ∈ Ioo 0 H) :
    ∃ d, HasDerivAt (fun t => Q t / pureFlux α F t) d x ∧ d < 0 := by
  have hg := g_pos (h.balance x hi)
  have hp := pure_pos h.entrainment_pos h.source_pos hi.1
  refine ⟨_, (volume_rate (h.balance x hi)).fun_div (pure_rate hi.1) hp.ne', ?_⟩
  apply div_neg_of_neg_of_pos _ (pow_pos hp 2)
  apply sub_neg.mpr
  rw [show Q x * (5 / 3 * pureFlux α F x / x) = 5 / 3 * Q x / x * pureFlux α F x by ring]
  apply mul_lt_mul_of_pos_right _ hp
  rw [lt_div_iff₀ hi.1]
  have hrad : 6 / 5 * α * x * G M x < Q x := (lt_div_iff₀ hg).mp (radius_lt h hi)
  linear_combination (5 / 3) * hrad

/-- The relative volume deficit grows strictly at every interior height. -/
theorem ratio_strictAnti (h : IsRisingBranch N F α H Q M B) :
    StrictAntiOn (fun x => Q x / pureFlux α F x) (Ioo 0 H) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
  · intro x hx
    obtain ⟨_, hd, _⟩ := ratio_derivative h hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_, hd, hn⟩ := ratio_derivative h (interior_subset hx)
    rwa [hd.deriv]

/-- Physical ratios at the same height. Both source flux and entrainment parameter
are common to the two laws. No positivity of the current buoyancy flux is assumed. -/
theorem interior_comparison (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    0 < (M z / Q z) / pureSpeed α F z ∧
    (M z / Q z) / pureSpeed α F z < Q z / pureFlux α F z ∧
    Q z / pureFlux α F z < 1 ∧ 6 / 5 * α * z < Q z / √(π * M z) := by
  have u := h.balance z hz
  have hα := h.entrainment_pos
  have hx := hz.1
  have hp := pure_pos hα h.source_pos hx
  have hg := g_pos u
  have hrad := radius_lt h hz
  have harea : 0 < π * (6 / 5 * α * z) ^ 2 := by positivity
  have hspeed : 0 < pureSpeed α F z := div_pos hp harea
  refine ⟨div_pos (div_pos u.m_pos u.q_pos) hspeed, ?_, (div_lt_one hp).mpr
    (volume_lt h hz), hrad⟩
  apply (div_lt_div_iff₀ hspeed hp).mpr
  rw [pureSpeed, show Q z * (pureFlux α F z / (π * (6 / 5 * α * z) ^ 2)) =
    Q z / (π * (6 / 5 * α * z) ^ 2) * pureFlux α F z by ring]
  apply mul_lt_mul_of_pos_right _ hp
  apply (div_lt_div_iff₀ u.q_pos harea).mpr
  have hs := pow_lt_pow_left₀ ((lt_div_iff₀ hg).mp hrad)
    (by positivity) (show (2 : ℕ) ≠ 0 by decide)
  have hsq : G M z ^ 2 = π * M z := Real.sq_sqrt (mul_pos pi_pos u.m_pos).le
  rw [mul_pow, hsq] at hs
  linear_combination hs

/-- A source-side lower estimate that stays valid through overshoot.
All the divisions in its proof have positive denominators. -/
theorem speed_lower_bound (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    B z / F < ((M z / Q z) / pureSpeed α F z) ^ 2 := by
  let r := 6 / 5 * α * z
  have u := h.balance z hz
  have hg := g_pos u
  have hp := pure_pos h.entrainment_pos h.source_pos hz.1
  have hq := u.q_pos
  have hn : 8 * α * pureFlux α F z ^ 3 = 5 * π ^ 2 * F * r ^ 5 := by
    rw [pure_cube h.entrainment_pos h.source_pos hz.1]
    unfold r K
    ring
  have hb : 5 * π ^ 2 * B z * Q z ^ 2 < 8 * α * G M z ^ 5 := (flux_bounds h hz).1
  have ha : B z / F < (r * G M z) ^ 5 / (Q z ^ 2 * pureFlux α F z ^ 3) := by
    apply (div_lt_div_iff₀ h.source_pos (by positivity)).mpr
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 5 * π ^ 2 by positivity)
    linear_combination pureFlux α F z ^ 3 * hb + G M z ^ 5 * hn
  have hs : (M z / Q z) / pureSpeed α F z = (r * G M z) ^ 2 / (Q z * pureFlux α F z) := by
    have hsquare : G M z ^ 2 = π * M z := Real.sq_sqrt (mul_pos pi_pos u.m_pos).le
    change (M z / Q z) / (pureFlux α F z / (π * r ^ 2)) = _
    rw [div_eq_mul_inv (M z / Q z), inv_div, div_mul_div_comm,
      mul_pow r (G M z), hsquare]
    ring
  have ht : r * G M z / pureFlux α F z < 1 :=
    (div_lt_one hp).mpr (((lt_div_iff₀ hg).mp (radius_lt h hz)).trans (volume_lt h hz))
  have hv := (interior_comparison h hz).1
  calc
    _ < (r * G M z) ^ 5 / (Q z ^ 2 * pureFlux α F z ^ 3) := ha
    _ = ((M z / Q z) / pureSpeed α F z) ^ 2 * (r * G M z / pureFlux α F z) := by
      rw [hs, div_pow, div_mul_div_comm]
      ring
    _ < _ := mul_lt_of_lt_one_right (pow_pos hv 2) ht

/-- The ratios approach one at the point source with N, F and α fixed.
No value of a speed or of either ratio at zero is used. -/
theorem source_ratios (h : IsRisingBranch N F α H Q M B) :
    Tendsto (fun x => (M x / Q x) / pureSpeed α F x) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun x => Q x / pureFlux α F x) (𝓝[>] 0) (𝓝 1) := by
  have hb : Tendsto (fun x => B x / F) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_self h.source_pos.ne'] using h.sourceB.div_const F
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      B x / F ≤ (M x / Q x) / pureSpeed α F x ∧
      (M x / Q x) / pureSpeed α F x ≤ Q x / pureFlux α F x ∧
      Q x / pureFlux α F x ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT h.height_pos] with x hx
    obtain ⟨hv, hlt, hup, _⟩ := interior_comparison h hx
    have hl := speed_lower_bound h hx
    rw [pow_two] at hl
    exact ⟨(hl.trans (mul_lt_of_lt_one_right hv (hlt.trans hup))).le, hlt.le, hup.le⟩
  exact ⟨hb.squeeze' tendsto_const_nhds (he.mono fun _ a => a.1)
      (he.mono fun _ a => a.2.1.trans a.2.2),
    hb.squeeze' tendsto_const_nhds (he.mono fun _ a => a.1.trans a.2.1)
      (he.mono fun _ a => a.2.2)⟩

/-- Apply both public models with common source flux and entrainment. The homogeneous
radius and speed follow from the original assumptions. -/
theorem compare_models (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H)
    {R w b Q₀ M₀ B₀ : ℝ → ℝ} {cR cw r s : ℝ}
    (hcR : 0 < cR) (hcw : 0 < cw)
    (hR : ∀ x : ℝ, 0 < x → R x = cR * x ^ r)
    (hw : ∀ x : ℝ, 0 < x → w x = cw * x ^ s)
    (hQ : ∀ x : ℝ, 0 < x → Q₀ x = π * R x ^ 2 * w x)
    (hM : ∀ x : ℝ, 0 < x → M₀ x = π * R x ^ 2 * w x ^ 2)
    (hB : ∀ x : ℝ, 0 < x → B₀ x = Q₀ x * b x)
    (hQ₀ : Tendsto Q₀ (𝓝[>] 0) (𝓝 0))
    (hM₀ : Tendsto M₀ (𝓝[>] 0) (𝓝 0))
    (hB₀ : Tendsto B₀ (𝓝[>] 0) (𝓝 F))
    (hdQ : ∀ x : ℝ, 0 < x → HasDerivAt Q₀ (2 * π * R x * α * w x) x)
    (hdM : ∀ x : ℝ, 0 < x → HasDerivAt M₀ (π * R x ^ 2 * b x) x)
    (hdB : ∀ x : ℝ, 0 < x → HasDerivAt B₀ 0 x) :
    0 < (M z / Q z) / w z ∧ (M z / Q z) / w z < Q z / Q₀ z ∧
    Q z / Q₀ z < 1 ∧ R z < Q z / √(π * M z) := by
  have eq (x : ℝ) (hx : 0 < x) : Q₀ x = pureFlux α F x :=
    EarthScience.purePlume_volumeFlux hcR hcw h.entrainment_pos h.source_pos
      hR hw hQ hM hB hQ₀ hM₀ hB₀ hdQ hdM hdB hx
  have he : Q₀ =ᶠ[𝓝 z] pureFlux α F := by
    filter_upwards [lt_mem_nhds hz.1] with x hx
    exact eq x hx
  have hd := (hdQ z hz.1).unique
    ((pure_rate (α := α) (F := F) hz.1).congr_of_eventuallyEq he)
  rw [← eq z hz.1, hQ z hz.1, eq_div_iff hz.1.ne'] at hd
  have hp : 0 < R z := by
    rw [hR z hz.1]
    exact mul_pos hcR (Real.rpow_pos_of_pos hz.1 _)
  have hv : 0 < w z := by
    rw [hw z hz.1]
    exact mul_pos hcw (Real.rpow_pos_of_pos hz.1 _)
  have hr : R z = 6 / 5 * α * z := by
    apply mul_left_cancel₀ (show 5 / 3 * π * R z * w z ≠ 0 by positivity)
    linear_combination -hd
  have hw' : w z = pureSpeed α F z := by
    unfold pureSpeed
    rw [← eq z hz.1, hQ z hz.1, ← hr]
    exact (mul_div_cancel_left₀ _ (by positivity)).symm
  rw [hw', eq z hz.1, hr]
  exact interior_comparison h hz

/-- The primitive of the homogeneous volume flux which vanishes at the source. -/
private def integrated (α F z : ℝ) : ℝ := 3 / 8 * z * pureFlux α F z

private lemma integrated_rate (hz : 0 < z) :
    HasDerivAt (integrated α F) (pureFlux α F z) z := by
  refine ((hasDerivAt_const_mul (3 / 8 : ℝ)).mul
    (pure_rate (α := α) (F := F) hz)).congr_deriv ?_
  field_simp
  ring

private lemma integrated_zero (α F : ℝ) :
    Tendsto (integrated α F) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (pureFlux α F) := by
    unfold pureFlux
    exact continuous_const.mul (continuous_id.rpow_const (fun _ => .inr (by norm_num)))
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  change Tendsto (fun x => 3 / 8 * x * pureFlux α F x) (𝓝[>] 0) (𝓝 0)
  simpa using (ht.const_mul (3 / 8)).mul
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)

/-- At any fixed height the comparison error envelope is exactly quadratic in N. -/
def envelope (N α F z : ℝ) := N ^ 2 * integrated α F z / F

private lemma buoyancy_upper (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    1 - B z / F < envelope N α F z := by
  have h₀ : Tendsto (fun x => N ^ 2 * integrated α F x - (F - B x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((integrated_zero α F).const_mul (N ^ 2)).sub
      ((tendsto_const_nhds (x := F)).sub h.sourceB)
  have hl : F - B z < N ^ 2 * integrated α F z := by
    refine sub_pos.mp (from_zero (f := fun x => N ^ 2 * integrated α F x - (F - B x))
      h₀ ?_ hz)
    intro x hx
    refine ⟨N ^ 2 * (pureFlux α F x - Q x), ?_,
      mul_pos (pow_pos h.frequency_pos 2) (sub_pos.mpr (volume_lt h hx))⟩
    refine (((integrated_rate (α := α) (F := F) hx.1).const_mul (N ^ 2)).sub
      ((hasDerivAt_const x F).sub (h.balance x hx).dB)).congr_deriv ?_
    ring
  have hdiv := div_lt_div_of_pos_right hl h.source_pos
  rw [sub_div, div_self h.source_pos.ne'] at hdiv
  exact hdiv

/-- The speed deficit has a quadratic bound without any endpoint inversion. -/
theorem error_bound (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    1 - ((M z / Q z) / pureSpeed α F z) ^ 2 < envelope N α F z :=
  (sub_lt_sub_left (speed_lower_bound h hz) 1).trans (buoyancy_upper h hz)

/-- The quadratic buoyancy prediction has a positive, explicitly bounded quartic
remainder. The estimate holds throughout the open branch, even above neutrality. -/
theorem buoyancy_remainder (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    0 < B z / F - (1 - envelope N α F z) ∧
    B z / F - (1 - envelope N α F z) < envelope N α F z ^ 2 := by
  have hN := h.frequency_pos
  have hj (x : ℝ) (hx : 0 < x) : 0 < integrated α F x :=
    mul_pos (by positivity) (pure_pos h.entrainment_pos h.source_pos hx)
  have h₀ : Tendsto (fun x => F - B x - Q x / pureFlux α F x * (N ^ 2 * integrated α F x))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := F)).sub h.sourceB).sub
      ((source_ratios h).2.mul ((integrated_zero α F).const_mul (N ^ 2)))
  have hl : Q z / pureFlux α F z * (N ^ 2 * integrated α F z) < F - B z := by
    refine sub_pos.mp (from_zero
      (f := fun x => F - B x - Q x / pureFlux α F x * (N ^ 2 * integrated α F x))
      h₀ ?_ hz)
    intro x hx
    obtain ⟨d, hd, hn⟩ := ratio_derivative h hx
    have hp := pure_pos h.entrainment_pos h.source_pos hx.1
    refine ⟨-d * (N ^ 2 * integrated α F x), ?_,
      mul_pos (neg_pos.mpr hn) (mul_pos (pow_pos hN 2) (hj x hx.1))⟩
    refine (((hasDerivAt_const x F).sub (h.balance x hx).dB).sub
      (hd.mul ((integrated_rate (α := α) (F := F) hx.1).const_mul (N ^ 2)))).congr_deriv ?_
    linear_combination -(N ^ 2) * (div_mul_cancel₀ (Q x) hp.ne')
  have hw : Q z / pureFlux α F z * envelope N α F z < 1 - B z / F := by
    have hw := div_lt_div_of_pos_right hl h.source_pos
    rw [mul_div_assoc, sub_div, div_self h.source_pos.ne'] at hw
    exact hw
  obtain ⟨hv, hlt, hup, _⟩ := interior_comparison h hz
  have hvv := mul_lt_of_lt_one_right hv (hlt.trans hup)
  have he := error_bound h hz
  rw [pow_two] at he
  have hq : 1 - Q z / pureFlux α F z < envelope N α F z := by
    linarith only [hvv, he, hlt]
  have hepos : 0 < envelope N α F z :=
    div_pos (mul_pos (pow_pos hN 2) (hj z hz.1)) h.source_pos
  constructor
  · linarith only [buoyancy_upper h hz]
  · rw [pow_two]
    linarith only [hw, mul_lt_mul_of_pos_right hq hepos]

/-- The actual top condition forces the same envelope to reach at least one.
The limit is taken from below, with no values of the branch imposed at H. -/
theorem envelope_at_top (h : IsRisingBranch N F α H Q M B) :
    1 ≤ envelope N α F H := by
  have hα := h.entrainment_pos
  have hH := h.height_pos
  have harea : 0 < π * (6 / 5 * α * H) ^ 2 := by positivity
  have hp : 0 < pureSpeed α F H := div_pos (pure_pos hα h.source_pos hH) harea
  have ht : Tendsto (fun x : ℝ => x) (𝓝[<] H) (𝓝 H) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (pureSpeed α F) (𝓝[<] H) (𝓝 (pureSpeed α F H)) :=
    ((pure_rate (α := α) (F := F) hH).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
      (((ht.const_mul (6 / 5 * α)).pow 2).const_mul π) harea.ne'
  have he : Tendsto (envelope N α F) (𝓝[<] H) (𝓝 (envelope N α F H)) :=
    (((integrated_rate (α := α) (F := F) hH).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).const_mul (N ^ 2)).div_const F
  have hv : Tendsto (fun x => 1 - ((M x / Q x) / pureSpeed α F x) ^ 2)
      (𝓝[<] H) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((h.top.div hs hp.ne').pow 2)
  refine le_of_tendsto_of_tendsto hv he ?_
  filter_upwards [Ioo_mem_nhdsLT hH] with x hx using (error_bound h hx).le

/-- A small envelope certifies that the requested height is below the top. -/
theorem interior_of_small_envelope (h : IsRisingBranch N F α H Q M B) (hz : 0 < z)
    (hs : envelope N α F z < 1) : z ∈ Ioo 0 H := by
  have hmono : StrictMonoOn (integrated α F) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun _ hx => (integrated_rate hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(integrated_rate (α := α) (F := F) hx').deriv]
    exact pure_pos h.entrainment_pos h.source_pos hx'
  refine ⟨hz, lt_of_not_ge ?_⟩
  intro hle
  have hv := hmono.monotoneOn h.height_pos hz hle
  have hsmall : envelope N α F H ≤ envelope N α F z :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (sq_nonneg N)) h.source_pos.le
  exact (envelope_at_top h).not_gt (hsmall.trans_lt hs)

/-- Fixed-height limit for any family of the submitted branches at all sufficiently
small positive frequencies. No continuity in N or common scaled profile is required. -/
theorem weak_stratification {top : ℝ → ℝ} {q m b : ℝ → ℝ → ℝ}
    (h : ∀ᶠ n in 𝓝[>] (0 : ℝ), IsRisingBranch n F α (top n) (q n) (m n) (b n))
    (hz : 0 < z) :
    (∀ᶠ n in 𝓝[>] (0 : ℝ), z ∈ Ioo 0 (top n)) ∧
    Tendsto (fun n => (m n z / q n z) / pureSpeed α F z) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun n => q n z / pureFlux α F z) (𝓝[>] 0) (𝓝 1) := by
  have hn : Tendsto (fun n : ℝ => n) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun n => envelope n α F z) (𝓝[>] 0) (𝓝 0) := by
    simpa [envelope] using ((hn.pow 2).mul_const (integrated α F z)).div_const F
  have hlo : Tendsto (fun n => 1 - envelope n α F z) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  have he : ∀ᶠ n in 𝓝[>] (0 : ℝ), z ∈ Ioo 0 (top n) ∧
      1 - envelope n α F z ≤ (m n z / q n z) / pureSpeed α F z ∧
      (m n z / q n z) / pureSpeed α F z ≤ q n z / pureFlux α F z ∧
      q n z / pureFlux α F z ≤ 1 := by
    filter_upwards [h, hzero.eventually (gt_mem_nhds zero_lt_one)] with n hb hsmall
    have hi := interior_of_small_envelope hb hz hsmall
    obtain ⟨hv, hlt, hup, _⟩ := interior_comparison hb hi
    have hl := error_bound hb hi
    rw [pow_two] at hl
    have hlin := mul_lt_of_lt_one_right hv (hlt.trans hup)
    exact ⟨hi, by linarith only [hl, hlin], hlt.le, hup.le⟩
  exact ⟨he.mono fun _ a => a.1,
    hlo.squeeze' tendsto_const_nhds (he.mono fun _ a => a.2.1)
      (he.mono fun _ a => a.2.2.1.trans a.2.2.2),
    hlo.squeeze' tendsto_const_nhds (he.mono fun _ a => a.2.1.trans a.2.2.1)
      (he.mono fun _ a => a.2.2.2)⟩

end

end PlumeComparison

#print axioms PlumeComparison.flux_bounds
#print axioms PlumeComparison.radius_lt
#print axioms PlumeComparison.volume_lt
#print axioms PlumeComparison.ratio_strictAnti
#print axioms PlumeComparison.interior_comparison
#print axioms PlumeComparison.speed_lower_bound
#print axioms PlumeComparison.source_ratios
#print axioms PlumeComparison.compare_models
#print axioms PlumeComparison.error_bound
#print axioms PlumeComparison.buoyancy_remainder
#print axioms PlumeComparison.envelope_at_top
#print axioms PlumeComparison.interior_of_small_envelope
#print axioms PlumeComparison.weak_stratification
