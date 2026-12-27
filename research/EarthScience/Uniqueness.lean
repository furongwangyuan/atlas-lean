import PhyslibExt.EarthScience.StratifiedPlumeHeight
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the rising stratified plume

Two given rising branches at common N, F and α have identical volume, momentum and
buoyancy fluxes at every common interior height and have the same top height.
No equality of speed functions is assumed. The proof does not construct a branch.

The momentum invariant gives a continuous function of the signed buoyancy flux.
Integrating a continuous function of that flux gives the square of the volume flux.
A second primitive, based at zero buoyancy, is used only for interior arguments.
The source limit selects a common additive constant by order. This avoids an
improper integral or a differentiation at either endpoint.
-/

open Filter Set Topology Real
open PhyslibExt.EarthScience.StratifiedPlume

namespace PlumeUniqueness

noncomputable section

variable {N F α H z b : ℝ} {Q M B : ℝ → ℝ}

/-! ## Fluxes as functions of the signed buoyancy -/

private lemma constant_from_source {f : ℝ → ℝ} {c : ℝ} (hH : 0 < H)
    (h₀ : Tendsto f (𝓝[>] 0) (𝓝 c))
    (hd : ∀ x ∈ Ioo 0 H, HasDerivAt f 0 x) (hz : z ∈ Ioo 0 H) : f z = c := by
  have he : f =ᶠ[𝓝[>] 0] fun _ => f z := by
    filter_upwards [Ioo_mem_nhdsGT hH] with x hx
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (f := f) isPreconnected_Ioo
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun {y} hy => (hd y hy).deriv) hx hz
  exact tendsto_nhds_unique tendsto_const_nhds (h₀.congr' he)

/-- The negative buoyancy after overshoot is allowed in the conserved quantity. -/
theorem invariant (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    N ^ 2 * M z ^ 2 + B z ^ 2 = F ^ 2 := by
  refine constant_from_source (f := fun x => N ^ 2 * M x ^ 2 + B x ^ 2)
    h.height_pos ?_ ?_ hz
  · simpa using ((h.sourceM.pow 2).const_mul (N ^ 2)).add (h.sourceB.pow 2)
  intro x hx
  have u := h.balance x hx
  have hm := u.m_pos
  refine (((u.dM.fun_pow 2).const_mul (N ^ 2)).add (u.dB.fun_pow 2)).congr_deriv ?_
  norm_num
  field_simp
  ring

/-- Neither endpoint of the possible buoyancy range is attained during ascent. -/
theorem buoyancy_mem (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    B z ∈ Ioo (-F) F := by
  have hm := (h.balance z hz).m_pos
  have hn := h.frequency_pos
  change -F < B z ∧ B z < F
  apply abs_lt.mp
  apply (sq_lt_sq₀ (abs_nonneg _) h.source_pos.le).mp
  rw [sq_abs]
  have hp : 0 < N ^ 2 * M z ^ 2 := by positivity
  linarith only [invariant h hz, hp]

/-- Momentum on the positive rising branch at a given buoyancy flux. -/
def momentum (N F b : ℝ) := √(F ^ 2 - b ^ 2) / N

theorem momentum_at (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    momentum N F (B z) = M z := by
  have hn := h.frequency_pos
  have hm := (h.balance z hz).m_pos
  have he : F ^ 2 - B z ^ 2 = (N * M z) ^ 2 := by
    rw [mul_pow]
    linarith only [invariant h hz]
  rw [momentum, he, Real.sqrt_sq (mul_pos hn hm).le, mul_div_cancel_left₀ _ hn.ne']

private def rate (N F α b : ℝ) := 4 * α * √(π * momentum N F b) / N ^ 2

private lemma rate_continuous (N F α : ℝ) : Continuous (rate N F α) := by
  have hm : Continuous (momentum N F) := by
    unfold momentum
    exact (continuous_const.sub (continuous_id.pow 2)).sqrt.div_const N
  unfold rate
  exact (continuous_const.mul (continuous_const.mul hm).sqrt).div_const _

private lemma rate_pos (hN : 0 < N) (hF : 0 < F) (hα : 0 < α) (hb : b ∈ Ioo (-F) F) :
    0 < rate N F α b := by
  have hs : b ^ 2 < F ^ 2 := by
    rw [← sq_abs]
    exact (sq_lt_sq₀ (abs_nonneg _) hF.le).mpr (abs_lt.mpr hb)
  have hm : 0 < momentum N F b := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hs)) hN
  unfold rate
  positivity

/-- The signed-buoyancy primitive for the squared volume. Its integrand is continuous
up to and including the source value F. -/
def volumeSquared (N F α b : ℝ) := ∫ t in b..F, rate N F α t

private lemma volumeSquared_rate (N F α b : ℝ) :
    HasDerivAt (volumeSquared N F α) (-rate N F α b) b := by
  have hc := rate_continuous N F α
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma at_source (N F α : ℝ) : volumeSquared N F α F = 0 := by
  simp [volumeSquared]

/-- The volume is positive on the branch, so its square identifies it uniquely. -/
theorem volume_sq_at (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    Q z ^ 2 = volumeSquared N F α (B z) := by
  refine sub_eq_zero.mp (constant_from_source
    (f := fun x => Q x ^ 2 - volumeSquared N F α (B x)) h.height_pos ?_ ?_ hz)
  · have hv := (volumeSquared_rate N F α F).continuousAt.tendsto.comp h.sourceB
    simpa [Function.comp_def, at_source] using (h.sourceQ.pow 2).sub hv
  intro x hx
  have u := h.balance x hx
  refine ((u.dQ.fun_pow 2).sub ((volumeSquared_rate N F α (B x)).comp x u.dB)).congr_deriv ?_
  rw [rate, momentum_at h hx]
  norm_num
  have he := div_mul_cancel₀ (4 * α * √(π * M x)) (pow_pos h.frequency_pos 2).ne'
  linear_combination -(Q x) * he

theorem volume_at (h : IsRisingBranch N F α H Q M B) (hz : z ∈ Ioo 0 H) :
    √(volumeSquared N F α (B z)) = Q z := by
  rw [← volume_sq_at h hz, Real.sqrt_sq (h.balance z hz).q_pos.le]

private lemma volumeSquared_pos (hN : 0 < N) (hF : 0 < F) (hα : 0 < α)
    (hb : b ∈ Ioo (-F) F) : 0 < volumeSquared N F α b := by
  have dec : StrictAntiOn (volumeSquared N F α) (Icc (-F) F) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x _ => (volumeSquared_rate N F α x).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    rw [(volumeSquared_rate N F α x).deriv]
    exact neg_lt_zero.mpr (rate_pos hN hF hα hx)
  have htop : F ∈ Icc (-F) F := ⟨(neg_lt_zero.mpr hF).le.trans hF.le, le_rfl⟩
  have hlt := dec (Ioo_subset_Icc_self hb) htop hb.2
  rwa [at_source] at hlt

/-! ## An interior primitive with a common source constant -/

private def reciprocal (N F α b : ℝ) := (N ^ 2 * √(volumeSquared N F α b))⁻¹

private lemma denominator_pos (hN : 0 < N) (hF : 0 < F) (hα : 0 < α)
    (hb : b ∈ Ioo (-F) F) : 0 < N ^ 2 * √(volumeSquared N F α b) :=
  mul_pos (pow_pos hN 2) (Real.sqrt_pos.mpr (volumeSquared_pos hN hF hα hb))

/-- The neutral-buoyancy reference makes the whole integration interval interior
whenever the argument lies strictly between -F and F. -/
def coordinate (N F α b : ℝ) := ∫ t in (0 : ℝ)..b, reciprocal N F α t

private lemma coordinate_rate (hN : 0 < N) (hF : 0 < F) (hα : 0 < α)
    (hb : b ∈ Ioo (-F) F) :
    HasDerivAt (coordinate N F α) (reciprocal N F α b) b := by
  have hc : ContinuousOn (reciprocal N F α) (Ioo (-F) F) := by
    intro x hx
    have hw := (volumeSquared_rate N F α x).continuousAt
    exact ((continuousAt_const.mul hw.sqrt).inv₀
      (denominator_pos hN hF hα hx).ne').continuousWithinAt
  have hzero : (0 : ℝ) ∈ Ioo (-F) F := ⟨neg_lt_zero.mpr hF, hF⟩
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono (ordConnected_Ioo.uIcc_subset hzero hb)).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc b hb)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hb))

theorem coordinate_strictMono (hN : 0 < N) (hF : 0 < F) (hα : 0 < α) :
    StrictMonoOn (coordinate N F α) (Ioo (-F) F) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hx => (coordinate_rate hN hF hα hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hi := interior_subset hx
  rw [(coordinate_rate hN hF hα hi).deriv]
  exact inv_pos.mpr (denominator_pos hN hF hα hi)

/-- The height and the increasing buoyancy coordinate sum to a constant. -/
theorem exists_origin (h : IsRisingBranch N F α H Q M B) :
    ∃ c : ℝ, ∀ z ∈ Ioo 0 H, coordinate N F α (B z) + z = c := by
  let f (x : ℝ) := coordinate N F α (B x) + x
  have hd (x : ℝ) (hx : x ∈ Ioo 0 H) : HasDerivAt f 0 x := by
    have u := h.balance x hx
    have hc := coordinate_rate h.frequency_pos h.source_pos h.entrainment_pos (buoyancy_mem h hx)
    refine ((hc.comp x u.dB).add (hasDerivAt_id' x)).congr_deriv ?_
    rw [reciprocal, volume_at h hx, neg_mul, mul_neg,
      inv_mul_cancel₀ (mul_pos (pow_pos h.frequency_pos 2) u.q_pos).ne']
    ring
  obtain ⟨x, hx⟩ := exists_between h.height_pos
  refine ⟨f x, fun z hz => ?_⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (f := f) isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun {y} hy => (hd y hy).deriv) hz hx

variable {K : ℝ} {q m f : ℝ → ℝ}

-- To bound the first constant, take any interior point on the first branch.
-- The second branch has strictly larger buoyancy sufficiently close to its source.
private lemma origin_le (h : IsRisingBranch N F α H Q M B)
    (g : IsRisingBranch N F α K q m f) {c d : ℝ}
    (hc : ∀ z ∈ Ioo 0 H, coordinate N F α (B z) + z = c)
    (hd : ∀ z ∈ Ioo 0 K, coordinate N F α (f z) + z = d) : c ≤ d := by
  have hzero : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x => c - x) (𝓝[>] 0) (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub hzero
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT h.height_pos] with x hx
  have hbx := buoyancy_mem h hx
  have he : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 K ∧ B x < f y := by
    filter_upwards [Ioo_mem_nhdsGT g.height_pos, g.sourceB.eventually (lt_mem_nhds hbx.2)]
      with y hy hlt using ⟨hy, hlt⟩
  obtain ⟨y, hy, hlt⟩ := he.exists
  have hs := coordinate_strictMono h.frequency_pos h.source_pos h.entrainment_pos
    hbx (buoyancy_mem g hy) hlt
  linarith only [hc x hx, hd y hy, hs, hy.1]

/-! ## Equality on the common interior and uniqueness of the level of rest -/

/-- All three fluxes agree on the common interior. No endpoint values are compared. -/
theorem profile_unique (h : IsRisingBranch N F α H Q M B)
    (g : IsRisingBranch N F α K q m f) {z : ℝ} (hz : z ∈ Ioo 0 (min H K)) :
    Q z = q z ∧ M z = m z ∧ B z = f z := by
  obtain ⟨c, hc⟩ := exists_origin h
  obtain ⟨d, hd⟩ := exists_origin g
  have he := le_antisymm (origin_le h g hc hd) (origin_le g h hd hc)
  have hx : z ∈ Ioo 0 H := ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have hy : z ∈ Ioo 0 K := ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩
  have hb : B z = f z := by
    apply (coordinate_strictMono h.frequency_pos h.source_pos h.entrainment_pos).injOn
      (buoyancy_mem h hx) (buoyancy_mem g hy)
    exact add_right_cancel ((hc z hx).trans (he.trans (hd z hy).symm))
  refine ⟨?_, ?_, hb⟩
  · rw [← volume_at h hx, ← volume_at g hy, hb]
  · rw [← momentum_at h hx, ← momentum_at g hy, hb]

-- If H exceeded K, the first speed would stay positive as the second speed tends to zero.
private lemma height_le (h : IsRisingBranch N F α H Q M B)
    (g : IsRisingBranch N F α K q m f) : H ≤ K := by
  by_contra! hlt
  have u := h.balance K ⟨g.height_pos, hlt⟩
  have hc : ContinuousAt (fun z => M z / Q z) K :=
    u.dM.continuousAt.div u.dQ.continuousAt u.q_pos.ne'
  have he : (fun z => M z / Q z) =ᶠ[𝓝[<] K] fun z => m z / q z := by
    filter_upwards [Ioo_mem_nhdsLT g.height_pos] with z hz
    have hi : z ∈ Ioo 0 (min H K) := ⟨hz.1, lt_min (hz.2.trans hlt) hz.2⟩
    obtain ⟨hq, hm, _⟩ := profile_unique h g hi
    rw [hq, hm]
  exact (div_pos u.m_pos u.q_pos).ne'
    (tendsto_nhds_unique_of_eventuallyEq hc.continuousWithinAt g.top he)

/-- The top height of a given rising branch is unique at fixed N, F and α. -/
theorem height_unique (h : IsRisingBranch N F α H Q M B)
    (g : IsRisingBranch N F α K q m f) : H = K :=
  le_antisymm (height_le h g) (height_le g h)

/-- Only the existence of a reference branch is needed for this height law. The
matching normalized speed profile follows from the differential equations. -/
theorem height_from_reference (h : IsRisingBranch N F α H Q M B)
    (g : IsRisingBranch 1 1 α K q m f) : H = K * lengthScale N F :=
  h.normalize.2.trans (congrArg (fun x => x * lengthScale N F) (height_unique h.normalize.1 g))

/-- Any two positive frequencies and source strengths at fixed entrainment give
the same normalized top height whenever both rising branches are supplied. -/
theorem normalized_height_unique {N' F' : ℝ}
    (h : IsRisingBranch N F α H Q M B) (g : IsRisingBranch N' F' α K q m f) :
    H / lengthScale N F = K / lengthScale N' F' :=
  height_unique h.normalize.1 g.normalize.1

end

end PlumeUniqueness

#print axioms PlumeUniqueness.invariant
#print axioms PlumeUniqueness.buoyancy_mem
#print axioms PlumeUniqueness.momentum_at
#print axioms PlumeUniqueness.volume_sq_at
#print axioms PlumeUniqueness.volume_at
#print axioms PlumeUniqueness.coordinate_strictMono
#print axioms PlumeUniqueness.exists_origin
#print axioms PlumeUniqueness.profile_unique
#print axioms PlumeUniqueness.height_unique
#print axioms PlumeUniqueness.height_from_reference
#print axioms PlumeUniqueness.normalized_height_unique
