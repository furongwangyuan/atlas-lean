import Uniqueness

/-!
# Entrainment scaling of the top height

A positive dilation s sends a given branch at entrainment α to one at s²α.
Together with uniqueness at fixed parameters and the submitted normalization,
this implies equality of √α H / L for any two supplied rising branches.
-/

open Filter Set Topology Real
open PhyslibExt.EarthScience.StratifiedPlume

namespace PlumeUniqueness

variable {N F α H s : ℝ} {Q M B : ℝ → ℝ}

/-- Dilate the height argument and multiply only the volume flux by s.
The two factors in the volume derivative replace α by s²α. -/
theorem rescale_entrainment (h : IsRisingBranch N F α H Q M B) (hs : 0 < s) :
    IsRisingBranch N F (s ^ 2 * α) (H / s)
      (fun x => s * Q (s * x)) (fun x => M (s * x)) (fun x => B (s * x)) := by
  have hc : Continuous (fun x : ℝ => s * x) := continuous_const.mul continuous_id
  have right : MapsTo (fun x => s * x) (Ioi 0) (Ioi 0) := fun _ hx => mul_pos hs hx
  have left : MapsTo (fun x => s * x) (Iio (H / s)) (Iio H) := by
    intro x hx
    exact (mul_comm s x).trans_lt ((lt_div_iff₀ hs).mp hx)
  have src : Tendsto (fun x => s * x) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [mul_zero] using (hc.continuousWithinAt (x := 0)).tendsto_nhdsWithin right
  have dst : Tendsto (fun x => s * x) (𝓝[<] (H / s)) (𝓝[<] H) := by
    simpa only [mul_div_cancel₀ _ hs.ne'] using
      (hc.continuousWithinAt (x := H / s)).tendsto_nhdsWithin left
  refine ⟨h.frequency_pos, h.source_pos, mul_pos (pow_pos hs 2) h.entrainment_pos,
    div_pos h.height_pos hs, ?_, ?_, h.sourceM.comp src, h.sourceB.comp src, ?_⟩
  · intro x hx
    have u := h.balance (s * x) ⟨right hx.1, left hx.2⟩
    have dx : HasDerivAt (fun y => s * y) s x := hasDerivAt_const_mul s
    refine ⟨mul_pos hs u.q_pos, u.m_pos, ?_, ?_, ?_⟩
    · refine ((u.dQ.comp x dx).const_mul s).congr_deriv ?_
      ring
    · refine (u.dM.comp x dx).congr_deriv ?_
      ring
    · refine (u.dB.comp x dx).congr_deriv ?_
      ring
  · simpa only [Function.comp_apply, mul_zero] using (h.sourceQ.comp src).const_mul s
  · have hv := (h.top.comp dst).div_const s
    rw [zero_div] at hv
    refine hv.congr' (Eventually.of_forall fun x => ?_)
    change M (s * x) / Q (s * x) / s = M (s * x) / (s * Q (s * x))
    rw [div_div, mul_comm (Q (s * x)) s]

/-- At unit entrainment the same branch ends at √α times the original height. -/
theorem unit_entrainment (h : IsRisingBranch N F α H Q M B) :
    IsRisingBranch N F 1 (√α * H)
      (fun x => (√α)⁻¹ * Q ((√α)⁻¹ * x))
      (fun x => M ((√α)⁻¹ * x)) (fun x => B ((√α)⁻¹ * x)) := by
  have hα := h.entrainment_pos
  have hs := Real.sqrt_pos.mpr hα
  have he : (√α)⁻¹ ^ 2 * α = 1 := by
    rw [inv_pow, Real.sq_sqrt hα.le, inv_mul_cancel₀ hα.ne']
  have hnew := rescale_entrainment h (inv_pos.mpr hs)
  rw [he, div_inv_eq_mul, mul_comm H] at hnew
  exact hnew

/-- For arbitrary positive model parameters, all supplied rising branches have the
same value of √α H / (F/N³)^(1/4). No common speed or profile is assumed. -/
theorem universal_height {N' F' α' K : ℝ} {q m f : ℝ → ℝ}
    (h : IsRisingBranch N F α H Q M B) (g : IsRisingBranch N' F' α' K q m f) :
    √α * H / lengthScale N F = √α' * K / lengthScale N' F' :=
  normalized_height_unique (unit_entrainment h) (unit_entrainment g)

end PlumeUniqueness

#print axioms PlumeUniqueness.rescale_entrainment
#print axioms PlumeUniqueness.unit_entrainment
#print axioms PlumeUniqueness.universal_height
