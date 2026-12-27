import Projections
import Mathlib.Topology.Order.IntermediateValue

/-!
# Initial radius bounds from three uncertain readings

The launch coordinate is the fourth power of the initial radius. We eliminate
the first increment at a fixed transformed frequency, then compare the bounds
at different frequencies. The closed slice allows zero increment. A physical
record instead requires the launch coordinate to lie strictly below all three
measurement ceilings.
-/

namespace ThermalInversion.Box

noncomputable section

variable {w : Box} {x y z i u : ℝ}

/-- Launch coordinate of the line through the two observations at coefficients a and b. -/
def intercept (a b l h : ℝ) : ℝ := l - a*(h-l)/(b-a)

/-- Least possible initial fourth power at a feasible transformed frequency. -/
def lowerI (w : Box) (z : ℝ) : ℝ :=
  max 0 (max (intercept 1 (z+1) w.l₁ w.h₂)
    (max (intercept 1 (z^2) w.l₁ w.h₃) (intercept (z+1) (z^2) w.l₂ w.h₃)))

/-- Greatest initial fourth power in the closed slice at a feasible frequency. -/
def upperI (w : Box) (z : ℝ) : ℝ :=
  min (min w.h₁ (min w.h₂ w.h₃)) (min (intercept 1 (z+1) w.h₁ w.l₂)
    (min (intercept 1 (z^2) w.h₁ w.l₃) (intercept (z+1) (z^2) w.h₂ w.l₃)))

private lemma ordered_coefficients (hz : 2 ≤ z) : 1 < z+1 ∧ z+1 < z^2 :=
  ⟨by linarith only [hz], by nlinarith only [hz]⟩

private lemma intercept_le {a b l h : ℝ} (ha : 0 < a) (hab : a < b) :
    intercept a b l h ≤ i ↔ (l-i)/a ≤ (h-i)/b := by
  rw [intercept, sub_le_comm, le_div_iff₀ (sub_pos.mpr hab),
    div_le_div_iff₀ ha (ha.trans hab)]
  constructor <;> intro h' <;> linarith only [h']

private lemma le_intercept {a b l h : ℝ} (ha : 0 < a) (hab : a < b) :
    i ≤ intercept a b h l ↔ (l-i)/b ≤ (h-i)/a := by
  rw [intercept, le_sub_comm, div_le_iff₀ (sub_pos.mpr hab),
    div_le_div_iff₀ (ha.trans hab) ha]
  constructor <;> intro h' <;> linarith only [h']

private def minInc (w : Box) (z i : ℝ) : ℝ :=
  max 0 (max ((w.l₁-i)/1) (max ((w.l₂-i)/(z+1)) ((w.l₃-i)/z^2)))

private def maxInc (w : Box) (z i : ℝ) : ℝ :=
  min ((w.h₁-i)/1) (min ((w.h₂-i)/(z+1)) ((w.h₃-i)/z^2))

private lemma slice_by_initial (hz : 2 ≤ z) :
    w.Slice z i u ↔ 0 ≤ i ∧ minInc w z i ≤ u ∧ u ≤ maxInc w z i := by
  obtain ⟨ha,hb⟩ := ordered_coefficients hz
  have h₂ := zero_lt_one.trans ha
  have h₃ := h₂.trans hb
  simp only [minInc, maxInc, max_le_iff, le_min_iff, div_one,
    div_le_iff₀ h₂, div_le_iff₀ h₃, le_div_iff₀ h₂, le_div_iff₀ h₃,
    sub_le_iff_le_add', le_sub_iff_add_le', mul_comm u]
  constructor
  · intro h
    exact ⟨h.init, ⟨h.inc, h.lo₁, h.lo₂, h.lo₃⟩, h.hi₁, h.hi₂, h.hi₃⟩
  · rintro ⟨hi, ⟨hu, l₁, l₂, l₃⟩, h₁, h₂, h₃⟩
    exact ⟨hi, hu, l₁, h₁, l₂, h₂, l₃, h₃⟩

private lemma launch_envelope (hz : 2 ≤ z) :
    0 ≤ i ∧ minInc w z i ≤ maxInc w z i ↔ w.lowerI z ≤ i ∧ i ≤ w.upperI z := by
  obtain ⟨ha,hb⟩ := ordered_coefficients hz
  have h₁ : 0 < (1 : ℝ) := zero_lt_one
  have h₂ := h₁.trans ha
  have h₃ := h₂.trans hb
  have zero {a h : ℝ} (hp : 0 < a) : 0 ≤ (h-i)/a ↔ i ≤ h := by
    rw [le_div_iff₀ hp, zero_mul, sub_nonneg]
  have diag {a h l : ℝ} (hp : 0 < a) : (l-i)/a ≤ (h-i)/a ↔ l ≤ h := by
    rw [div_le_div_iff_of_pos_right hp, sub_le_sub_iff_right]
  simp only [minInc, maxInc, lowerI, upperI, max_le_iff, le_min_iff,
    intercept_le h₁ ha, intercept_le h₁ (ha.trans hb), intercept_le h₂ hb,
    le_intercept h₁ ha, le_intercept h₁ (ha.trans hb), le_intercept h₂ hb,
    zero h₁, zero h₂, zero h₃, diag h₁, diag h₂, diag h₃, w.order₁, w.order₂, w.order₃,
    true_and, and_true]
  tauto

/-- At fixed transformed frequency these bounds are necessary and sufficient
for membership in the projection of the closed slice. -/
theorem initial_iff (hz : 2 ≤ z) :
    (∃ u, w.Slice z i u) ↔ w.lowerI z ≤ i ∧ i ≤ w.upperI z := by
  rw [← launch_envelope hz]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hi, hl, hh⟩ := (slice_by_initial hz).mp hu
    exact ⟨hi, hl.trans hh⟩
  · rintro ⟨hi, he⟩
    exact ⟨_, (slice_by_initial hz).mpr ⟨hi, he, le_rfl⟩⟩

private lemma maxInc_pos (hz : 2 ≤ z) :
    0 < maxInc w z i ↔ i < min w.h₁ (min w.h₂ w.h₃) := by
  obtain ⟨ha,hb⟩ := ordered_coefficients hz
  have h₂ := zero_lt_one.trans ha
  simp only [maxInc, lt_min_iff, div_one, lt_div_iff₀ h₂, lt_div_iff₀ (h₂.trans hb),
    zero_mul, sub_pos]

/-- A launch coordinate is physically possible exactly when the closed bounds
hold and the coordinate is strictly below every observation ceiling. -/
theorem fits_initial_iff (hl : 2 ≤ z) (hu : z ≤ 3) :
    (∃ u, w.Fits z i u) ↔ w.lowerI z ≤ i ∧ i ≤ w.upperI z ∧ i < min w.h₁ (min w.h₂ w.h₃) := by
  constructor
  · rintro ⟨u, _, _, hp, h⟩
    obtain ⟨ha,hb⟩ := (initial_iff hl).mp ⟨u,h⟩
    exact ⟨ha,hb,(maxInc_pos hl).mp (hp.trans_le ((slice_by_initial hl).mp h).2.2)⟩
  · rintro ⟨ha,hb,hc⟩
    obtain ⟨hi, he⟩ := (launch_envelope hl).mpr ⟨ha,hb⟩
    exact ⟨_, hl, hu, (maxInc_pos hl).mpr hc, (slice_by_initial hl).mpr ⟨hi,he,le_rfl⟩⟩

private lemma ratio_order (hx : 2 ≤ x) (hxy : x ≤ y) :
    1*(x+1) ≤ 1*(y+1) ∧ 1*x^2 ≤ 1*y^2 ∧ (y+1)*x^2 ≤ (x+1)*y^2 := by
  have hx' : 0 ≤ x := by linarith only [hx]
  have hs := pow_le_pow_left₀ hx' hxy 2
  have hp := mul_le_mul_of_nonneg_left hxy (mul_nonneg hx' (hx'.trans hxy))
  exact ⟨by linarith only [hxy], by linarith only [hs], by linarith only [hs,hp]⟩

private lemma intercept_mono {a b c d l h : ℝ} (hab : a < b) (hcd : c < d)
    (hr : c*b ≤ a*d) (hlh : l ≤ h) : intercept a b l h ≤ intercept c d l h := by
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (sub_pos.mpr hcd) (sub_pos.mpr hab)]
  linarith only [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hlh)]

private lemma relax_intercept {a b c d l h : ℝ} (hab : a < b) (hcd : c < d)
    (hr : c*b ≤ a*d) (hc : 0 ≤ c) (hl : i ≤ l) (hi : i ≤ intercept a b l h) :
    i ≤ intercept c d l h := by
  rcases le_total l h with hm | hm
  · exact hi.trans (intercept_mono hab hcd hr hm)
  · apply hl.trans
    rw [intercept, le_sub_comm, div_le_iff₀ (sub_pos.mpr hcd), sub_self, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hm)

/-- The lower launch bound is nondecreasing with transformed frequency. -/
theorem lowerI_mono (hx : w.Feasible x) (hxy : x ≤ y) : w.lowerI x ≤ w.lowerI y := by
  have h := feasible_iff.mp hx
  obtain ⟨ha,hb⟩ := ordered_coefficients h.lower
  obtain ⟨hc,hd⟩ := ordered_coefficients (h.lower.trans hxy)
  obtain ⟨hr,hs,ht⟩ := ratio_order h.lower hxy
  obtain ⟨hl,hu⟩ := max_lt_iff.mp h.last
  exact max_le_max le_rfl (max_le_max (intercept_mono ha hc hr h.next.le)
    (max_le_max (intercept_mono (ha.trans hb) (hc.trans hd) hs hl.le)
      (intercept_mono hb hd ht hu.le)))

/-- Upper constraints with a nonpositive reading gap are redundant. The
remaining intercepts rise with transformed frequency. -/
theorem upperI_mono (hx : w.Feasible x) (hxy : x ≤ y) : w.upperI x ≤ w.upperI y := by
  have hl := (feasible_iff.mp hx).lower
  obtain ⟨ha,hb⟩ := ordered_coefficients hl
  obtain ⟨hc,hd⟩ := ordered_coefficients (hl.trans hxy)
  obtain ⟨hr,hs,ht⟩ := ratio_order hl hxy
  have he : w.upperI x ≤ w.upperI x := le_rfl
  simp only [upperI, le_min_iff] at he ⊢
  obtain ⟨hm,h₁,h₂,h₃⟩ := he
  exact ⟨hm, relax_intercept ha hc hr zero_le_one hm.1 h₁,
    relax_intercept (ha.trans hb) (hc.trans hd) hs zero_le_one hm.1 h₂,
    relax_intercept hb hd ht (zero_lt_one.trans hc).le hm.2.1 h₃⟩

private lemma orderedI (hz : w.Feasible z) : w.lowerI z ≤ w.upperI z := by
  obtain ⟨i,u,hl,_,_,h⟩ := feasible_iff_fits.mp hz
  obtain ⟨ha,hb⟩ := (initial_iff hl).mp ⟨u,h⟩
  exact ha.trans hb

/-- The least launch coordinate is the lower slice boundary at the largest increment. -/
theorem lowerI_eq_floor (hz : w.Feasible z) : w.lowerI z = w.floorI z (w.upperU z) := by
  obtain ⟨hl,_,_,h⟩ := upper_pair hz
  apply le_antisymm ((initial_iff hl).mp ⟨_,h⟩).1
  obtain ⟨u,hu⟩ := (initial_iff hl).mpr ⟨le_rfl, orderedI hz⟩
  exact (floorI_anti hl ((increment_iff hl).mp ⟨_,hu⟩).2).trans (slice_iff.mp hu).2.1

/-- The greatest launch coordinate in the closure uses the smallest increment. -/
theorem upperI_eq_ceil (hz : w.Feasible z) : w.upperI z = w.ceilI z (w.lowerU z) := by
  have hl := (feasible_iff.mp hz).lower
  refine le_antisymm ?_ ((initial_iff hl).mp ⟨_,lower_pair hz⟩).2
  obtain ⟨u,hu⟩ := (initial_iff hl).mpr ⟨orderedI hz, le_rfl⟩
  exact (slice_iff.mp hu).2.2.trans (ceilI_anti hl ((increment_iff hl).mp ⟨_,hu⟩).1)

/-- The minimum launch and maximum increment are simultaneously physically attainable. -/
theorem lowerI_pair (hz : w.Feasible z) : w.Fits z (w.lowerI z) (w.upperU z) := by
  rw [lowerI_eq_floor hz]
  exact upper_pair hz

/-- The opposite pair is always present in the closed slice. -/
theorem upperI_pair (hz : w.Feasible z) : w.Slice z (w.upperI z) (w.lowerU z) := by
  rw [upperI_eq_ceil hz]
  exact lower_pair hz

/-- A positive initial radius can be imposed exactly when the upper launch
bound is positive. This includes an upper bound that is itself excluded. -/
theorem positive_launch_iff (hz : w.Feasible z) :
    (∃ i u, 0 < i ∧ w.Fits z i u) ↔ 0 < w.upperI z := by
  have h := feasible_iff.mp hz
  constructor
  · rintro ⟨i,u,hi,hu⟩
    exact hi.trans_le ((initial_iff h.lower).mp ⟨u,hu.2.2.2⟩).2
  · intro hp
    have hlo : 0 ≤ w.lowerI z := le_max_left _ _
    have hhi : w.upperI z ≤ min w.h₁ (min w.h₂ w.h₃) := min_le_left _ _
    have hm := ((fits_initial_iff h.lower h.upper).mp ⟨_,lowerI_pair hz⟩).2.2
    let a := (w.lowerI z + w.upperI z)/2
    obtain ⟨u,hu⟩ := (fits_initial_iff h.lower h.upper (i := a) (w := w)).mpr
      ⟨by unfold a; linarith only [orderedI hz], by unfold a; linarith only [orderedI hz],
        by unfold a; linarith only [hm,hhi]⟩
    exact ⟨a,u,by unfold a; linarith only [hlo,hp],hu⟩

/-- The upper initial bound is attained exactly when the minimum increment is positive. -/
theorem reach_upper_iff (hz : w.Feasible z) :
    (∃ u, w.Fits z (w.upperI z) u) ↔ 0 < w.lowerU z := by
  have h := feasible_iff.mp hz
  constructor
  · intro hu
    have hm := ((fits_initial_iff h.lower h.upper).mp hu).2.2
    by_contra! hn
    have he := le_antisymm hn (lowerU_nonneg w z)
    rw [upperI_eq_ceil hz, he, ceilI] at hm
    simp only [mul_zero, sub_zero, lt_self_iff_false] at hm
  · intro hp
    exact ⟨_, h.lower, h.upper, hp, upperI_pair hz⟩

open Set

private lemma lowerI_continuous (w : Box) (hx : 2 ≤ x) (y : ℝ) :
    ContinuousOn w.lowerI (Icc x y) := by
  have hc (z : ℝ) (hz : z ∈ Icc x y) := ordered_coefficients (hx.trans hz.1)
  have first : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc x y) := continuousOn_const
  have second : ContinuousOn (fun z : ℝ => z+1) (Icc x y) :=
    continuousOn_id.add continuousOn_const
  have third : ContinuousOn (fun z : ℝ => z^2) (Icc x y) := continuousOn_id.pow 2
  have line {a b : ℝ → ℝ} {l h : ℝ}
      (ha : ContinuousOn a (Icc x y)) (hb : ContinuousOn b (Icc x y))
      (hab : ∀ t ∈ Icc x y, a t < b t) :
      ContinuousOn (fun t => intercept (a t) (b t) l h) (Icc x y) :=
    continuousOn_const.sub ((ha.mul continuousOn_const).div (hb.sub ha)
      (fun t ht => (sub_pos.mpr (hab t ht)).ne'))
  exact continuousOn_const.sup ((line first second (fun z hz => (hc z hz).1)).sup
    ((line first third (fun z hz => (hc z hz).1.trans (hc z hz).2)).sup
      (line second third (fun z hz => (hc z hz).2))))

/-- Exact initial range for any box admitting a record. The endpoint with
the largest transformed frequency supplies the supremum. Intermediate
values below that slice arise along the continuous lower boundary. -/
theorem initial_range_iff (hz : w.Feasible z) :
    (∃ x u, w.Fits x i u) ↔ w.lowerI w.lowerEndpoint ≤ i ∧
      i ≤ w.upperI w.upperEndpoint ∧ i < min w.h₁ (min w.h₂ w.h₃) := by
  obtain ⟨hx, hy⟩ := endpoints hz
  constructor
  · rintro ⟨t,u,h⟩
    have ht := feasible_iff_fits.mpr ⟨_,_,h⟩
    obtain ⟨_,_,_,hl,hu⟩ := interval_iff.mp ht
    obtain ⟨ha,hb,hc⟩ := (fits_initial_iff h.1 h.2.1).mp ⟨_,h⟩
    exact ⟨(lowerI_mono hx hl).trans ha, hb.trans (upperI_mono ht hu), hc⟩
  · rintro ⟨ha,hb,hc⟩
    rcases le_total (w.lowerI w.upperEndpoint) i with hm | hm
    · have h := feasible_iff.mp hy
      exact ⟨_, (fits_initial_iff h.lower h.upper).mpr ⟨hm,hb,hc⟩⟩
    · obtain ⟨hp,hq,hr,hl,hu⟩ := interval_iff.mp hz
      have hcont := lowerI_continuous w (feasible_iff.mp hx).lower w.upperEndpoint
      obtain ⟨t,ht,he⟩ :=
        intermediate_value_Icc (hl.trans hu) hcont (show i ∈ Icc _ _ from ⟨ha,hm⟩)
      have hf : w.Feasible t := interval_iff.mpr ⟨hp,hq,hr,ht.1,ht.2⟩
      rw [← he]
      exact ⟨t,_,lowerI_pair hf⟩

/-- The launch projection also handles empty and singleton observation boxes. -/
theorem initial_global_iff :
    (∃ z u, w.Fits z i u) ↔ w.Eligible ∧ w.lowerI w.lowerEndpoint ≤ i ∧
      i ≤ w.upperI w.upperEndpoint ∧ i < min w.h₁ (min w.h₂ w.h₃) := by
  constructor
  · rintro ⟨z,u,h⟩
    have hz := feasible_iff_fits.mpr ⟨_,_,h⟩
    exact ⟨eligible_iff.mpr ⟨z,hz⟩, (initial_range_iff hz).mp ⟨_,_,h⟩⟩
  · rintro ⟨he,h⟩
    obtain ⟨z,hz⟩ := eligible_iff.mp he
    exact (initial_range_iff hz).mpr h

/-- An excluded upper launch value cannot be realized at a different frequency. -/
theorem reach_upper_global_iff (hz : w.Feasible z) :
    (∃ t u, w.Fits t (w.upperI w.upperEndpoint) u) ↔ 0 < w.lowerU w.upperEndpoint := by
  have hy := (endpoints hz).2
  have h := feasible_iff.mp hy
  rw [← reach_upper_iff hy]
  constructor
  · intro hu
    exact (fits_initial_iff h.lower h.upper).mpr
      ⟨orderedI hy, le_rfl, ((initial_range_iff hz).mp hu).2.2⟩
  · exact fun hu => ⟨_, hu⟩

/-- The right slice detects whether any positive launch is possible in the box. -/
theorem positive_box_iff (hz : w.Feasible z) :
    (∃ t i u, 0 < i ∧ w.Fits t i u) ↔ 0 < w.upperI w.upperEndpoint := by
  constructor
  · rintro ⟨t,i,u,hi,h⟩
    exact hi.trans_le ((initial_range_iff hz).mp ⟨t,u,h⟩).2.1
  · exact fun hp => ⟨_, (positive_launch_iff (endpoints hz).2).mpr hp⟩

/-- With positive launch the largest increment is attained exactly when
the least initial fourth power is positive. If the left slice admits zero
launch at this increment, a positive launch at any other frequency would
leave room to increase the increment in the left slice. -/
theorem positive_increment_upper_iff (hz : w.Feasible z) :
    (∃ t i, 0 < i ∧ w.Fits t i (w.upperU w.lowerEndpoint)) ↔ 0 < w.lowerI w.lowerEndpoint := by
  have hx := (endpoints hz).1
  have hl := (feasible_iff.mp hx).lower
  constructor
  · rintro ⟨t,i,hi,h⟩
    have ht := feasible_iff_fits.mpr ⟨_,_,h⟩
    obtain ⟨_,_,_,hxt,_⟩ := interval_iff.mp ht
    obtain ⟨_,_,hu,hs⟩ := h
    obtain ⟨ha,hb⟩ := ordered_coefficients hl
    have h₂ := zero_lt_one.trans ha
    have h₃ := h₂.trans hb
    have hm : w.upperU w.lowerEndpoint < maxInc w w.lowerEndpoint 0 := by
      simp only [maxInc, sub_zero, div_one, lt_min_iff, lt_div_iff₀ h₂, lt_div_iff₀ h₃]
      have ht₂ := mul_le_mul_of_nonneg_right (add_le_add_left hxt 1) hu.le
      have ht₃ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (show 0 ≤ w.lowerEndpoint by linarith only [hl]) hxt 2) hu.le
      exact ⟨by linarith only [hi,hs.hi₁], by linarith only [hi,hs.hi₂,ht₂],
        by linarith only [hi,hs.hi₃,ht₃]⟩
    by_contra! hn
    have h0 := (lowerI_pair hx).2.2.2
    rw [le_antisymm hn h0.init] at h0
    have hmin := ((slice_by_initial hl).mp h0).2.1
    have hmax := (slice_by_initial hl).mpr ⟨le_rfl, hmin.trans hm.le, le_rfl⟩
    exact (not_le.mpr hm) ((increment_iff hl).mp ⟨_,hmax⟩).2
  · exact fun hp => ⟨_,_,hp,lowerI_pair hx⟩

open ThermalAmplitude

/-- The same positive-launch test governs attainment of the maximal scaled
amplitude, since the weight is positive and nonincreasing. -/
theorem positive_amplitude_upper_iff (hz : w.Feasible z) :
    (∃ t i u, 0 < i ∧ w.Fits t i u ∧
      u * weight t = w.upperU w.lowerEndpoint * weight w.lowerEndpoint) ↔
      0 < w.lowerI w.lowerEndpoint := by
  have hx := (endpoints hz).1
  have hc := feasible_iff.mp hx
  constructor
  · rintro ⟨t,i,u,hi,h,he⟩
    have ht := feasible_iff_fits.mpr ⟨_,_,h⟩
    obtain ⟨_,_,_,hxt,_⟩ := interval_iff.mp ht
    have hu := ((increment_iff h.1).mp ⟨_,h.2.2.2⟩).2.trans (upperU_anti hx hxt)
    have hv : w.upperU w.lowerEndpoint ≤ u :=
      (mul_le_mul_iff_left₀ (weight_pos hc.lower hc.upper)).mp
        (he.symm.trans_le (mul_le_mul_of_nonneg_left
          (weight_antitone hc.lower hxt h.2.1) h.2.2.1.le))
    rw [le_antisymm hu hv] at h
    exact (positive_increment_upper_iff hz).mp ⟨t,i,hi,h⟩
  · exact fun hp => ⟨_,_,_,hp,lowerI_pair hx,rfl⟩

end

end ThermalInversion.Box

#print axioms ThermalInversion.Box.initial_iff
#print axioms ThermalInversion.Box.fits_initial_iff
#print axioms ThermalInversion.Box.lowerI_mono
#print axioms ThermalInversion.Box.upperI_mono
#print axioms ThermalInversion.Box.lowerI_eq_floor
#print axioms ThermalInversion.Box.upperI_eq_ceil
#print axioms ThermalInversion.Box.lowerI_pair
#print axioms ThermalInversion.Box.upperI_pair
#print axioms ThermalInversion.Box.positive_launch_iff
#print axioms ThermalInversion.Box.reach_upper_iff
#print axioms ThermalInversion.Box.initial_range_iff
#print axioms ThermalInversion.Box.initial_global_iff
#print axioms ThermalInversion.Box.reach_upper_global_iff
#print axioms ThermalInversion.Box.positive_box_iff
#print axioms ThermalInversion.Box.positive_increment_upper_iff
#print axioms ThermalInversion.Box.positive_amplitude_upper_iff
