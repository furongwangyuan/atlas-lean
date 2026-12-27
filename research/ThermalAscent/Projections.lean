import Inversion
import Curvature

/-!
# Sharp marginal bounds for the first increment and the amplitude

A fixed-z slice is a polygon in the initial fourth power and the first
increment. The closure allows zero increment. The physical model requires
strictly positive increment. See Projections.md for the interpretation.
-/

namespace ThermalInversion.Box

open ThermalAmplitude

noncomputable section

variable {w : Box} {x y z i u : ℝ}

/-- Closed constraints for the initial fourth power and the first increment. -/
structure Slice (w : Box) (z i u : ℝ) : Prop where
  init : 0 ≤ i
  inc : 0 ≤ u
  lo₁ : w.l₁ ≤ i + u
  hi₁ : i + u ≤ w.h₁
  lo₂ : w.l₂ ≤ i + (z+1)*u
  hi₂ : i + (z+1)*u ≤ w.h₂
  lo₃ : w.l₃ ≤ i + z^2*u
  hi₃ : i + z^2*u ≤ w.h₃

/-- Parameters that produce an admissible record with a strictly positive increment. -/
def Fits (w : Box) (z i u : ℝ) : Prop :=
  2 ≤ z ∧ z ≤ 3 ∧ 0 < u ∧ w.Slice z i u

/-- Parameter and observation formulations of feasibility agree. -/
theorem feasible_iff_fits : w.Feasible z ↔ ∃ i u, w.Fits z i u := by
  constructor
  · rintro ⟨p, q, r, i, u, h, hp, hp', hq, hq', hr, hr'⟩
    rw [h.first] at hp hp'
    rw [h.second] at hq hq'
    rw [h.third] at hr hr'
    exact ⟨i, u, h.lower, h.upper, h.inc, h.init, h.inc.le, hp, hp', hq, hq', hr, hr'⟩
  · rintro ⟨i, u, hl, hu, hp, h⟩
    exact ⟨i+u, i+(z+1)*u, i+z^2*u, i, u, ⟨h.init, hp, hl, hu, rfl, rfl, rfl⟩,
      h.lo₁, h.hi₁, h.lo₂, h.hi₂, h.lo₃, h.hi₃⟩

/-- Lower envelope for the first increment. -/
def lowerU (w : Box) (z : ℝ) : ℝ :=
  max 0 (max ((w.l₂-w.h₁)/z)
    (max ((w.l₃-w.h₁)/(z^2-1)) ((w.l₃-w.h₂)/(z^2-z-1))))

/-- Upper envelope for the first increment. -/
def upperU (w : Box) (z : ℝ) : ℝ :=
  min w.h₁ (min (w.h₂/(z+1)) (min (w.h₃/z^2)
    (min ((w.h₂-w.l₁)/z) (min ((w.h₃-w.l₁)/(z^2-1)) ((w.h₃-w.l₂)/(z^2-z-1))))))

/-- Lowest possible launch coordinate at fixed z and u, when feasible. -/
def floorI (w : Box) (z u : ℝ) : ℝ :=
  max 0 (max (w.l₁-u) (max (w.l₂-(z+1)*u) (w.l₃-z^2*u)))

/-- Highest possible launch coordinate at fixed z and u, when feasible. -/
def ceilI (w : Box) (z u : ℝ) : ℝ :=
  min (w.h₁-u) (min (w.h₂-(z+1)*u) (w.h₃-z^2*u))

/-- Holding the increment fixed leaves a closed interval for the launch size. -/
theorem slice_iff :
    w.Slice z i u ↔ 0 ≤ u ∧ w.floorI z u ≤ i ∧ i ≤ w.ceilI z u := by
  simp only [floorI, ceilI, max_le_iff, le_min_iff, sub_le_iff_le_add, le_sub_iff_add_le]
  constructor
  · intro h
    exact ⟨h.inc, ⟨h.init, h.lo₁, h.lo₂, h.lo₃⟩, h.hi₁, h.hi₂, h.hi₃⟩
  · rintro ⟨hu, ⟨hi, h₁, h₂, h₃⟩, k₁, k₂, k₃⟩
    exact ⟨hi, hu, h₁, k₁, h₂, k₂, h₃, k₃⟩

private lemma gaps (hz : 2 ≤ z) :
    0 < z ∧ 0 < z+1 ∧ 0 < z^2 ∧ 0 < z^2-1 ∧ 0 < z^2-z-1 := by
  constructor
  · linarith only [hz]
  constructor
  · linarith only [hz]
  exact ⟨by nlinarith only [hz], by nlinarith only [hz], by nlinarith only [hz]⟩

private lemma envelope_iff (hz : 2 ≤ z) :
    w.lowerU z ≤ u ∧ u ≤ w.upperU z ↔ 0 ≤ u ∧ w.floorI z u ≤ w.ceilI z u := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := gaps hz
  simp only [lowerU, upperU, floorI, ceilI, max_le_iff, le_min_iff,
    div_le_iff₀ h₁, div_le_iff₀ h₄, div_le_iff₀ h₅,
    le_div_iff₀ h₁, le_div_iff₀ h₂, le_div_iff₀ h₃, le_div_iff₀ h₄, le_div_iff₀ h₅]
  constructor
  · intro h
    exact ⟨h.1.1, by
      repeat' apply And.intro
      all_goals linarith only [h, w.order₁, w.order₂, w.order₃]⟩
  · intro h
    repeat' apply And.intro
    all_goals linarith only [h]

/-- Exact elimination of the initial fourth power from all six reading inequalities. -/
theorem increment_iff (hz : 2 ≤ z) :
    (∃ i, w.Slice z i u) ↔ w.lowerU z ≤ u ∧ u ≤ w.upperU z := by
  rw [envelope_iff hz]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨hu, hl, hh⟩ := slice_iff.mp hi
    exact ⟨hu, hl.trans hh⟩
  · rintro ⟨hu, he⟩
    exact ⟨_, slice_iff.mpr ⟨hu, le_rfl, he⟩⟩

variable {v : ℝ}

/-- The admissible increment interval removes just the point zero, if present. -/
theorem fits_iff (hl : 2 ≤ z) (hu : z ≤ 3) :
    (∃ i, w.Fits z i u) ↔ 0 < u ∧ w.lowerU z ≤ u ∧ u ≤ w.upperU z := by
  constructor
  · rintro ⟨i, _, _, hp, h⟩
    exact ⟨hp, (increment_iff hl).mp ⟨i, h⟩⟩
  · rintro ⟨hp, h⟩
    obtain ⟨i, hi⟩ := (increment_iff hl).mpr h
    exact ⟨i, hl, hu, hp, hi⟩

/-- Both admissible endpoint frequencies come from the same box. -/
theorem endpoints (hz : w.Feasible z) :
    w.Feasible w.lowerEndpoint ∧ w.Feasible w.upperEndpoint := by
  obtain ⟨ha, hb, hc, hl, hu⟩ := interval_iff.mp hz
  exact ⟨interval_iff.mpr ⟨ha, hb, hc, le_rfl, hl.trans hu⟩,
    interval_iff.mpr ⟨ha, hb, hc, hl.trans hu, le_rfl⟩⟩

/-- The upper increment is positive even if the lower endpoint is open. -/
theorem upperU_pos (hz : w.Feasible z) : 0 < w.upperU z := by
  obtain ⟨i, u, h, _, hp, hs⟩ := feasible_iff_fits.mp hz
  exact hp.trans_le ((increment_iff h).mp ⟨i, hs⟩).2

/-- The lower increment includes the explicit nonnegative constraint. -/
theorem lowerU_nonneg (w : Box) (z : ℝ) : 0 ≤ w.lowerU z :=
  le_max_left _ _

private lemma orderedU (hz : w.Feasible z) : w.lowerU z ≤ w.upperU z := by
  obtain ⟨i, u, h, _, _, hs⟩ := feasible_iff_fits.mp hz
  obtain ⟨hl, hu⟩ := (increment_iff h).mp ⟨i, hs⟩
  exact hl.trans hu

/-- A record at the upper increment together with the lowest allowed launch coordinate. -/
theorem upper_pair (hz : w.Feasible z) : w.Fits z (w.floorI z (w.upperU z)) (w.upperU z) := by
  obtain ⟨hl, hu, _⟩ := feasible_iff.mp hz
  obtain ⟨hp, he⟩ := (envelope_iff hl).mp ⟨orderedU hz, le_rfl⟩
  exact ⟨hl, hu, upperU_pos hz, slice_iff.mpr ⟨hp, le_rfl, he⟩⟩

/-- The opposite pair is in the closed slice, possibly with zero increment. -/
theorem lower_pair (hz : w.Feasible z) : w.Slice z (w.ceilI z (w.lowerU z)) (w.lowerU z) := by
  obtain ⟨hp, he⟩ := (envelope_iff (feasible_iff.mp hz).lower).mp ⟨le_rfl, orderedU hz⟩
  exact slice_iff.mpr ⟨hp, he, le_rfl⟩

/-- Increasing the increment weakly lowers the minimum launch coordinate at fixed z. -/
theorem floorI_anti (hz : 2 ≤ z) (hu : u ≤ v) : w.floorI z v ≤ w.floorI z u := by
  have h : 0 ≤ z+1 := by linarith only [hz]
  exact max_le_max le_rfl (max_le_max (sub_le_sub_left hu _)
    (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left hu h) _)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hu (sq_nonneg z)) _)))

/-- Increasing the increment weakly lowers the maximum launch coordinate at fixed z. -/
theorem ceilI_anti (hz : 2 ≤ z) (hu : u ≤ v) : w.ceilI z v ≤ w.ceilI z u := by
  have h : 0 ≤ z+1 := by linarith only [hz]
  exact min_le_min (sub_le_sub_left hu _)
    (min_le_min (sub_le_sub_left (mul_le_mul_of_nonneg_left hu h) _)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hu (sq_nonneg z)) _))

private lemma growing_gaps (hx : 2 ≤ x) (hxy : x ≤ y) :
    x+1 ≤ y+1 ∧ x^2 ≤ y^2 ∧ x^2-1 ≤ y^2-1 ∧ x^2-x-1 ≤ y^2-y-1 := by
  have he := pow_le_pow_left₀ (gaps hx).1.le hxy 2
  exact ⟨by linarith only [hxy], he, by linarith only [he], by
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x-1 by linarith only [hx, hxy])]⟩

private lemma relax {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) (h : c/a ≤ d) :
    c/b ≤ d :=
  (div_le_iff₀ (ha.trans_le hab)).mpr
    (((div_le_iff₀ ha).mp h).trans (mul_le_mul_of_nonneg_left hab hd))

/-- Each positive lower constraint weakens as z grows. -/
theorem lowerU_anti (hx : w.Feasible x) (hxy : x ≤ y) : w.lowerU y ≤ w.lowerU x := by
  have hl := (feasible_iff.mp hx).lower
  obtain ⟨ha, _, _, hb, hc⟩ := gaps hl
  obtain ⟨_, _, hb', hc'⟩ := growing_gaps hl hxy
  have he : w.lowerU x ≤ w.lowerU x := le_rfl
  unfold lowerU at he ⊢
  simp only [max_le_iff] at he ⊢
  obtain ⟨hp, h₁, h₂, h₃⟩ := he
  exact ⟨hp, relax ha hxy hp h₁, relax hb hb' hp h₂, relax hc hc' hp h₃⟩

/-- All six upper constraints have positive numerators for a feasible box. -/
theorem upperU_anti (hx : w.Feasible x) (hxy : x ≤ y) : w.upperU y ≤ w.upperU x := by
  have hm := feasible_iff.mp hx
  obtain ⟨ha, hb, hc, hd, he⟩ := gaps hm.lower
  obtain ⟨hb', hc', hd', he'⟩ := growing_gaps hm.lower hxy
  obtain ⟨hl, hu⟩ := max_lt_iff.mp hm.last
  exact min_le_min le_rfl (min_le_min (div_le_div_of_nonneg_left
    (w.nonneg₂.trans w.order₂) hb hb') (min_le_min
    (div_le_div_of_nonneg_left (w.nonneg₃.trans w.order₃) hc hc') (min_le_min
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hm.next.le) ha hxy) (min_le_min
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hl.le) hd hd')
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hu.le) he he')))))

/-- Numerical test for a nonempty observation box in the three-sample model. -/
def Eligible (w : Box) : Prop :=
  0 < w.h₁ ∧ w.l₁ < w.h₂ ∧ max w.l₁ w.l₂ < w.h₃ ∧ w.lowerEndpoint ≤ w.upperEndpoint

/-- The projected frequency interval is populated exactly when the strict tests and ordering hold. -/
theorem eligible_iff : w.Eligible ↔ ∃ z, w.Feasible z := by
  constructor
  · rintro ⟨ha, hb, hc, ho⟩
    exact ⟨_, interval_iff.mpr ⟨ha, hb, hc, le_rfl, ho⟩⟩
  · rintro ⟨z, hz⟩
    obtain ⟨ha, hb, hc, hl, hu⟩ := interval_iff.mp hz
    exact ⟨ha, hb, hc, hl.trans hu⟩

private lemma zero_slice :
    w.Slice z i 0 ↔ max w.l₁ (max w.l₂ w.l₃) ≤ i ∧ i ≤ min w.h₁ (min w.h₂ w.h₃) := by
  have h : 0 ≤ max w.l₁ (max w.l₂ w.l₃) := w.nonneg₁.trans (le_max_left _ _)
  rw [slice_iff]
  simp only [floorI, ceilI, mul_zero, sub_zero, le_refl, true_and, max_eq_right h]

/-- The infimum is excluded exactly when all three intervals share a reading. -/
theorem lowerU_zero_iff (hz : w.Feasible z) :
    w.lowerU z = 0 ↔ max w.l₁ (max w.l₂ w.l₃) ≤ min w.h₁ (min w.h₂ w.h₃) := by
  constructor
  · intro he
    have h := lower_pair hz
    rw [he] at h
    obtain ⟨hl, hu⟩ := zero_slice.mp h
    exact hl.trans hu
  · intro hc
    have h : ∃ i, w.Slice z i 0 := ⟨_, zero_slice.mpr ⟨le_rfl, hc⟩⟩
    exact le_antisymm ((increment_iff (feasible_iff.mp hz).lower).mp h).1 (lowerU_nonneg w z)

/-- The lower-increment witness is physical exactly when its increment is positive. -/
theorem lower_fits_iff (hz : w.Feasible z) :
    w.Fits z (w.ceilI z (w.lowerU z)) (w.lowerU z) ↔ 0 < w.lowerU z := by
  have h := feasible_iff.mp hz
  exact ⟨fun hf => hf.2.2.1, fun hu => ⟨h.lower, h.upper, hu, lower_pair hz⟩⟩

open Set

private lemma upperU_continuous (w : Box) (hx : 2 ≤ x) (y : ℝ) :
    ContinuousOn w.upperU (Icc x y) := by
  have hc (z : ℝ) (hz : z ∈ Icc x y) := gaps (hx.trans hz.1)
  have ht : ContinuousOn (fun z : ℝ => z^2) (Icc x y) := continuousOn_id.pow 2
  have ha : ContinuousOn (fun z : ℝ => z+1) (Icc x y) := continuousOn_id.add continuousOn_const
  have hb : ContinuousOn (fun z : ℝ => z^2-1) (Icc x y) := ht.sub continuousOn_const
  have hd : ContinuousOn (fun z : ℝ => z^2-z-1) (Icc x y) :=
    (ht.sub continuousOn_id).sub continuousOn_const
  exact continuousOn_const.inf
    ((continuousOn_const.div ha (fun z hz => (hc z hz).2.1.ne')).inf
      ((continuousOn_const.div ht (fun z hz => (hc z hz).2.2.1.ne')).inf
        ((continuousOn_const.div continuousOn_id (fun z hz => (hc z hz).1.ne')).inf
          ((continuousOn_const.div hb (fun z hz => (hc z hz).2.2.2.1.ne')).inf
            (continuousOn_const.div hd (fun z hz => (hc z hz).2.2.2.2.ne'))))))

private lemma marginal {a : ℝ} (f : ℝ → ℝ)
    (hpos : ∀ z, 2 ≤ z → z ≤ 3 → 0 < f z)
    (hanti : ∀ x y, 2 ≤ x → x ≤ y → y ≤ 3 → f y ≤ f x)
    (hcont : ContinuousOn f (Icc 2 3)) :
    (∃ z i u, w.Fits z i u ∧ u*f z = a) ↔
    w.Eligible ∧ 0 < a ∧ w.lowerU w.upperEndpoint * f w.upperEndpoint ≤ a ∧
      a ≤ w.upperU w.lowerEndpoint * f w.lowerEndpoint := by
  constructor
  · rintro ⟨z, i, u, h, rfl⟩
    have hz := feasible_iff_fits.mpr ⟨i, u, h⟩
    obtain ⟨hx, hy⟩ := endpoints hz
    obtain ⟨_, _, _, hl, hu⟩ := interval_iff.mp hz
    have hx' := (feasible_iff.mp hx).lower
    have hy' := (feasible_iff.mp hy).upper
    obtain ⟨hp, hm, hn⟩ := (fits_iff h.1 h.2.1).mp ⟨i, h⟩
    have hf := hpos z h.1 h.2.1
    refine ⟨eligible_iff.mpr ⟨z, hz⟩, mul_pos hp hf, ?_, ?_⟩
    · exact mul_le_mul ((lowerU_anti hz hu).trans hm) (hanti _ _ h.1 hu hy')
        (hpos _ (h.1.trans hu) hy').le hp.le
    · exact mul_le_mul (hn.trans (upperU_anti hx hl)) (hanti _ _ hx' hl h.2.1)
        hf.le (upperU_pos hx).le
  · rintro ⟨⟨ha, hb, hc, ho⟩, hp, hl, hu⟩
    have hx : w.Feasible w.lowerEndpoint := interval_iff.mpr ⟨ha, hb, hc, le_rfl, ho⟩
    have hy : w.Feasible w.upperEndpoint := interval_iff.mpr ⟨ha, hb, hc, ho, le_rfl⟩
    have hx' := (feasible_iff.mp hx).lower
    have hy' := (feasible_iff.mp hy).upper
    have he := hpos _ (hx'.trans ho) hy'
    rcases le_total a (w.upperU w.upperEndpoint * f w.upperEndpoint) with hf | hf
    · obtain ⟨i, hi⟩ := (fits_iff (hx'.trans ho) hy').mpr
        ⟨div_pos hp he, (le_div_iff₀ he).mpr hl, (div_le_iff₀ he).mpr hf⟩
      exact ⟨_, i, _, hi, div_mul_cancel₀ _ he.ne'⟩
    · have hfg : ContinuousOn (fun t => w.upperU t * f t) (Icc w.lowerEndpoint w.upperEndpoint) :=
        (upperU_continuous w hx' _).mul (hcont.mono (Icc_subset_Icc hx' hy'))
      obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' ho hfg (show a ∈ Icc _ _ from ⟨hf, hu⟩)
      have ht' : w.Feasible t := interval_iff.mpr ⟨ha, hb, hc, ht.1, ht.2⟩
      exact ⟨t, _, _, upper_pair ht', heq⟩

/-- No gaps occur in the global range of the first positive increment. -/
theorem increment_range_iff :
    (∃ z i, w.Fits z i u) ↔ w.Eligible ∧ 0 < u ∧
      w.lowerU w.upperEndpoint ≤ u ∧ u ≤ w.upperU w.lowerEndpoint := by
  simpa only [mul_one, exists_eq_right] using
    (marginal (w := w) (a := u) (fun _ => 1)
      (fun _ _ _ => by norm_num) (fun _ _ _ _ _ => le_rfl) continuousOn_const)

private lemma weight_continuous : ContinuousOn weight (Icc (2 : ℝ) 3) := by
  have h : Continuous phase :=
    (((continuous_id.sub continuous_const).div_const _).arccos).div_const _
  apply continuousOn_const.div ((Real.continuous_sinc.comp h).continuousOn.pow 2)
  intro z hz
  have hp := weight_pos hz.1 hz.2
  intro he
  change Real.sinc (phase z)^2 = 0 at he
  unfold weight at hp
  rw [he, div_zero] at hp
  exact (lt_irrefl _ hp)

/-- Exact scaled-amplitude interval, including singleton and empty boxes.
Its lower endpoint is excluded precisely when it is zero. -/
theorem amplitude_range_iff {a : ℝ} :
    (∃ z i u, w.Fits z i u ∧ u * weight z = a) ↔
    w.Eligible ∧ 0 < a ∧ w.lowerU w.upperEndpoint * weight w.upperEndpoint ≤ a ∧
      a ≤ w.upperU w.lowerEndpoint * weight w.lowerEndpoint :=
  marginal weight (fun _ => weight_pos) (fun _ _ => weight_antitone) weight_continuous

end

end ThermalInversion.Box

#print axioms ThermalInversion.Box.feasible_iff_fits
#print axioms ThermalInversion.Box.slice_iff
#print axioms ThermalInversion.Box.increment_iff
#print axioms ThermalInversion.Box.fits_iff
#print axioms ThermalInversion.Box.endpoints
#print axioms ThermalInversion.Box.upperU_pos
#print axioms ThermalInversion.Box.lowerU_nonneg
#print axioms ThermalInversion.Box.upper_pair
#print axioms ThermalInversion.Box.lower_pair
#print axioms ThermalInversion.Box.floorI_anti
#print axioms ThermalInversion.Box.ceilI_anti
#print axioms ThermalInversion.Box.lowerU_anti
#print axioms ThermalInversion.Box.upperU_anti
#print axioms ThermalInversion.Box.eligible_iff
#print axioms ThermalInversion.Box.lowerU_zero_iff
#print axioms ThermalInversion.Box.lower_fits_iff
#print axioms ThermalInversion.Box.increment_range_iff
#print axioms ThermalInversion.Box.amplitude_range_iff
