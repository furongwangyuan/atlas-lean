import PhyslibExt.EarthScience.Theis.Series
import Ratio
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The exact one-reading envelope for the Theis model

One positive reading leaves a one-parameter family of positive coefficient
pairs. Its projection onto storativity has a unique maximum. Below that
maximum there are two distinct transmissivities for each positive level.
-/

namespace TheisEnvelope

open PhyslibExt.EarthScience.Theis Real Filter Set Topology
open TheisRatio (well_upper well_pos well_at_zero)

noncomputable section

variable {u s : ℝ}

/-- Dimensionless factor in the storativity inferred from one reading. -/
def profile (u : ℝ) : ℝ := u * wellFunction u

private def score (u : ℝ) : ℝ := exp u * wellFunction u

theorem profile_pos (hu : 0 < u) : 0 < profile u :=
  mul_pos hu (well_pos hu)

/-- The stationary equation is W(u) = exp(-u). -/
theorem profile_rate (hu : 0 < u) :
    HasDerivAt profile (wellFunction u - exp (-u)) u := by
  apply ((hasDerivAt_id' u).mul (hasDerivAt_wellFunction hu)).congr_deriv
  field_simp
  ring

private theorem score_rate (hu : 0 < u) :
    HasDerivAt score (exp u * (wellFunction u - exp (-u)/u)) u := by
  apply ((hasDerivAt_exp u).mul (hasDerivAt_wellFunction hu)).congr_deriv
  ring

private theorem decreasing_score : StrictAntiOn score (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun _ hu => (score_rate hu).continuousAt.continuousWithinAt
  · intro u hu
    have h : 0 < u := interior_subset hu
    rw [(score_rate h).deriv]
    exact mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr (well_upper h))

private theorem score_eq (hu : 0 < u) : score u - 1 = exp u * deriv profile u := by
  rw [(profile_rate hu).deriv, mul_sub, score, ← exp_add, add_neg_cancel, exp_zero]

private theorem peak_exists : ∃ u ∈ Ioo (0:ℝ) 1, score u = 1 := by
  have h₁ : score 1 < 1 := by
    have h := well_upper (show (0:ℝ) < 1 by norm_num)
    rw [div_one] at h
    have he := mul_lt_mul_of_pos_left h (exp_pos 1)
    rw [← exp_add, add_neg_cancel, exp_zero] at he
    exact he
  obtain ⟨x, hx, hw⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).and
    (well_at_zero.eventually (eventually_gt_atTop 1))).exists
  have h₀ : 1 < score x := hw.trans_le (le_mul_of_one_le_left (well_pos hx.1).le
    (one_le_exp_iff.mpr hx.1.le))
  have hc : ContinuousOn score (Icc x 1) :=
    fun _ hu => (score_rate (hx.1.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨v, hv, he⟩ := intermediate_value_Ioo' hx.2.le hc (show 1 ∈ Ioo _ _ from ⟨h₁,h₀⟩)
  exact ⟨v, ⟨hx.1.trans hv.1, hv.2⟩, he⟩

/-- The unique positive stationary argument, independent of the reading. -/
def peak : ℝ := peak_exists.choose

theorem peak_mem : peak ∈ Ioo (0:ℝ) 1 := peak_exists.choose_spec.1

private theorem score_peak : score peak = 1 := peak_exists.choose_spec.2

theorem peak_equation : wellFunction peak = exp (-peak) := by
  apply mul_left_cancel₀ (exp_pos peak).ne'
  rw [← exp_add, add_neg_cancel, exp_zero]
  exact score_peak

/-- The derivative changes sign exactly once on the positive half-line. -/
theorem derivative_signs (hu : 0 < u) :
    (0 < deriv profile u ↔ u < peak) ∧ (deriv profile u = 0 ↔ u = peak) ∧
    (deriv profile u < 0 ↔ peak < u) := by
  have he := score_eq hu
  rw [← score_peak] at he
  have hs := decreasing_score.lt_iff_gt peak_mem.1 hu
  have ht := decreasing_score.lt_iff_gt hu peak_mem.1
  constructor
  · rw [← mul_pos_iff_of_pos_left (exp_pos u), ← he, sub_pos]
    exact hs
  constructor
  · rw [← mul_eq_zero_iff_left (exp_pos u).ne', ← he, sub_eq_zero]
    exact (decreasing_score.eq_iff_eq hu peak_mem.1).trans eq_comm
  · rw [← neg_pos, ← mul_pos_iff_of_pos_left (exp_pos u), mul_neg, ← he, neg_pos, sub_neg]
    exact ht

theorem increasing : StrictMonoOn profile (Ioc 0 peak) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · exact fun _ h => (profile_rate h.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (derivative_signs hx.1).1.mpr hx.2

theorem decreasing : StrictAntiOn profile (Ici peak) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun _ h => (profile_rate (peak_mem.1.trans_le h)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (derivative_signs (peak_mem.1.trans hx)).2.2.mpr hx

/-- Every positive level lies under the peak, with equality only at the peak. -/
theorem peak_bound (hu : 0 < u) :
    profile u ≤ profile peak ∧ (profile u = profile peak ↔ u = peak) := by
  rcases le_total u peak with h | h
  · have hl : u ∈ Ioc (0:ℝ) peak := ⟨hu,h⟩
    have hr : peak ∈ Ioc (0:ℝ) peak := ⟨peak_mem.1,le_rfl⟩
    exact ⟨increasing.monotoneOn hl hr h, increasing.eq_iff_eq hl hr⟩
  · exact ⟨decreasing.antitoneOn (mem_Ici.mpr (le_refl peak)) h h,
      (decreasing.eq_iff_eq h (mem_Ici.mpr (le_refl peak))).trans eq_comm⟩

/-- The logarithmic divergence of W disappears after multiplication by u. -/
theorem profile_at_zero : Tendsto profile (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun x : ℝ => x*(x-eulerMascheroniConstant) - x*log x) :=
    (continuous_id.mul (continuous_id.sub continuous_const)).sub Real.continuous_mul_log
  have ht : Tendsto (fun x : ℝ => x*(x-eulerMascheroniConstant) - x*log x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, sub_zero] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply tendsto_const_nhds.squeeze' ht
  · exact eventually_nhdsWithin_of_forall fun _ hx => (profile_pos hx).le
  · refine eventually_nhdsWithin_of_forall fun x hx => ?_
    change 0 < x at hx
    unfold profile
    linarith only [mul_lt_mul_of_pos_left (wellFunction_log_error hx).2 hx]

theorem profile_at_top : Tendsto profile atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  apply tendsto_const_nhds.squeeze' ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (profile_pos hx).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [profile, mul_comm]
    exact ((lt_div_iff₀ hx).mp (well_upper hx)).le

private lemma left_range : Ioc 0 (profile peak) ⊆ profile '' Ioc 0 peak := by
  apply isPreconnected_Ioc.intermediate_value_Ioc ⟨peak_mem.1, le_rfl⟩
    (le_principal_iff.mpr (Ioc_mem_nhdsGT peak_mem.1)) _ profile_at_zero
  exact fun _ h => (profile_rate h.1).continuousAt.continuousWithinAt

private lemma right_range : Ioc 0 (profile peak) ⊆ profile '' Ici peak := by
  apply isPreconnected_Ici.intermediate_value_Ioc (mem_Ici.mpr (le_refl peak))
    (le_principal_iff.mpr (Ici_mem_atTop peak)) _ profile_at_top
  exact fun _ h => (profile_rate (peak_mem.1.trans_le h)).continuousAt.continuousWithinAt

/-- Every strictly positive submaximum level has exactly two positive
preimages, separated by the unique peak. -/
theorem two_roots (hs : s ∈ Ioo 0 (profile peak)) :
    ∃ l r : ℝ, 0 < l ∧ l < peak ∧ peak < r ∧
      ∀ u : ℝ, 0 < u → (profile u = s ↔ u = l ∨ u = r) := by
  obtain ⟨l, hl, el⟩ := left_range ⟨hs.1, hs.2.le⟩
  obtain ⟨r, hr, er⟩ := right_range ⟨hs.1, hs.2.le⟩
  have h₁ : l < peak := lt_of_le_of_ne hl.2 (fun h => hs.2.ne (el.symm.trans (congrArg _ h)))
  have h₂ : peak < r := lt_of_le_of_ne hr (fun h => hs.2.ne (er.symm.trans (congrArg _ h.symm)))
  refine ⟨l, r, hl.1, h₁, h₂, ?_⟩
  intro x hx
  constructor
  · intro he
    rcases le_total x peak with h | h
    · exact Or.inl (increasing.injOn ⟨hx,h⟩ hl (he.trans el.symm))
    · exact Or.inr (decreasing.injOn h hr (he.trans er.symm))
  · rintro (rfl | rfl)
    · exact el
    · exact er

/-- Fixed positive inputs and one exact positive response. -/
structure Reading where
  Q : ℝ
  r : ℝ
  t : ℝ
  a : ℝ
  hQ : 0 < Q
  hr : 0 < r
  ht : 0 < t
  ha : 0 < a

namespace Reading

variable (d : Reading) {S T : ℝ}

/-- Both coefficients are positive and reproduce the given drawdown. -/
def Fits (S T : ℝ) : Prop :=
  0 < S ∧ 0 < T ∧ theisDrawdown d.Q S T d.r d.t = d.a

def scale : ℝ := d.Q*d.t/(π*d.r^2*d.a)

def transmissivity (u : ℝ) : ℝ := d.Q*wellFunction u/(4*π*d.a)

def storativity (u : ℝ) : ℝ := d.scale * profile u

def maximum : ℝ := d.storativity peak

theorem scale_pos : 0 < d.scale := by
  obtain ⟨Q, r, t, a, hQ, hr, ht, ha⟩ := d
  unfold scale
  dsimp
  positivity

theorem transmissivity_pos (hu : 0 < u) : 0 < d.transmissivity u := by
  have hQ := d.hQ
  have ha := d.ha
  have hw := well_pos hu
  unfold transmissivity
  positivity

theorem maximum_pos : 0 < d.maximum := mul_pos d.scale_pos (profile_pos peak_mem.1)

private lemma storage_eq (u : ℝ) :
    d.storativity u = 4 * d.transmissivity u * d.t * u / d.r^2 := by
  have ha := d.ha
  have hr := d.hr
  unfold storativity scale transmissivity profile
  field_simp

/-- Every positive similarity parameter gives a valid pair and is read
back exactly from the two generated coefficients. -/
theorem generate (hu : 0 < u) :
    d.Fits (d.storativity u) (d.transmissivity u) ∧
    theisVariable (d.storativity u) (d.transmissivity u) d.r d.t = u := by
  have hT := d.transmissivity_pos hu
  have hr := d.hr
  have ht := d.ht
  have hQ := d.hQ
  have ha := d.ha
  have hw := well_pos hu
  have he : theisVariable (d.storativity u) (d.transmissivity u) d.r d.t = u := by
    rw [theisVariable, d.storage_eq]
    field_simp
  refine ⟨⟨mul_pos d.scale_pos (profile_pos hu), hT, ?_⟩, he⟩
  rw [theisDrawdown, he, transmissivity]
  field_simp

/-- Conversely, every valid pair has these parameterized coefficients. -/
theorem recover (h : d.Fits S T) :
    let u := theisVariable S T d.r d.t
    0 < u ∧ d.storativity u = S ∧ d.transmissivity u = T := by
  obtain ⟨hS, hT, he⟩ := h
  have hr := d.hr
  have ht := d.ht
  have ha := d.ha
  have hv : d.transmissivity (theisVariable S T d.r d.t) = T := by
    rw [theisDrawdown, div_mul_eq_mul_div, div_eq_iff (by positivity)] at he
    rw [transmissivity, he]
    field_simp
  refine ⟨by unfold theisVariable; positivity, ?_, hv⟩
  rw [d.storage_eq, hv, theisVariable]
  field_simp

/-- Positive similarity arguments parametrize the complete set of fits
bijectively. In particular one reading leaves infinitely many choices. -/
theorem parametrization :
    BijOn (fun u => (d.storativity u, d.transmissivity u)) (Ioi 0)
      {p : ℝ × ℝ | d.Fits p.1 p.2} := by
  refine ⟨fun _ hu => (d.generate hu).1, ?_, ?_⟩
  · intro u hu v hv he
    have h := congrArg (fun p : ℝ × ℝ => theisVariable p.1 p.2 d.r d.t) he
    exact (d.generate hu).2.symm.trans (h.trans (d.generate hv).2)
  · rintro ⟨S,T⟩ hp
    obtain ⟨hu, hs, ht⟩ := d.recover (show d.Fits S T from hp)
    exact ⟨_, hu, Prod.ext hs ht⟩

/-- The upper bound is attained exactly at the stationary argument. -/
theorem bound (h : d.Fits S T) :
    S ≤ d.maximum ∧ (S = d.maximum ↔ theisVariable S T d.r d.t = peak) := by
  obtain ⟨hu, hs, _⟩ := d.recover h
  obtain ⟨hl, he⟩ := peak_bound hu
  have hb := mul_le_mul_of_nonneg_left hl d.scale_pos.le
  refine ⟨hs.symm.trans_le hb, ?_⟩
  constructor
  · intro hS
    exact he.mp (mul_left_cancel₀ d.scale_pos.ne' (hs.trans hS))
  · intro hp
    exact hs.symm.trans (congrArg d.storativity hp)

/-- A unique transmissivity accompanies the largest possible storativity. -/
theorem unique_maximum : ∃! T : ℝ, d.Fits d.maximum T := by
  refine ⟨d.transmissivity peak, (d.generate peak_mem.1).1, ?_⟩
  intro T hT
  have hp := (d.bound hT).2.mp rfl
  exact (d.recover hT).2.2.symm.trans (congrArg d.transmissivity hp)

theorem sharp_bound : IsGreatest {S : ℝ | ∃ T, d.Fits S T} d.maximum :=
  ⟨d.unique_maximum.exists, fun _ ⟨_, h⟩ => (d.bound h).1⟩

private lemma well_decreasing : StrictAntiOn wellFunction (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun _ h => (hasDerivAt_wellFunction h).continuousAt.continuousWithinAt
  · intro u hu
    have h : 0 < u := interior_subset hu
    rw [(hasDerivAt_wellFunction h).deriv]
    exact neg_neg_of_pos (by positivity)

/-- As the similarity argument increases, transmissivity decreases strictly. -/
theorem transmissivity_decreasing : StrictAntiOn d.transmissivity (Ioi 0) := by
  intro x hx y hy h
  have ha := d.ha
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (well_decreasing hx hy h) d.hQ)
    (by positivity : 0 < 4*π*d.a)

/-- There are exactly two positive transmissivities for every strictly
positive storativity below the maximum. -/
theorem two_transmissivities (hs : S ∈ Ioo 0 d.maximum) :
    ∃ T₁ T₂ : ℝ, 0 < T₁ ∧ T₁ < T₂ ∧
      ∀ T : ℝ, d.Fits S T ↔ T = T₁ ∨ T = T₂ := by
  have hz : S/d.scale ∈ Ioo 0 (profile peak) := by
    refine ⟨div_pos hs.1 d.scale_pos, (div_lt_iff₀ d.scale_pos).mpr ?_⟩
    rw [mul_comm]
    exact hs.2
  obtain ⟨l, r, hl, hl', hr, h⟩ := two_roots hz
  have hr' := peak_mem.1.trans hr
  have hc (u : ℝ) (hu : 0 < u) : d.storativity u = S ↔ u = l ∨ u = r := by
    rw [storativity, mul_comm, ← eq_div_iff d.scale_pos.ne']
    exact h u hu
  refine ⟨d.transmissivity r, d.transmissivity l, d.transmissivity_pos hr',
    d.transmissivity_decreasing hl hr' (hl'.trans hr), ?_⟩
  intro T
  constructor
  · intro hT
    obtain ⟨hu, he, ht⟩ := d.recover hT
    rcases (hc _ hu).mp he with h₁ | h₂
    · exact Or.inr (ht.symm.trans (congrArg d.transmissivity h₁))
    · exact Or.inl (ht.symm.trans (congrArg d.transmissivity h₂))
  · rintro (rfl | rfl)
    · rw [← (hc r hr').mpr (Or.inr rfl)]
      exact (d.generate hr').1
    · rw [← (hc l hl).mpr (Or.inl rfl)]
      exact (d.generate hl).1

/-- The exact projection onto storativity is open at zero and closed at its maximum. -/
theorem storativity_range : (∃ T : ℝ, d.Fits S T) ↔ S ∈ Ioc 0 d.maximum := by
  constructor
  · rintro ⟨T, h⟩
    exact ⟨h.1, (d.bound h).1⟩
  · rintro ⟨hS, h⟩
    rcases h.eq_or_lt with rfl | hs
    · exact d.unique_maximum.exists
    obtain ⟨T, _, _, _, he⟩ := d.two_transmissivities ⟨hS, hs⟩
    exact ⟨T, (he T).mpr (Or.inl rfl)⟩

private lemma well_onto : Ioi 0 ⊆ wellFunction '' Ioi 0 := by
  intro y hy
  obtain ⟨x, hx, he⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin :
    Ioi (0:ℝ) ∈ 𝓝[>] 0)).and (well_at_zero.eventually (eventually_ge_atTop y))).exists
  exact isPreconnected_Ioi.intermediate_value_Ioc hx
    (le_principal_iff.mpr (Ioi_mem_atTop (0:ℝ)))
    (fun _ h => (hasDerivAt_wellFunction h).continuousAt.continuousWithinAt)
    tendsto_wellFunction_atTop ⟨hy, he⟩

/-- The reading imposes no upper or lower cutoff on positive transmissivity.
Each positive choice determines exactly one compatible storativity. -/
theorem any_transmissivity (hT : 0 < T) : ∃! S : ℝ, d.Fits S T := by
  have hQ := d.hQ
  have ha := d.ha
  have hp : 0 < 4*π*d.a*T/d.Q := by positivity
  obtain ⟨u, hu, hw⟩ := well_onto (mem_Ioi.mpr hp)
  change wellFunction u = 4*π*d.a*T/d.Q at hw
  have ht : d.transmissivity u = T := by
    rw [transmissivity, hw]
    field_simp
  refine ⟨d.storativity u, ht ▸ (d.generate hu).1, ?_⟩
  intro S h
  obtain ⟨hv, hs, he⟩ := d.recover h
  have hvu := d.transmissivity_decreasing.injOn hv hu (he.trans ht.symm)
  exact hs.symm.trans (congrArg d.storativity hvu)

end Reading

end

end TheisEnvelope

#print axioms TheisEnvelope.profile_pos
#print axioms TheisEnvelope.profile_rate
#print axioms TheisEnvelope.peak_mem
#print axioms TheisEnvelope.peak_equation
#print axioms TheisEnvelope.derivative_signs
#print axioms TheisEnvelope.increasing
#print axioms TheisEnvelope.decreasing
#print axioms TheisEnvelope.peak_bound
#print axioms TheisEnvelope.profile_at_zero
#print axioms TheisEnvelope.profile_at_top
#print axioms TheisEnvelope.two_roots
#print axioms TheisEnvelope.Reading.scale_pos
#print axioms TheisEnvelope.Reading.transmissivity_pos
#print axioms TheisEnvelope.Reading.maximum_pos
#print axioms TheisEnvelope.Reading.generate
#print axioms TheisEnvelope.Reading.recover
#print axioms TheisEnvelope.Reading.parametrization
#print axioms TheisEnvelope.Reading.bound
#print axioms TheisEnvelope.Reading.unique_maximum
#print axioms TheisEnvelope.Reading.sharp_bound
#print axioms TheisEnvelope.Reading.transmissivity_decreasing
#print axioms TheisEnvelope.Reading.two_transmissivities
#print axioms TheisEnvelope.Reading.storativity_range
#print axioms TheisEnvelope.Reading.any_transmissivity
