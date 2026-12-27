import Peak

/-!
# Equality of the two peak speeds at unequal inertia

For the peak parameter b let c = 1 - b be the cosine of the peak phase.
The fourth power of the ratio of the two separate maximum speeds is
κ² c² (3 - c) / (1 + c). The ratio κ compares the uniform inertia with
the stratified inertia. The release parameter d uses the stratified scales.
-/

namespace ThermalPeak

open Set

noncomputable section

/-- The ratio of fourth powers as a function of the peak cosine. -/
def ratio (κ c : ℝ) : ℝ := κ ^ 2 * (c ^ 2 * (3 - c) / (1 + c))

/-- The release parameter corresponding to a peak cosine. -/
def release (c : ℝ) : ℝ := (1 - c) * (3 - c) / (4 * c)

variable {κ c x y d b : ℝ}

/-- The change of coordinates used for the separate maxima. -/
theorem ratio_eq (hd : 0 < d) (hb : Peak d b) (κ : ℝ) :
    κ ^ 2 * (strat d b / uniform d (2 * d)) = ratio κ (1 - b) := by
  rw [peak_ratio hd hb]
  unfold ratio
  rw [show 3 - (1 - b) = 2 + b from by ring, show 1 + (1 - b) = 2 - b from by ring]

/-- Each interior cosine gives a positive release parameter and its peak. -/
theorem release_peak (hc : c ∈ Ioo (0 : ℝ) 1) :
    0 < release c ∧ Peak (release c) (1 - c) := by
  obtain ⟨h0, h1⟩ := hc
  have hp : 0 < 1 - c := by linarith
  have hq : 0 < 3 - c := by linarith
  unfold release
  refine ⟨by positivity, hp, by linarith, ?_⟩
  rw [show 1 - (1 - c) = c from by ring]
  field_simp
  ring

/-- Release size decreases strictly as the critical cosine increases. -/
theorem release_strict : StrictAntiOn release (Ioo (0 : ℝ) 1) := by
  intro x hx y hy h
  have hx' := release_peak hx
  have hy' := release_peak hy
  rcases lt_trichotomy (release y) (release x) with lt | eq | gt
  · exact lt
  · have he := (peak_exists hx'.1).unique hx'.2 (eq ▸ hy'.2 : Peak (release x) (1 - y))
    linarith
  · linarith [peak_mono hx'.2 hy'.2 gt]

/-- Strict monotonicity on the closed cosine interval, including the limiting releases. -/
theorem ratio_strict (hk : 0 < κ) : StrictMonoOn (ratio κ) (Icc (0 : ℝ) 1) := by
  intro x hx y hy h
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  unfold ratio
  apply mul_lt_mul_of_pos_left _ (pow_pos hk 2)
  apply (div_lt_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)).mpr
  have hq : 0 < 3 * (x + y) - x ^ 2 - y ^ 2 + x * y * (2 - x - y) := by
    have ha : 0 < 3 * (x + y) - x ^ 2 - y ^ 2 := by nlinarith
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg (mul_nonneg hx0 hy0) (by linarith))
  linarith [mul_pos (sub_pos.mpr h) hq]

/-- A crossing of the separate maxima occurs exactly once in the open cosine
interval whenever uniform inertia exceeds stratified inertia. -/
theorem equal_cosine (hk : 1 < κ) : ∃! c, c ∈ Ioo (0 : ℝ) 1 ∧ ratio κ c = 1 := by
  have h0 : ratio κ 0 = 0 := by simp [ratio]
  have h1 : 1 < ratio κ 1 := by
    norm_num [ratio]
    exact lt_of_lt_of_le hk (le_abs_self _)
  have cont : ContinuousOn (ratio κ) (Icc (0 : ℝ) 1) := by
    unfold ratio
    have hu : ContinuousOn (fun x : ℝ => x ^ 2 * (3 - x)) (Icc 0 1) := by fun_prop
    have hv : ContinuousOn (fun x : ℝ => 1 + x) (Icc 0 1) := by fun_prop
    have hne : ∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) + x ≠ 0 := fun x hx => by linarith [hx.1]
    exact continuousOn_const.mul (hu.div hv hne)
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc zero_le_one cont
    (show (1 : ℝ) ∈ Icc (ratio κ 0) (ratio κ 1) from ⟨by linarith, h1.le⟩)
  refine ⟨c, ⟨⟨hc.1.lt_of_ne ?_, hc.2.lt_of_ne ?_⟩, he⟩, ?_⟩
  · intro h
    rw [← h] at he
    linarith
  · intro h
    rw [h] at he
    linarith
  · rintro y ⟨hy, hy'⟩
    exact (ratio_strict (by linarith : 0 < κ)).injOn
      ⟨hy.1.le, hy.2.le⟩ hc (hy'.trans he.symm)

/-- Larger peak speeds correspond precisely to smaller release parameters. -/
theorem threshold (hk : 1 < κ) (hc : c ∈ Ioo (0 : ℝ) 1) (he : ratio κ c = 1)
    (hd : 0 < d) (hb : Peak d b) :
    (1 < κ ^ 2 * (strat d b / uniform d (2 * d)) ↔ d < release c) ∧
    (κ ^ 2 * (strat d b / uniform d (2 * d)) = 1 ↔ d = release c) := by
  have hb' : 1 - b ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hb.2.1], by linarith [hb.1]⟩
  have hed : release (1 - b) = d := by
    unfold release
    rw [div_eq_iff (by have : 0 < 1 - b := hb'.1; positivity : 4 * (1 - b) ≠ 0)]
    linarith [hb.2.2]
  have g := ratio_strict (by linarith : 0 < κ)
  have hc' : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  have hbb : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨hb'.1.le, hb'.2.le⟩
  rw [ratio_eq hd hb, ← hed]
  exact ⟨by
    conv_lhs => lhs; rw [← he]
    exact (g.lt_iff_lt hc' hbb).trans (release_strict.lt_iff_gt hb' hc).symm, by
    conv_lhs => rhs; rw [← he]
    exact (g.injOn.eq_iff hbb hc').trans (release_strict.injOn.eq_iff hb' hc).symm⟩

/-- A rational certificate for the threshold under the two ATLAS inertia conventions. -/
theorem atlas_threshold :
    ∃ c ∈ Ioo (0 : ℝ) 1, ratio (3 / 2) c = 1 ∧
      0.565640014997 < release c ∧ release c < 0.565640014998 := by
  obtain ⟨c, ⟨hc, he⟩, _⟩ := equal_cosine (by norm_num : (1 : ℝ) < 3 / 2)
  have a : (0.52265690155236 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have b : (0.52265690155237 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h := ratio_strict (by norm_num : (0 : ℝ) < 3 / 2)
  have hl := (h.lt_iff_lt ⟨a.1.le, a.2.le⟩ ⟨hc.1.le, hc.2.le⟩).mp
    (show ratio (3/2) 0.52265690155236 < ratio (3/2) c by rw [he]; norm_num [ratio])
  have hu := (h.lt_iff_lt ⟨hc.1.le, hc.2.le⟩ ⟨b.1.le, b.2.le⟩).mp
    (show ratio (3/2) c < ratio (3/2) 0.52265690155237 by rw [he]; norm_num [ratio])
  refine ⟨c, hc, he, lt_trans ?_ (release_strict hc b hu), lt_trans (release_strict a hc hl) ?_⟩
  · norm_num [release]
  · norm_num [release]

#print axioms ratio_eq
#print axioms release_peak
#print axioms release_strict
#print axioms ratio_strict
#print axioms equal_cosine
#print axioms threshold
#print axioms atlas_threshold

end

end ThermalPeak
