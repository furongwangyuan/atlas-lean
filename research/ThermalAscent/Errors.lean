import Inversion

/-!
# Sharp error bounds from two thermal reconstructions

A secant identity gives a bound on the first increment u and the initial
fourth power i without differentiating the inverse. The optimal constants
for a fixed pair of transformed frequencies have a jump on the diagonal.
-/

namespace ThermalErrors

open ThermalInversion

noncomputable section

variable {p q r i u z p' q' r' j v w ε : ℝ}

/-- Exact finite differences of the two inverse parameters. -/
theorem secant (h : Model p q r i u z) (k : Model p' q' r' j v w) :
    (1 + z * w) * (v - u) =
      (1 - z - w) * (p' - p) + (z + w) * (q' - q) - (r' - r) ∧
    (1 + z * w) * (j - i) =
      (z * w + z + w) * (p' - p) - (z + w) * (q' - q) + (r' - r) := by
  rw [h.first, h.second, h.third, k.first, k.second, k.third]
  constructor <;> ring

/-- Optimal factor for the first increment, conditional on the pair of transformed
frequencies. Equal frequencies restrict the observation differences to a plane. -/
def factor (z w : ℝ) : ℝ :=
  if z = w then 2 / (z ^ 2 - 1) else 2 * (z + w) / (1 + z * w)

/-- Every fixed parameter pair improves strictly on the uniform constant. -/
theorem factor_lt (hz : 2 ≤ z) (hw : 2 ≤ w) : factor z w < 8 / 5 := by
  unfold factor
  split
  · have h : 0 < z ^ 2 - 1 := by nlinarith
    rw [div_lt_iff₀ h]
    nlinarith
  next h =>
    have hz' : 0 < z := by linarith
    have hw' : 0 < w := by linarith
    have hsum : 4 < z + w := by
      rcases lt_or_gt_of_ne h with hlt | hlt <;> linarith
    rw [div_lt_iff₀ (by positivity : 0 < 1 + z * w)]
    linarith only [hsum, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hw)]

private lemma scale_bound {c a x : ℝ} (hc : 0 < c) (h : |c * x| ≤ a * ε) :
    |x| ≤ a / c * ε := by
  rw [abs_mul, abs_of_pos hc, mul_comm] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  exact h

private lemma increment_bound (h : Model p q r i u z) (k : Model p' q' r' j v w)
    (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) (hr : |r' - r| ≤ ε) :
    |v - u| ≤ factor z w * ε := by
  have hz := h.lower
  have hw := k.lower
  unfold factor
  split
  next he =>
    subst w
    have hpos : 0 < z ^ 2 - 1 := by nlinarith
    apply scale_bound hpos
    have hid : (z ^ 2 - 1) * (v - u) = (r' - r) - (p' - p) := by
      rw [h.first, h.third, k.first, k.third]
      ring
    rw [hid, two_mul]
    exact (abs_sub _ _).trans (add_le_add hr hp)
  next =>
    have hz' : 0 < z := by linarith
    have hw' : 0 < w := by linarith
    apply scale_bound (by positivity : 0 < 1 + z * w)
    rw [(secant h k).1]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    have hneg : 1 - z - w < 0 := by linarith
    have hpos : 0 < z + w := by positivity
    rw [abs_mul, abs_mul, abs_of_neg hneg, abs_of_pos hpos]
    have hp' := mul_le_mul_of_nonneg_left hp (neg_nonneg.mpr hneg.le)
    have hq' := mul_le_mul_of_nonneg_left hq hpos.le
    linarith only [hp', hq', hr]

/-- The optimal bounds hold simultaneously for one common observation error. -/
theorem pair_bounds (h : Model p q r i u z) (k : Model p' q' r' j v w)
    (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) (hr : |r' - r| ≤ ε) :
    |v - u| ≤ factor z w * ε ∧ |j - i| ≤ (1 + factor z w) * ε := by
  have hu := increment_bound h k hp hq hr
  refine ⟨hu, ?_⟩
  have hid : j - i = (p' - p) - (v - u) := by
    rw [h.first, k.first]
    ring
  rw [hid, add_mul, one_mul]
  exact (abs_sub _ _).trans (add_le_add hp hu)

/-- Positive error budgets give strict bounds, including zero initial volume
and either endpoint of the ascent frequency range. -/
theorem strict_bounds (h : Model p q r i u z) (k : Model p' q' r' j v w)
    (hε : 0 < ε) (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) (hr : |r' - r| ≤ ε) :
    |v - u| < 8 / 5 * ε ∧ |j - i| < 13 / 5 * ε := by
  obtain ⟨hu, hi⟩ := pair_bounds h k hp hq hr
  have hf := factor_lt h.lower k.lower
  refine ⟨hu.trans_lt (mul_lt_mul_of_pos_right hf hε), hi.trans_lt ?_⟩
  exact mul_lt_mul_of_pos_right (by linarith only [hf]) hε

/-- Two distinct transformed frequencies allow a common alternating observation error.
The model with the smaller transformed parameter starts at zero initial volume. -/
theorem secant_pair {z w : ℝ} (hz : 2 ≤ z) (hzw : z < w) (hw : w ≤ 3) :
    let d := (w - z) * (1 + z * w) / 2
    let u := w ^ 2 - 1
    let v := z ^ 2 - 1
    let q := (z + 1) * u
    let r := z ^ 2 * u
    0 < d ∧ Model u q r 0 u z ∧ Model (u + d) (q - d) (r + d) (u - v + d) v w := by
  have hz' : 0 < z := by linarith
  have hw' : 0 < w := hz'.trans hzw
  have hd : 0 < (w - z) * (1 + z * w) / 2 := by
    have h := sub_pos.mpr hzw
    positivity
  have hv : 0 < z ^ 2 - 1 := by nlinarith
  have huv := pow_lt_pow_left₀ hzw hz'.le (by decide : (2 : ℕ) ≠ 0)
  refine ⟨hd, ⟨le_rfl, by linarith, hz, hzw.le.trans hw, ?_, ?_, ?_⟩,
    ⟨by linarith, hv, hz.trans hzw.le, hw, ?_, ?_, ?_⟩⟩ <;> ring

/-- Both constants are realized by one pair of models with a common nonzero
error, even if one release is required to have zero volume. -/
def Attained (z w : ℝ) : Prop :=
  ∃ p q r i u p' q' r' j v d : ℝ,
    Model p q r i u z ∧ Model p' q' r' j v w ∧ (i = 0 ∨ j = 0) ∧ 0 < d ∧
    |p' - p| = d ∧ |q' - q| ≤ d ∧ |r' - r| = d ∧
    |v - u| = factor z w * d ∧ |j - i| = (1 + factor z w) * d

private lemma attain (h : Model p q r 0 u z)
    (k : Model (p + ε) q' r' (u - v + ε) v w) (he : 0 < ε)
    (hq : |q' - q| ≤ ε) (hr : |r' - r| = ε)
    (hv : v < u) (heq : u - v = factor z w * ε) : Attained z w := by
  refine ⟨p, q, r, 0, u, p + ε, q', r', u - v + ε, v, ε, h, k, Or.inl rfl, he,
    ?_, hq, hr, ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_of_pos he]
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hv), heq]
  · rw [sub_zero, abs_of_pos (add_pos (sub_pos.mpr hv) he), heq]
    ring

private lemma ordered_optimum (hz : 2 ≤ z) (hzw : z ≤ w) (hw : w ≤ 3) :
    Attained z w := by
  have hz' : 0 < z := by linarith
  have hw' : 0 < w := hz'.trans_le hzw
  rcases hzw.eq_or_lt with he | he
  · subst w
    let d := z ^ 2 - 1
    let q := (z + 1) * 3
    let r := z ^ 2 * 3
    have hdz : z ≤ d := by unfold d; nlinarith
    have hd := hz'.trans_le hdz
    have h : Model 3 q r 0 3 z :=
      ⟨le_rfl, by norm_num, hz, hw, by ring, by simp [q], by simp [r]⟩
    have k : Model (3 + d) (q + d - 2 * z) (r - d) (3 - 1 + d) 1 z := by
      refine ⟨by linarith, zero_lt_one, hz, hw, ?_, ?_, ?_⟩ <;> dsimp [q, r, d] <;> ring
    apply attain h k hd _ _ (by norm_num)
    · rw [factor, ite_eq_left rfl, div_mul_cancel₀ _ hd.ne']
      norm_num
    · rw [abs_le]
      constructor <;> linarith
    · rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hd]
  · obtain ⟨hd, h, k⟩ := secant_pair hz he hw
    have hv := pow_lt_pow_left₀ he hz'.le (by decide : (2 : ℕ) ≠ 0)
    apply attain h k hd _ _ (by linarith only [hv])
    · rw [factor, ite_eq_right he.ne]
      field_simp
      ring
    · rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hd]
    · rw [add_sub_cancel_left, abs_of_pos hd]

/-- The pairwise factors are exact for every ordered or unordered pair,
including equal transformed frequencies. -/
theorem optimal (hz : 2 ≤ z) (hz' : z ≤ 3) (hw : 2 ≤ w) (hw' : w ≤ 3) :
    Attained z w := by
  rcases le_or_gt z w with h | h
  · exact ordered_optimum hz h hw'
  obtain ⟨p, q, r, i, u, p', q', r', j, v, d, hm, hm', h₀, hd, hp, hq, hr, hu, hi⟩ :=
    ordered_optimum hw h.le hz'
  have hf : factor z w = factor w z := by
    rw [factor, factor, ite_eq_right h.ne', ite_eq_right h.ne, add_comm w z, mul_comm w z]
  refine ⟨p', q', r', j, v, p, q, r, i, u, d, hm', hm, h₀.symm, hd, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [abs_sub_comm]
  · rwa [abs_sub_comm]
  · rwa [abs_sub_comm]
  · rwa [abs_sub_comm, hf]
  · rwa [abs_sub_comm, hf]

/-- The constants 8/5 and 13/5 are approached simultaneously by arbitrarily small
perturbations of the single admissible triple (1,3,4). -/
theorem sharp {η : ℝ} (hη : 0 < η) :
    Model 1 3 4 0 1 2 ∧
    ∃ w d j v : ℝ, 2 < w ∧ w < 3 ∧ 0 < d ∧ d < η ∧
      Model (1 + d) (3 - d) (4 + d) j v w ∧
      8 / 5 - η < |v - 1| / d ∧ 13 / 5 - η < j / d := by
  constructor
  · constructor <;> norm_num
  let w := 2 + min η 1 / 2
  let d := (w - 2) * (1 + 2 * w) / 2 / (w ^ 2 - 1)
  let v := 3 / (w ^ 2 - 1)
  have hw : 2 < w := lt_add_of_pos_right _ (half_pos (lt_min hη zero_lt_one))
  have hw' : w < 3 := by unfold w; linarith only [min_le_right η (1 : ℝ)]
  have hη' : w - 2 < η := by unfold w; linarith only [hη, min_le_left η (1 : ℝ)]
  have hpos : 0 < w := by linarith
  have ha : 0 < w - 2 := sub_pos.mpr hw
  have hb : 3 < w ^ 2 - 1 := by nlinarith
  have hb' : 0 < w ^ 2 - 1 := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < w - 2 := by
    unfold d
    rw [div_lt_iff₀ hb']
    have h : (1 + 2 * w) / 2 < w ^ 2 - 1 := by nlinarith
    linarith only [mul_lt_mul_of_pos_left h ha]
  have hv : 0 < v := by unfold v; positivity
  have hv' : v < 1 := (div_lt_one hb').mpr hb
  have hm : Model (1 + d) (3 - d) (4 + d) (1 - v + d) v w := by
    refine ⟨by linarith, hv, hw.le, hw'.le, by ring, ?_, ?_⟩ <;>
      dsimp [d, v] <;> field_simp <;> ring
  have he : (1 - v) / d = 2 * (2 + w) / (1 + 2 * w) := by
    rw [div_eq_iff hd.ne']
    dsimp [d, v]
    field_simp
    ring
  have hl : 8 / 5 - η < (1 - v) / d := by
    rw [he]
    apply lt_trans (b := 8 / 5 - (w - 2)) (by linarith only [hη'])
    rw [lt_div_iff₀ (by positivity : 0 < 1 + 2 * w)]
    nlinarith
  refine ⟨w, d, 1 - v + d, v, hw, hw', hd, hd'.trans hη', hm, ?_, ?_⟩
  · rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hv')]
  · rw [add_div, div_self hd.ne']
    linarith only [hl]

end

end ThermalErrors

#print axioms ThermalErrors.secant
#print axioms ThermalErrors.factor_lt
#print axioms ThermalErrors.pair_bounds
#print axioms ThermalErrors.strict_bounds
#print axioms ThermalErrors.secant_pair
#print axioms ThermalErrors.optimal
#print axioms ThermalErrors.sharp
