import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ocean depth and wind intervals

All observations use a single coefficient triple. Each observation admits its own
depth and wind transport in a closed positive box. The criterion uses non-strict
monotonicity, including vanishing coefficients and point intervals.
-/

namespace OceanBoxes

open Set

variable {A B U d s t ℓ h L H : ℝ}

/-- Predicted wind transport at depth d. -/
noncomputable def wind (A B U d : ℝ) := A * d ^ 2 + B * d - U / d

/-- Both closed intervals are nonempty and lie in the positive half-line. -/
abbrev PositiveBox (ℓ h L H : ℝ) := 0 < ℓ ∧ ℓ ≤ h ∧ 0 < L ∧ L ≤ H

/-- A positive depth and wind transport in the box satisfy the four-term balance. -/
def Fits (A B U ℓ h L H : ℝ) : Prop :=
  ∃ d ∈ Icc ℓ h, ∃ W ∈ Icc L H, 0 < d ∧ 0 < W ∧ A * d ^ 2 + B * d = W + U / d

/-- Nonnegative coefficients give a nondecreasing prediction at positive depths. -/
theorem wind_mono (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : wind A B U x ≤ wind A B U y :=
  sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy 2) hA)
    (mul_le_mul_of_nonneg_left hxy hB)) (div_le_div_of_nonneg_left hU hx hxy)

private lemma wind_continuous (hℓ : 0 < ℓ) : ContinuousOn (wind A B U) (Icc ℓ h) := by
  have hd : ContinuousOn (fun x : ℝ => x) (Icc ℓ h) := continuous_id.continuousOn
  unfold wind
  exact ((continuousOn_const.mul (hd.pow 2)).add (continuousOn_const.mul hd)).sub
    (continuousOn_const.div hd (fun _ hx => (hℓ.trans_le hx.1).ne'))

/-- Feasibility is exactly overlap of the predicted and observed wind intervals. -/
theorem box_iff (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U) (hb : PositiveBox ℓ h L H) :
    Fits A B U ℓ h L H ↔ wind A B U ℓ ≤ H ∧ L ≤ wind A B U h := by
  obtain ⟨hℓ, hℓh, hL, hLH⟩ := hb
  constructor
  · rintro ⟨d, hd, W, hW, hd₀, _, he⟩
    have hw : wind A B U d = W := sub_eq_iff_eq_add.mpr he
    exact ⟨(wind_mono hA hB hU hℓ hd.1).trans (hw.le.trans hW.2),
      hW.1.trans (hw.ge.trans (wind_mono hA hB hU hd₀ hd.2))⟩
  · rintro ⟨hlo, hhi⟩
    let W := max L (wind A B U ℓ)
    have hw : W ∈ Icc L H := ⟨le_max_left _ _, max_le hLH hlo⟩
    have hp : W ∈ Icc (wind A B U ℓ) (wind A B U h) :=
      ⟨le_max_right _ _, max_le hhi (wind_mono hA hB hU hℓ hℓh)⟩
    obtain ⟨d, hd, he⟩ := intermediate_value_Icc hℓh (wind_continuous hℓ) hp
    exact ⟨d, hd, W, hw, hℓ.trans_le hd.1, hL.trans_le hw.1, sub_eq_iff_eq_add.mp he⟩

/-- Rescaling every depth by s and changing the three coefficients preserves wind. -/
theorem rescale (hs : 0 < s) :
    wind (A / s ^ 2) (B / s) (s * U) (s * d) = wind A B U d := by
  unfold wind
  rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hs 2).ne',
    ← mul_assoc, div_mul_cancel₀ _ hs.ne', mul_div_mul_left _ _ hs.ne']

section Family

variable {ι : Type*} {lo hi low high : ι → ℝ}

/-- The same three coefficients must pass both endpoint tests at every observation. -/
theorem boxes_iff (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hb : ∀ i, PositiveBox (lo i) (hi i) (low i) (high i)) :
    (∀ i, Fits A B U (lo i) (hi i) (low i) (high i)) ↔
      ∀ i, wind A B U (lo i) ≤ high i ∧ low i ≤ wind A B U (hi i) :=
  forall_congr' fun i => box_iff hA hB hU (hb i)

/-- A common positive depth makes the direction (1, 1, s³ + s²) feasible from
any feasible triple for every nonnegative step. This includes endpoint contact. -/
theorem common_depth_ray (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hb : ∀ i, PositiveBox (lo i) (hi i) (low i) (high i))
    (hs : 0 < s) (hc : ∀ i, s ∈ Icc (lo i) (hi i))
    (hf : ∀ i, Fits A B U (lo i) (hi i) (low i) (high i)) (ht : 0 ≤ t) :
    0 ≤ A + t ∧ 0 ≤ B + t ∧ 0 ≤ U + t * (s ^ 3 + s ^ 2) ∧
      ∀ i, Fits (A + t) (B + t) (U + t * (s ^ 3 + s ^ 2)) (lo i) (hi i) (low i) (high i) := by
  let V := t * (s ^ 3 + s ^ 2)
  have hv : 0 ≤ V := by unfold V; positivity
  have hz : wind t t V s = 0 := by
    unfold wind V
    rw [sub_eq_zero, eq_div_iff hs.ne']
    ring
  have he (x : ℝ) : wind (A + t) (B + t) (U + V) x = wind A B U x + wind t t V x := by
    unfold wind
    ring
  have ha := add_nonneg hA ht
  have heddy := add_nonneg hB ht
  have hu := add_nonneg hU hv
  refine ⟨ha, heddy, hu, (boxes_iff ha heddy hu hb).mpr ?_⟩
  intro i
  have hl := wind_mono ht ht hv (hb i).1 (hc i).1
  have hr := wind_mono ht ht hv hs (hc i).2
  rw [hz] at hl hr
  obtain ⟨h₁, h₂⟩ := (boxes_iff hA hB hU hb).mp hf i
  rw [he, he]
  exact ⟨(add_le_of_nonpos_right hl).trans h₁, h₂.trans (le_add_of_nonneg_right hr)⟩

end Family

/-- A strict gap from the upper depth r of the first box to the lower depth z
of the second gives a joint cap and a finite bound for each coefficient. -/
theorem separated_bound (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    {r z L' H' : ℝ} (h₁ : PositiveBox ℓ r L H) (h₂ : PositiveBox z h L' H') (hrz : r < z)
    (hf : Fits A B U ℓ r L H) (hg : Fits A B U z h L' H') :
    A * (z ^ 2 - r ^ 2) + B * (z - r) + U * (1 / r - 1 / z) ≤ H' - L ∧
    A ≤ (H' - L) / (z ^ 2 - r ^ 2) ∧ B ≤ (H' - L) / (z - r) ∧
      U ≤ (H' - L) / (1 / r - 1 / z) := by
  have hr := h₁.1.trans_le h₁.2.1
  have hx := sub_pos.mpr ((sq_lt_sq₀ hr.le h₂.1.le).mpr hrz)
  have hy := sub_pos.mpr hrz
  have hu := sub_pos.mpr (one_div_lt_one_div_of_lt hr hrz)
  have he := sub_le_sub ((box_iff hA hB hU h₂).mp hg).1 ((box_iff hA hB hU h₁).mp hf).2
  rw [show wind A B U z - wind A B U r =
    A * (z ^ 2 - r ^ 2) + B * (z - r) + U * (1 / r - 1 / z) by unfold wind; ring] at he
  refine ⟨he, (le_div_iff₀ hx).mpr ?_, (le_div_iff₀ hy).mpr ?_, (le_div_iff₀ hu).mpr ?_⟩
  all_goals linarith only [he, mul_nonneg hA hx.le, mul_nonneg hB hy.le, mul_nonneg hU hu.le]

#print axioms wind_mono
#print axioms box_iff
#print axioms rescale
#print axioms boxes_iff
#print axioms common_depth_ray
#print axioms separated_bound

end OceanBoxes
