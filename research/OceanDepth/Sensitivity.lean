import PhyslibExt.EarthScience.PycnoclineVolumeBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite perturbations of an ocean depth balance

Each instance uses constant coefficients and a positive depth in fixed units.
The algebraic estimates below are consequences of the four-term transport balance.
-/

namespace OceanBalance

open PhyslibExt.EarthScience.PycnoclineVolumeBalance

variable {A B W U A' B' W' U' d e K : ℝ}

private lemma wind_eq (hd : IsBalanced A B W U d) :
    W = A * d ^ 2 + B * d - U / d := by
  rw [hd.2.2, add_sub_cancel_right]

private lemma removal_pos (hd : 0 < d) (hA : 0 ≤ A) (hB : 0 ≤ B) (hab : 0 < A + B) :
    0 < A * d ^ 2 + B * d := by
  rcases hA.eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_add]
    rw [← hz, zero_add] at hab
    exact mul_pos hab hd
  · exact add_pos_of_pos_of_nonneg (mul_pos hp (pow_pos hd 2)) (mul_nonneg hB hd.le)

/-- The exact depth displacement for two admissible balances, with the change
in coefficients evaluated at the original depth. Zero coefficients are allowed. -/
theorem finite_shift (hd : IsBalanced A B W U d) (he : IsBalanced A' B' W' U' e) :
    (W' - W) + (U' - U) / d - (A' - A) * d ^ 2 - (B' - B) * d =
      (e - d) * (A' * (d + e) + B' + U' / (d * e)) := by
  have hd0 := hd.1.ne'
  have he0 := he.1.ne'
  rw [wind_eq hd, wind_eq he]
  field_simp
  ring

/-- A positive trial depth and a balanced depth give two exact residuals.
Their factors distinguish the two sharp cases of the ratio bounds. -/
theorem trial_identities (hd : 0 < d) (he : IsBalanced A B W U e) :
    let P := A * d ^ 2 + B * d
    let Q := W + U / d
    d * Q - e * P = (e - d) * (A * d * e + U / e) ∧
    e ^ 3 * P - d ^ 3 * Q = (e - d) * d * (W * d + B * e ^ 2) := by
  dsimp only
  have he0 := he.1.ne'
  rw [wind_eq he]
  constructor <;> field_simp <;> ring

/-- With nonnegative transports and some active removal, the new supply divided
by removal at a positive trial depth lies between the depth ratio and its cube.
No assumption of positive wind or positive mixing is needed. -/
theorem trial_ratio (hd : 0 < d) (he : IsBalanced A B W U e)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hU : 0 ≤ U) (hab : 0 < A + B) :
    let P := A * d ^ 2 + B * d
    let Q := W + U / d
    let r := e / d
    (d ≤ e → r ≤ Q / P ∧ Q / P ≤ r ^ 3) ∧
    (e ≤ d → r ^ 3 ≤ Q / P ∧ Q / P ≤ r) := by
  intro P Q r
  have he0 := he.1
  have hA := (isBalanced_iff.mp he).2.1
  have hP : 0 < P := removal_pos hd hA hB hab
  have hx : 0 ≤ A * d * e + U / e := by positivity
  have hy : 0 ≤ W * d + B * e ^ 2 := by positivity
  have first : d * Q - e * P = (e - d) * (A * d * e + U / e) :=
    (trial_identities hd he).1
  have second : e ^ 3 * P - d ^ 3 * Q = (e - d) * d * (W * d + B * e ^ 2) :=
    (trial_identities hd he).2
  dsimp only [r]
  rw [div_pow, div_le_div_iff₀ hd hP, div_le_div_iff₀ hP (pow_pos hd 3),
    div_le_div_iff₀ (pow_pos hd 3) hP, div_le_div_iff₀ hP hd,
    mul_comm Q d, mul_comm Q (d ^ 3)]
  constructor
  · intro h
    constructor
    · rw [← sub_nonneg, first]
      exact mul_nonneg (sub_nonneg.mpr h) hx
    · rw [← sub_nonneg, second]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hd.le) hy
  · intro h
    constructor
    · rw [← sub_nonpos, second]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le) hy
    · rw [← sub_nonpos, first]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hx

/-- If each removal coefficient falls by at most a factor K and each supply
coefficient rises by at most K, depth grows by at most K squared. Assume K ≥ 1
and a new admissible regime with nonnegative coefficients and active removal. -/
theorem depth_factor (hd : IsBalanced A B W U d) (he : IsBalanced A' B' W' U' e)
    (hB : 0 ≤ B') (hW : 0 ≤ W') (hU : 0 ≤ U') (hab : 0 < A' + B') (hK : 1 ≤ K)
    (ha : A ≤ K * A') (hb : B ≤ K * B') (hw : W' ≤ K * W) (hu : U' ≤ K * U) :
    e ≤ K ^ 2 * d := by
  have h := hd.1
  have hp := removal_pos h (isBalanced_iff.mp he).2.1 hB hab
  rcases le_total e d with hle | hle
  · exact hle.trans (le_mul_of_one_le_left h.le (one_le_pow₀ hK))
  apply (div_le_iff₀ h).mp
  refine ((trial_ratio h he hB hW hU hab).1 hle).1.trans ((div_le_iff₀ hp).mpr ?_)
  calc
    _ ≤ K * (W + U / d) := by
      rw [mul_add, ← mul_div_assoc]
      exact add_le_add hw (div_le_div_of_nonneg_right hu h.le)
    _ = K * (A * d ^ 2 + B * d) := by rw [hd.2.2]
    _ ≤ K * (K * A' * d ^ 2 + K * B' * d) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg d))
        (mul_le_mul_of_nonneg_right hb h.le)) (zero_le_one.trans hK)
    _ = _ := by ring

/-- With a nonnegative factor K, the depth bound and at most K-fold growth
of the northern coefficient give a K-to-the-fifth transport bound, even at zero. -/
theorem northern_factor (hd : IsBalanced A B W U d) (he : IsBalanced A' B' W' U' e)
    (hK : 0 ≤ K) (ha : A' ≤ K * A) (hdepth : e ≤ K ^ 2 * d) :
    A' * e ^ 2 ≤ K ^ 5 * (A * d ^ 2) := by
  have hA := (isBalanced_iff.mp hd).2.1
  calc
    _ ≤ K * A * (K ^ 2 * d) ^ 2 :=
      mul_le_mul ha (pow_le_pow_left₀ he.1.le hdepth 2) (sq_nonneg e) (mul_nonneg hK hA)
    _ = _ := by ring

/-- Increasing only the northern coefficient strictly reduces depth but cannot
reduce northern transport. Transport stays fixed exactly when both the eddy
and mixing coefficients vanish, assuming they are nonnegative. -/
theorem stronger_north (hd : IsBalanced A B W U d) (he : IsBalanced A' B W U e)
    (ha : A < A') (hb : 0 ≤ B) (hu : 0 ≤ U) :
    e < d ∧ A * d ^ 2 ≤ A' * e ^ 2 ∧ (A * d ^ 2 = A' * e ^ 2 ↔ B = 0 ∧ U = 0) := by
  have h := hd.1
  have h' := he.1
  have hA := lt_of_le_of_lt (isBalanced_iff.mp hd).2.1 ha
  have hp : 0 < A' * (d + e) + B + U / (d * e) := by positivity
  have hn : (A' - A) * d ^ 2 = (d - e) * (A' * (d + e) + B + U / (d * e)) := by
    have hs := finite_shift hd he
    rw [sub_self, sub_self, sub_self, zero_div, add_zero, zero_mul, sub_zero,
      zero_sub, ← neg_sub d e, neg_mul, neg_inj] at hs
    exact hs
  have hde : 0 < d - e := pos_of_mul_pos_left
    (hn ▸ mul_pos (sub_pos.mpr ha) (pow_pos h 2)) hp.le
  have ht : A' * e ^ 2 - A * d ^ 2 = (d - e) * (B + U / (d * e)) := by
    calc
      _ = (A' - A) * d ^ 2 - (d - e) * A' * (d + e) := by ring
      _ = _ := by rw [hn]; ring
  have hmix : 0 ≤ U / (d * e) := by positivity
  refine ⟨sub_pos.mp hde, sub_nonneg.mp ?_, ?_⟩
  · rw [ht]
    exact mul_nonneg hde.le (add_nonneg hb hmix)
  · rw [eq_comm, ← sub_eq_zero, ht, mul_eq_zero, or_iff_right hde.ne',
      add_eq_zero_iff_of_nonneg hb hmix, div_eq_zero_iff, or_iff_left (mul_pos h h').ne']

/-- For nonnegative coefficients with active removal, the sign test for strict
southern inflow works even at zero wind or zero eddy return. -/
theorem southern_pos_iff (hd : IsBalanced A B W U d)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hab : 0 < A + B) :
    0 < W - B * d ↔ B ^ 3 * U < A * W ^ 3 := by
  have hd0 := hd.1
  have hA := (isBalanced_iff.mp hd).2.1
  let F := A * (W ^ 2 + W * B * d + B ^ 2 * d ^ 2) + B ^ 3 * d
  have hf : A * W ^ 3 - B ^ 3 * U = (W - B * d) * F := by
    dsimp only [F]
    rw [← sub_eq_zero.mp (isBalanced_iff.mp hd).2.2]
    ring
  constructor
  · intro hs
    apply sub_pos.mp
    rw [hf]
    have hw : 0 < W := lt_of_le_of_lt (mul_nonneg hB hd0.le) (sub_pos.mp hs)
    apply mul_pos hs
    dsimp only [F]
    rcases hB.eq_or_lt with h | hp
    · rw [← h, add_zero] at hab
      positivity
    · positivity
  · intro h
    have hp := sub_pos.mpr h
    rw [hf] at hp
    exact pos_of_mul_pos_left hp (by dsimp only [F]; positivity)

/-- Assume nonnegative coefficients with at least one active term on each side.
Strict southern inflow persists for every admissible change with at most K-fold
decreases of A and W and K-fold increases of B and U exactly under this margin.
The extremal corner is itself a balanced regime, including when coefficients vanish. -/
theorem southern_robust_iff (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hab : 0 < A + B) (hwu : 0 < W + U) (hK : 1 ≤ K) :
    (∀ a b w u e : ℝ, IsBalanced a b w u e →
      0 ≤ b → 0 ≤ w → 0 ≤ u → 0 < a + b →
      A ≤ K * a → b ≤ K * B → W ≤ K * w → u ≤ K * U → 0 < w - b * e) ↔
    K ^ 8 * (B ^ 3 * U) < A * W ^ 3 := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have active {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
      0 < x / K + K * y := by
    rcases hx.eq_or_lt with h | hp
    · rw [← h, zero_add] at hxy
      positivity
    · positivity
  constructor
  · intro h
    have hab' := active hA hB hab
    have hb := mul_nonneg hk.le hB
    have hw := div_nonneg hW hk.le
    have hu := mul_nonneg hk.le hU
    obtain ⟨e, he, _⟩ := existsUnique_depth (div_nonneg hA hk.le) hb hu hab' (active hW hU hwu)
    have scale (x : ℝ) : x ≤ K * (x / K) := by rw [mul_comm, div_mul_cancel₀ _ hk.ne']
    have ht := (southern_pos_iff he hb hw hab').mp
      (h _ _ _ _ e he hb hw hu hab' (scale A) le_rfl (scale W) le_rfl)
    rw [div_pow, div_mul_div_comm, show K * K ^ 3 = K ^ 4 by ring,
      lt_div_iff₀ (pow_pos hk 4),
      show (K * B) ^ 3 * (K * U) * K ^ 4 = K ^ 8 * (B ^ 3 * U) by ring] at ht
    exact ht
  · intro hm a b w u e he hb hw hu hactive ha' hb' hw' hu'
    have ha := (isBalanced_iff.mp he).2.1
    apply (southern_pos_iff he hb hw hactive).mpr
    apply (mul_lt_mul_iff_right₀ (pow_pos hk 4)).mp
    calc
      _ ≤ K ^ 4 * ((K * B) ^ 3 * (K * U)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hb hb' 3) hu' hu
          (pow_nonneg (mul_nonneg hk.le hB) 3)) (pow_nonneg hk.le 4)
      _ = K ^ 8 * (B ^ 3 * U) := by ring
      _ < A * W ^ 3 := hm
      _ ≤ (K * a) * (K * w) ^ 3 :=
        mul_le_mul ha' (pow_le_pow_left₀ hW hw' 3) (pow_nonneg hW 3) (mul_nonneg hk.le ha)
      _ = _ := by ring

#print axioms finite_shift
#print axioms trial_identities
#print axioms trial_ratio
#print axioms depth_factor
#print axioms northern_factor
#print axioms stronger_north
#print axioms southern_pos_iff
#print axioms southern_robust_iff

end OceanBalance
