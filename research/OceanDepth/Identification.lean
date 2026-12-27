import PhyslibExt.EarthScience.PycnoclineVolumeBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identification of three ocean transport coefficients

The observations are depths x < y < z and the corresponding calibrated wind
transports u, v, w. They use one positive depth coordinate and the same coefficients
A, B, U throughout. The three balances determine these effective coefficients.
A pair of observations permits a continuous ambiguity even with all signs imposed.

The scalar model is the one in PycnoclineVolumeBalance. The inverse calculations
are derived here. Identification.md explains the relation to the reduced middepth law.
-/

namespace OceanIdentification

open PhyslibExt.EarthScience.PycnoclineVolumeBalance

noncomputable section

variable {x y z u v w A B U : ℝ}

/-- Divided difference of d³ with respect to d², after cancelling y - x. -/
def geometry (x y : ℝ) := (x ^ 2 + x * y + y ^ 2) / (x + y)

/-- Divided difference of wind transport times depth with respect to squared depth. -/
def slope (x y u v : ℝ) := (v * y - u * x) / (y ^ 2 - x ^ 2)

/-- The mixing numerator inferred from a single observation at fixed A and B. -/
def supply (A B x u : ℝ) := A * x ^ 3 + B * x ^ 2 - u * x

/-- The fitted coefficient of northern removal. -/
def northern (x y z u v w : ℝ) :=
  (slope y z v w - slope x y u v) / (geometry y z - geometry x y)

/-- The fitted coefficient of eddy return. -/
def eddy (x y z u v w : ℝ) :=
  slope x y u v - northern x y z u v w * geometry x y

/-- The fitted numerator of the mixing supply. -/
def mixing (x y z u v w : ℝ) :=
  supply (northern x y z u v w) (eddy x y z u v w) x u

/-- Ordered positive depths give a strictly positive denominator in the inverse. -/
theorem geometry_gap (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    geometry y z - geometry x y =
      (z - x) * (x * y + x * z + y * z) / ((x + y) * (y + z)) ∧
    0 < geometry y z - geometry x y := by
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have h : geometry y z - geometry x y =
      (z - x) * (x * y + x * z + y * z) / ((x + y) * (y + z)) := by
    unfold geometry
    field_simp
    ring
  refine ⟨h, ?_⟩
  rw [h]
  exact div_pos (mul_pos (sub_pos.mpr (hxy.trans hyz)) (by positivity)) (by positivity)

private lemma geometry_mul (hx : 0 < x) (hy : 0 < y) :
    geometry x y * (y ^ 2 - x ^ 2) = y ^ 3 - x ^ 3 := by
  unfold geometry
  rw [show y ^ 2 - x ^ 2 = (x + y) * (y - x) by ring,
    ← mul_assoc, div_mul_cancel₀ _ (add_pos hx hy).ne']
  ring

/-- A pair has a common mixing numerator exactly when its divided difference
lies on the line with slope A and intercept B. -/
theorem pair_iff (hx : 0 < x) (hxy : x < y) :
    supply A B x u = supply A B y v ↔ slope x y u v = A * geometry x y + B := by
  have hy := hx.trans hxy
  have hd := sub_pos.mpr ((sq_lt_sq₀ hx.le hy.le).mpr hxy)
  unfold supply slope
  rw [div_eq_iff hd.ne', add_mul, mul_assoc A, geometry_mul hx hy]
  constructor <;> intro h <;> linarith only [h]

private lemma line_iff (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (slope x y u v = A * geometry x y + B ∧ slope y z v w = A * geometry y z + B) ↔
      A = northern x y z u v w ∧ B = eddy x y z u v w := by
  have hn := (geometry_gap hx hxy hyz).2.ne'
  unfold eddy northern
  constructor
  · rintro ⟨h₁, h₂⟩
    have ha : A = (slope y z v w - slope x y u v) / (geometry y z - geometry x y) := by
      apply (eq_div_iff hn).mpr
      rw [h₁, h₂]
      ring
    refine ⟨ha, ?_⟩
    rw [← ha, h₁]
    ring
  · rintro ⟨ha, hb⟩
    rw [← ha] at hb
    have he := (eq_div_iff hn).mp ha
    constructor <;> linarith only [he, hb]

/-- Three ordered observations determine exactly one real coefficient triple
before any sign constraints are imposed. -/
theorem identification_iff (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (supply A B x u = U ∧ supply A B y v = U ∧ supply A B z w = U) ↔
      A = northern x y z u v w ∧ B = eddy x y z u v w ∧ U = mixing x y z u v w := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hl := (pair_iff hx hxy).mp (h₁.trans h₂.symm)
    have hr := (pair_iff (hx.trans hxy) hyz).mp (h₂.trans h₃.symm)
    obtain ⟨rfl, rfl⟩ := (line_iff hx hxy hyz).mp ⟨hl, hr⟩
    exact ⟨rfl, rfl, h₁.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hl := (line_iff (A := northern x y z u v w) (B := eddy x y z u v w)
      (u := u) (v := v) (w := w) hx hxy hyz).mpr ⟨rfl, rfl⟩
    have h₁ := (pair_iff hx hxy).mpr hl.1
    have h₂ := (pair_iff (hx.trans hxy) hyz).mpr hl.2
    exact ⟨rfl, h₁.symm, h₂.symm.trans h₁.symm⟩

private lemma balanced_at (hx : 0 < x) :
    IsBalanced A B u U x ↔ 0 ≤ A ∧ supply A B x u = U := by
  unfold supply
  rw [isBalanced_iff, and_iff_right hx, sub_eq_zero]

/-- The public balance predicate adds precisely the northern transport sign.
No wind, eddy or mixing sign is implicit in this equivalence. -/
theorem balances_iff (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (IsBalanced A B u U x ∧ IsBalanced A B v U y ∧ IsBalanced A B w U z) ↔
      0 ≤ A ∧ A = northern x y z u v w ∧ B = eddy x y z u v w ∧
        U = mixing x y z u v w := by
  rw [balanced_at hx, balanced_at (hx.trans hxy), balanced_at ((hx.trans hxy).trans hyz),
    ← identification_iff hx hxy hyz]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1.2, h.2.2.2⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2.1⟩, ⟨h.1, h.2.2.2⟩⟩⟩

/-- The regime A > 0, B ≥ 0, U ≥ 0 is feasible exactly when the three fitted
coefficients pass those tests. Wind signs can be checked directly on the inputs. -/
theorem admissible_iff (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (∃ A B U : ℝ, 0 < A ∧ 0 ≤ B ∧ 0 ≤ U ∧
      IsBalanced A B u U x ∧ IsBalanced A B v U y ∧ IsBalanced A B w U z) ↔
    0 < northern x y z u v w ∧ 0 ≤ eddy x y z u v w ∧ 0 ≤ mixing x y z u v w := by
  constructor
  · rintro ⟨A, B, U, hA, hB, hU, h⟩
    obtain ⟨_, rfl, rfl, rfl⟩ := (balances_iff hx hxy hyz).mp h
    exact ⟨hA, hB, hU⟩
  · rintro ⟨hA, hB, hU⟩
    exact ⟨_, _, _, hA, hB, hU, (balances_iff hx hxy hyz).mpr ⟨hA.le, rfl, rfl, rfl⟩⟩

/-- Every pair admitting a strictly positive A also admits smaller positive northern
coefficients with strictly larger eddy and mixing coefficients. -/
theorem two_depths (h₁ : IsBalanced A B u U x) (h₂ : IsBalanced A B v U y)
    {t : ℝ} (ht : 0 < t) (htA : t < A) :
    let b := B + t * geometry x y
    let r := U + t * (x ^ 2 * y ^ 2 / (x + y))
    0 < A - t ∧ B < b ∧ U < r ∧
      IsBalanced (A - t) b u r x ∧ IsBalanced (A - t) b v r y := by
  intro b r
  have hx := h₁.1
  have hy := h₂.1
  have ha := sub_pos.mpr htA
  have hk : 0 < geometry x y := by unfold geometry; positivity
  refine ⟨ha, lt_add_of_pos_right _ (mul_pos ht hk), lt_add_of_pos_right _ (by positivity),
    (balanced_at hx).mpr ⟨ha.le, ?_⟩, (balanced_at hy).mpr ⟨ha.le, ?_⟩⟩
  · unfold r b
    rw [← ((balanced_at hx).mp h₁).2]
    unfold supply geometry
    field_simp
    ring
  · unfold r b
    rw [← ((balanced_at hy).mp h₂).2]
    unfold supply geometry
    field_simp
    ring

private lemma abs_difference (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private lemma slope_error (hx : 0 < x) (hxy : x < y)
    {a b ε : ℝ} (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
    |slope x y (u + a) (v + b) - slope x y u v| ≤ ε / (y - x) := by
  have hy := hx.trans hxy
  have hd := sub_pos.mpr ((sq_lt_sq₀ hx.le hy.le).mpr hxy)
  have hp := sub_pos.mpr hxy
  have he : slope x y (u + a) (v + b) - slope x y u v =
      (b * y - a * x) / (y ^ 2 - x ^ 2) := by unfold slope; ring
  rw [he, abs_div, abs_of_pos hd]
  calc
    _ ≤ (ε * y + ε * x) / (y ^ 2 - x ^ 2) := by
      apply div_le_div_of_nonneg_right _ hd.le
      refine (abs_difference _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hy]
      exact add_le_add (mul_le_mul_of_nonneg_right hb hy.le) (mul_le_mul_of_nonneg_right ha hx.le)
    _ = _ := by
      apply (div_eq_div_iff hd.ne' hp.ne').mpr
      ring

/-- At fixed ordered depths, independent wind errors of absolute size at most ε
give this bound on the change of the inferred northern coefficient. -/
theorem northern_error (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    {a b c ε : ℝ} (ha : |a| ≤ ε) (hb : |b| ≤ ε) (hc : |c| ≤ ε) :
    |northern x y z (u + a) (v + b) (w + c) - northern x y z u v w| ≤
      (ε / (y - x) + ε / (z - y)) / (geometry y z - geometry x y) := by
  have hp := (geometry_gap hx hxy hyz).2
  have he : northern x y z (u + a) (v + b) (w + c) - northern x y z u v w =
      ((slope y z (v + b) (w + c) - slope y z v w) -
        (slope x y (u + a) (v + b) - slope x y u v)) /
          (geometry y z - geometry x y) := by unfold northern; ring
  rw [he, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_difference _ _).trans ?_
  rw [add_comm (ε / (y - x))]
  exact add_le_add (slope_error (hx.trans hxy) hyz hb hc) (slope_error hx hxy ha hb)

private lemma slope_change (hx : 0 < x) (hxy : x < y) (t : ℝ) :
    slope x y (u + t) (v - t) = slope x y u v - t / (y - x) := by
  have hp := sub_pos.mpr hxy
  have hs := add_pos hx (hx.trans hxy)
  unfold slope
  rw [show y ^ 2 - x ^ 2 = (y - x) * (x + y) by ring]
  field_simp
  ring

/-- Changing the three winds by t, -t, t realizes the extremal northern coefficient
change at fixed depths under independent absolute wind errors bounded by |t|. -/
theorem alternating_wind (hx : 0 < x) (hxy : x < y) (hyz : y < z) (t : ℝ) :
    northern x y z (u + t) (v - t) (w + t) - northern x y z u v w =
      (t / (y - x) + t / (z - y)) / (geometry y z - geometry x y) := by
  have hr := slope_change (u := v) (v := w) (hx.trans hxy) hyz (-t)
  rw [← sub_eq_add_neg, sub_neg_eq_add, neg_div, sub_neg_eq_add] at hr
  unfold northern
  rw [hr, slope_change hx hxy]
  ring

/-- The observations at depths 1 and 2 are compatible with both zero and positive
mixing, even with positive residual inflows. The third observation separates them. -/
theorem two_vs_three :
    IsBalanced 8 1 9 0 1 ∧ IsBalanced 8 1 34 0 2 ∧
    IsBalanced 5 8 9 4 1 ∧ IsBalanced 5 8 34 4 2 ∧
    0 < (9 : ℝ) - 8 * 1 ∧ 0 < (34 : ℝ) - 8 * 2 ∧
    IsBalanced 8 1 75 0 3 ∧ ¬ IsBalanced 5 8 75 4 3 := by
  norm_num [IsBalanced]

end

#print axioms geometry_gap
#print axioms pair_iff
#print axioms identification_iff
#print axioms balances_iff
#print axioms admissible_iff
#print axioms two_depths
#print axioms northern_error
#print axioms alternating_wind
#print axioms two_vs_three

end OceanIdentification
