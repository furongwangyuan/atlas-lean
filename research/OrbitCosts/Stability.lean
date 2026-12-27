import PhyslibExt.Mechanics.NormalizedTwoImpulse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp stability in the normalized endpoint comparison

The signed transverse deviation is controlled linearly by the cost
excess. A weighted identity gives simultaneous radial error estimates.
All variables describe numerical endpoints only.
-/

namespace TwoImpulseStability

open PhyslibExt.Mechanics.NormalizedTwoImpulse
open Real

noncomputable section

variable {R x y : ℝ}

local notation "H" => hohmannSpeed R
local notation "a₀" => (1/R : ℝ)
local notation "b₀" => Real.sqrt a₀
local notation "r₀" => (1/H : ℝ)

private lemma parameters (hR : 1 < R) :
    1 < H ∧ 0 < a₀ ∧ a₀ < 1 ∧ b₀ < 1 ∧ a₀ * H < b₀ ∧ H^2 * (1+a₀) = 2 := by
  rw [hohmannSpeed_eq hR]
  exact ⟨(shape hR).one_lt_h, (shape hR).alpha_pos, (shape hR).alpha_lt_one,
    (shape hR).c_lt_one, (shape hR).alpha_h_lt_c, (shape hR).h_sq_mul⟩

private lemma inverse (hR : 1 < R) :
    0 < r₀ ∧ r₀ < 1 ∧ H * r₀ = 1 := by
  have h := (parameters hR).1
  have hp := zero_lt_one.trans h
  exact ⟨one_div_pos.mpr hp, (div_lt_iff₀ hp).mpr (by simpa using h),
    mul_one_div_cancel hp.ne'⟩

/-- Each weight of the two squared radial errors is strictly positive. -/
theorem weight_bounds (hR : 1 < R) : 1/4 < H^2/4 ∧ H^2/4 < 1/2 := by
  obtain ⟨h, ha, _, _, _, hs⟩ := parameters hR
  have hp := zero_lt_one.trans h
  constructor
  · nlinarith only [h]
  · linarith only [hs, mul_pos (sq_pos_of_pos hp) ha]

/-- Exact identity for all signed transverse coordinates, even before imposing
feasibility. The square on the left uses the signed lower support. -/
theorem weighted_identity (hR : 1 < R) (x y : ℝ) :
    x^2 + (y-1)^2 - (H - r₀*y)^2 =
      (1 - H^2/4)*x^2 + H^2/4 * arrivalRadialSq R x y := by
  have hs := (parameters hR).2.2.2.2.2
  have hi := (inverse hR).2.2
  have hr : r₀^2 = (1+a₀)/2 := by
    rw [div_pow, one_pow, hohmannSpeed_eq hR, (shape hR).h_sq]
    change 1 / (2 / (1+a₀)) = (1+a₀)/2
    rw [one_div_div]
  have hl : H^2/4 * (1-a₀^2) = (1-a₀)/2 := by
    linear_combination (1-a₀)/4 * hs
  unfold arrivalRadialSq
  linear_combination 2*y*hi - y^2*hr - y^2*hl - hs/2

private def p (x y : ℝ) : ℝ := √(x^2 + (y-1)^2)

private def q (R x y : ℝ) : ℝ := √(arrivalRadialSq R x y + (√(1/R) - 1/R*y)^2)

private lemma cost_eq (R x y : ℝ) : cost R x y = p x y + q R x y := by
  rw [cost, p, q, div_mul_eq_mul_div₀, one_mul]

private lemma minimum_eq : minimumCost R = (H-1) + (b₀ - a₀*H) := by
  rw [minimumCost, div_mul_eq_mul_div₀, one_mul, add_sub_assoc]

private lemma psq (x y : ℝ) : (p x y)^2 = x^2 + (y-1)^2 := by
  unfold p
  exact Real.sq_sqrt (by positivity)

private lemma qsq (hw : 0 ≤ arrivalRadialSq R x y) :
    (q R x y)^2 = arrivalRadialSq R x y + (b₀ - a₀*y)^2 := by
  unfold q
  exact Real.sq_sqrt (by positivity)

private lemma le_root {z u : ℝ} (hu : 0 ≤ u) (hs : z^2 ≤ u^2) : z ≤ u := by
  by_contra! h
  nlinarith only [hu, h, hs]

private lemma supports (hR : 1 < R) (hw : 0 ≤ arrivalRadialSq R x y) :
    H - r₀*y ≤ p x y ∧ b₀ - a₀*y ≤ q R x y := by
  obtain ⟨hl, hu⟩ := weight_bounds hR
  have h₁ : 0 ≤ 1-H^2/4 := by linarith only [hu]
  have h₂ : 0 ≤ H^2/4 := by linarith only [hl]
  constructor
  · apply le_root (u := p x y) (Real.sqrt_nonneg _)
    rw [psq, ← sub_nonneg, weighted_identity hR]
    exact add_nonneg (mul_nonneg h₁ (sq_nonneg x)) (mul_nonneg h₂ hw)
  · apply le_root (u := q R x y) (Real.sqrt_nonneg _)
    rw [qsq hw]
    exact le_add_of_nonneg_left hw

private lemma p_linear (x y : ℝ) : y-1 ≤ p x y := by
  apply le_root (u := p x y) (Real.sqrt_nonneg _)
  rw [psq]
  exact le_add_of_nonneg_left (sq_nonneg x)

private lemma q_right_sq (hR : 1 < R) (hw : 0 ≤ arrivalRadialSq R x y) :
    (q R x y)^2 - (b₀-a₀*H+(y-H))^2 =
      x^2 + 2*(1+a₀)*(H-b₀)*(y-H) := by
  have hz := (minimum_two_impulse hR).1
  rw [qsq hw]
  unfold arrivalRadialSq at hz ⊢
  linear_combination hz

private lemma q_right (hR : 1 < R) (hw : 0 ≤ arrivalRadialSq R x y) (hy : H ≤ y) :
    b₀ - a₀*H + (y-H) ≤ q R x y := by
  obtain ⟨hh, ha, _, hb, _, _⟩ := parameters hR
  have hd := sub_nonneg.mpr hy
  have hp := sub_pos.mpr (hb.trans hh)
  apply le_root (u := q R x y) (Real.sqrt_nonneg _)
  rw [← sub_nonneg, q_right_sq hR hw]
  positivity

private lemma estimates (hR : 1 < R) (hw : 0 ≤ arrivalRadialSq R x y) :
    H-1 + r₀*|y-H| ≤ p x y ∧
    b₀-a₀*H + a₀*|y-H| ≤ q R x y ∧
    b₀-a₀*H + r₀*(y-H) ≤ q R x y := by
  obtain ⟨_, ha, ha', _, _, _⟩ := parameters hR
  obtain ⟨hr, hr', hi⟩ := inverse hR
  rcases le_total y H with hy | hy
  · rw [abs_of_nonpos (sub_nonpos.mpr hy)]
    obtain ⟨hp, hq⟩ := supports hR hw
    have hd := sub_nonneg.mpr hy
    exact ⟨by linarith only [hp, hi], by linarith only [hq],
      by linarith only [hq, mul_nonneg ha.le hd, mul_nonneg hr.le hd]⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    have hq := q_right hR hw hy
    have hd := sub_nonneg.mpr hy
    have hk := mul_le_mul_of_nonneg_right hr'.le hd
    exact ⟨by linarith only [p_linear x y, hk],
      by linarith only [hq, mul_le_mul_of_nonneg_right ha'.le hd],
      by linarith only [hq, hk]⟩

/-- Sharp global linear control of the signed transverse deviation. -/
theorem stability (hR : 1 < R) (hw : 0 ≤ arrivalRadialSq R x y) :
    (r₀+a₀)*|y-H| ≤ cost R x y - minimumCost R := by
  obtain ⟨hp, hq, _⟩ := estimates hR hw
  rw [cost_eq, minimum_eq]
  linarith only [hp, hq]

/-- On the right of the minimizer, each summand grows by at least the
transverse increment. -/
theorem right_bound (hR : 1 < R) (hw : 0 ≤ arrivalRadialSq R x y) (hy : H ≤ y) :
    2*(y-H) ≤ cost R x y - minimumCost R := by
  rw [cost_eq, minimum_eq]
  linarith only [p_linear x y, q_right hR hw hy]

private lemma support_eq (hR : 1 < R) (hw : 0 ≤ arrivalRadialSq R x y)
    (hp : p x y = H - r₀*y) : x = 0 ∧ (y = H ∨ y = -H) := by
  obtain ⟨hl, hu⟩ := weight_bounds hR
  have h₁ : 0 < 1-H^2/4 := by linarith only [hu]
  have h₂ : 0 < H^2/4 := by linarith only [hl]
  have he := weighted_identity hR x y
  rw [← psq, hp, sub_self] at he
  have hx : x = 0 := by
    have hz : (1-H^2/4)*x^2 = 0 := by
      linarith only [he, mul_nonneg h₁.le (sq_nonneg x), mul_nonneg h₂.le hw]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left h₁.ne')
  subst x
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left h₂.ne'
  have hh := (minimum_two_impulse hR).1
  obtain ⟨_, ha, ha', _, _, _⟩ := parameters hR
  have hd : 0 < 1-a₀^2 := by nlinarith only [ha, ha']
  have hf : (1-a₀^2)*((y-H)*(y+H)) = 0 := by
    unfold arrivalRadialSq at hz hh
    linear_combination hz - hh
  refine ⟨rfl, ?_⟩
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hd.ne') with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linarith only [h])

/-- The reflected endpoint is feasible and attains the linear lower bound
at a strictly positive distance from the unique minimizer. -/
theorem reflected (hR : 1 < R) :
    arrivalRadialSq R 0 (-H) = 0 ∧
    cost R 0 (-H) - minimumCost R = (r₀+a₀)*|-H-H| := by
  have hz : arrivalRadialSq R 0 (-H) = 0 := by
    simpa only [arrivalRadialSq, neg_sq] using (minimum_two_impulse hR).1
  refine ⟨hz, ?_⟩
  obtain ⟨hh, ha, _, _, _, _⟩ := parameters hR
  have h₁ : -H-1 ≤ 0 := by linarith only [hh]
  have h₂ : 0 ≤ b₀-a₀*(-H) := by
    rw [mul_neg, sub_neg_eq_add]
    have := zero_lt_one.trans hh
    positivity
  have h₃ : -H-H ≤ 0 := by linarith only [hh]
  rw [cost_eq, minimum_eq, p, q, hz, zero_pow (by decide : 2 ≠ 0),
    zero_add, zero_add, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonpos h₁, abs_of_nonneg h₂, abs_of_nonpos h₃]
  linarith only [(inverse hR).2.2]

/-- Exactly the two zero-radial endpoints attain the sharp linear bound. -/
theorem stability_eq_iff (hR : 1 < R) (hw : 0 ≤ arrivalRadialSq R x y) :
    cost R x y - minimumCost R = (r₀+a₀)*|y-H| ↔
      x = 0 ∧ (y = H ∨ y = -H) := by
  constructor
  · intro he
    rcases le_or_gt y H with hy | hy
    · apply support_eq hR hw
      rw [cost_eq, minimum_eq, abs_of_nonpos (sub_nonpos.mpr hy)] at he
      obtain ⟨hp, hq⟩ := supports hR hw
      linarith only [hp, hq, he, (inverse hR).2.2]
    · have hs : r₀+a₀ < 2 := by
        linarith only [(inverse hR).2.1, (parameters hR).2.2.1]
      rw [abs_of_pos (sub_pos.mpr hy)] at he
      exact ((mul_lt_mul_of_pos_right hs (sub_pos.mpr hy)).not_ge
        ((right_bound hR hw hy.le).trans_eq he)).elim
  · rintro ⟨rfl, rfl | rfl⟩
    · rw [(minimum_two_impulse hR).2.1, sub_self, sub_self, abs_zero, mul_zero]
    · exact (reflected hR).2

/-- No larger coefficient can hold for all feasible endpoint pairs at fixed R. -/
theorem sharp_coefficient (hR : 1 < R) (c : ℝ) :
    (∀ x y : ℝ, 0 ≤ arrivalRadialSq R x y →
      c*|y-H| ≤ cost R x y - minimumCost R) ↔ c ≤ r₀+a₀ := by
  constructor
  · intro h
    obtain ⟨hz, he⟩ := reflected hR
    have hd : 0 < |-H-H| := abs_pos.mpr (by linarith only [(parameters hR).1])
    exact (mul_le_mul_iff_left₀ hd).mp ((h 0 (-H) hz.ge).trans_eq he)
  · intro h x y hw
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (stability hR hw)

private lemma witness_right (hR : 1 < R) {d : ℝ} (hd : 0 < d) :
    0 ≤ arrivalRadialSq R 0 (H+d) ∧
    cost R 0 (H+d) - minimumCost R ≤ 2*d + (1+a₀)*(H-b₀) := by
  obtain ⟨hh, ha, ha', hb, hq, _⟩ := parameters hR
  have hh' := zero_lt_one.trans hh
  have hk := sub_pos.mpr (hb.trans hh)
  have hc := sub_pos.mpr hq
  have ht : 0 < 1-a₀^2 := by nlinarith only [ha, ha']
  have hw : 0 ≤ arrivalRadialSq R 0 (H+d) := by
    have he : arrivalRadialSq R 0 (H+d) = (1-a₀^2)*(2*H+d)*d := by
      have hz := (minimum_two_impulse hR).1
      unfold arrivalRadialSq at hz ⊢
      linear_combination hz
    rw [he]
    positivity
  have hp : p 0 (H+d) = H-1+d := by
    rw [p, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq (by linarith only [hh, hd])]
    ring
  have hu : q R 0 (H+d) ≤ b₀-a₀*H+d+(1+a₀)*(H-b₀) := by
    apply le_root (by positivity)
    have hv : 0 ≤ (1+a₀)*(H-b₀) := by positivity
    linarith only [q_right_sq hR hw, sq_nonneg ((1+a₀)*(H-b₀)), mul_nonneg hc.le hv]
  refine ⟨hw, ?_⟩
  rw [cost_eq, minimum_eq, hp]
  linarith only [hu]

/-- The stronger right-hand coefficient is also optimal. A larger
coefficient fails at a finite positive transverse increment. -/
theorem right_sharp_coefficient (hR : 1 < R) (c : ℝ) :
    (∀ x y : ℝ, 0 ≤ arrivalRadialSq R x y → H ≤ y →
      c*(y-H) ≤ cost R x y - minimumCost R) ↔ c ≤ 2 := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨hh, ha, _, hb, _, _⟩ := parameters hR
    have hk := sub_pos.mpr (hb.trans hh)
    have hc' := sub_pos.mpr hc
    let d := ((1+a₀)*(H-b₀)+1)/(c-2)
    have hd : 0 < d := by unfold d; positivity
    have he : d*(c-2) = (1+a₀)*(H-b₀)+1 := div_mul_cancel₀ _ hc'.ne'
    obtain ⟨hw, hu⟩ := witness_right hR hd
    have hl := h 0 (H+d) hw (le_add_of_nonneg_right hd.le)
    linarith only [he, hl, hu]
  · intro h x y hw hy
    exact (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy)).trans (right_bound hR hw hy)

private lemma radial_bound {b u z ε : ℝ} (hb : 0 ≤ b) (hu : b ≤ u)
    (hv : u-b ≤ ε) (hw : u-b+z ≤ ε) :
    u^2 - (b-z)^2 + z^2 ≤ ε*(2*b+ε) := by
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hu) hv 2,
    mul_le_mul_of_nonneg_left hw hb]

/-- The same cost budget controls both squared radial errors. The estimates
also retain positive terms in the squared transverse error. -/
theorem near_minimum_radial (hR : 1 < R) (hw : 0 ≤ arrivalRadialSq R x y)
    {ε : ℝ} (he : cost R x y - minimumCost R ≤ ε) :
    (1-H^2/4)*x^2 + H^2/4*arrivalRadialSq R x y + (r₀*(y-H))^2 ≤ ε*(2*(H-1)+ε) ∧
    arrivalRadialSq R x y + (a₀*(y-H))^2 ≤ ε*(2*(b₀-a₀*H)+ε) := by
  obtain ⟨hh, ha, ha', _, hb, _⟩ := parameters hR
  obtain ⟨hr, _, hi⟩ := inverse hR
  obtain ⟨hp, hq, hq'⟩ := estimates hR hw
  rw [cost_eq, minimum_eq] at he
  have h₁ : H-1 ≤ p x y :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hr.le (abs_nonneg _))) hp
  have h₂ : b₀-a₀*H ≤ q R x y :=
    le_trans (le_add_of_nonneg_right (mul_nonneg ha.le (abs_nonneg _))) hq
  have h₃ : H-1+a₀*(y-H) ≤ p x y := by
    rcases le_total y H with hy | hy
    · exact le_trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hy))) h₁
    · linarith only [p_linear x y, mul_le_mul_of_nonneg_right ha'.le (sub_nonneg.mpr hy)]
  constructor
  · have hz : H-r₀*y = H-1-r₀*(y-H) := by linarith only [hi]
    rw [← weighted_identity hR, ← psq, hz]
    exact radial_bound (sub_nonneg.mpr hh.le) h₁ (by linarith only [he, h₂])
      (by linarith only [he, hq'])
  · have hz : b₀-a₀*y = b₀-a₀*H-a₀*(y-H) := by ring
    have hl := qsq hw
    rw [hz] at hl
    have h := radial_bound (z := a₀*(y-H)) (ε := ε) (sub_nonneg.mpr hb.le) h₂
      (by linarith only [he, h₁]) (by linarith only [he, h₃])
    linarith only [h, hl]

/-- Separate bounds for departure and arrival, with the departure weight
replaced by a uniform constant. -/
theorem radial_errors (hR : 1 < R) (hw : 0 ≤ arrivalRadialSq R x y)
    {ε : ℝ} (he : cost R x y - minimumCost R ≤ ε) :
    x^2 ≤ 2*ε*(2*(H-1)+ε) ∧
    arrivalRadialSq R x y ≤ ε*(2*(b₀-a₀*H)+ε) := by
  obtain ⟨h₁, h₂⟩ := near_minimum_radial hR hw he
  obtain ⟨hl, hu⟩ := weight_bounds hR
  have hk : 0 ≤ H^2/4 := by linarith only [hl]
  constructor
  · linarith only [h₁, mul_nonneg hk hw, mul_le_mul_of_nonneg_right hu.le (sq_nonneg x),
      sq_nonneg (r₀*(y-H))]
  · exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h₂

private lemma root_excess {u b x : ℝ} (hb : 0 < b) (hu : u^2 = x^2+b^2) :
    u-b ≤ x^2/(2*b) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [hu, sq_nonneg (u-b)]

/-- At fixed optimal transverse coordinate both squared radial errors
equal x², yet the cost excess is at most a constant times x². -/
theorem radial_axis (hR : 1 < R) (x : ℝ) :
    arrivalRadialSq R x H = x^2 ∧
    cost R x H - minimumCost R ≤
      (1/(2*(H-1)) + 1/(2*(b₀-a₀*H))) * x^2 := by
  obtain ⟨hh, _, _, _, hq, _⟩ := parameters hR
  have hw : arrivalRadialSq R x H = x^2 := by
    have hz := (minimum_two_impulse hR).1
    unfold arrivalRadialSq at hz ⊢
    linear_combination hz
  have hv := qsq (hw.symm ▸ sq_nonneg x : 0 ≤ arrivalRadialSq R x H)
  rw [hw] at hv
  refine ⟨hw, ?_⟩
  rw [cost_eq, minimum_eq, add_mul,
    show 1/(2*(H-1))*x^2 = x^2/(2*(H-1)) by ring,
    show 1/(2*(b₀-a₀*H))*x^2 = x^2/(2*(b₀-a₀*H)) by ring]
  linarith only [root_excess (sub_pos.mpr hh) (psq x H), root_excess (sub_pos.mpr hq) hv]

/-- No positive linear lower bound in radial displacement holds even
arbitrarily close to the optimum with the transverse coordinate fixed. -/
theorem no_linear_radial (hR : 1 < R) {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ x : ℝ, 0 < x ∧ x < η ∧ arrivalRadialSq R x H = x^2 ∧
      cost R x H - minimumCost R < c*x := by
  obtain ⟨hh, _, _, _, hq, _⟩ := parameters hR
  let C := 1/(2*(H-1)) + 1/(2*(b₀-a₀*H))
  have h₁ := sub_pos.mpr hh
  have h₂ := sub_pos.mpr hq
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨x, hx, hu⟩ := exists_between (lt_min hη (div_pos hc hC))
  obtain ⟨hw, he⟩ := radial_axis hR x
  refine ⟨x, hx, (lt_min_iff.mp hu).1, hw, he.trans_lt ?_⟩
  have ht := (lt_div_iff₀ hC).mp (lt_min_iff.mp hu).2
  change C*x^2 < c*x
  linarith only [mul_lt_mul_of_pos_right ht hx]

end

end TwoImpulseStability

#print axioms TwoImpulseStability.weight_bounds
#print axioms TwoImpulseStability.weighted_identity
#print axioms TwoImpulseStability.stability
#print axioms TwoImpulseStability.right_bound
#print axioms TwoImpulseStability.reflected
#print axioms TwoImpulseStability.stability_eq_iff
#print axioms TwoImpulseStability.sharp_coefficient
#print axioms TwoImpulseStability.right_sharp_coefficient
#print axioms TwoImpulseStability.near_minimum_radial
#print axioms TwoImpulseStability.radial_errors
#print axioms TwoImpulseStability.radial_axis
#print axioms TwoImpulseStability.no_linear_radial
