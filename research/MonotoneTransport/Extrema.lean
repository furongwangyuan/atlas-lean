import Signed
import Mathlib.Tactic.LinearCombination

/-!
# The cubic error of a quadratic-exact signed stencil

The target offset μ is the negative of the Courant number. All input offsets are
integers. The cubic certificate is valid at every node in the full radius-R grid.
The extremal construction uses only -R, -1, 0 and R. See Extrema.md for the
interpretation of the signed error in physical units.
-/

open Finset SignedStencil MathlibExt.Analysis.Numerical.GodunovOrderBarrier

namespace SignedExtrema

noncomputable section

variable {s : Finset ℤ} {c : ℤ → ℝ} {R : ℤ} {μ B : ℝ}

/-- The signed numerical error for the unit-grid cubic centered at μ. -/
def cubic (s : Finset ℤ) (c : ℤ → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ s, c i * ((i : ℝ) - μ) ^ 3

/-- Normalizing constant for the supporting cubic. -/
def scale (R : ℤ) : ℝ := (R : ℝ) ^ 2 * ((R : ℝ) ^ 2 - 1)

/-- Negative of the unnormalized certificate at the target. -/
def charge (R : ℤ) (μ : ℝ) : ℝ := -μ * (μ + 1) * ((R : ℝ) ^ 2 - μ)

/-- Quadratic lower bound on negative mass when the target is between -1 and 0. -/
def quadraticCost (R : ℤ) (μ : ℝ) : ℝ := -μ * (μ + 1) / ((R : ℝ) ^ 2 + R)

/-- Unnormalized supporting polynomial. -/
def certificate (R : ℤ) (x : ℝ) : ℝ := ((R : ℝ) ^ 2 - x) * (x * (x + 1))

private lemma right_pos (hR : 2 ≤ R) : 0 < (R : ℝ) ^ 2 + R := by
  have hr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  nlinarith only [hr]

/-- The supporting line has positive slope for radii at least two. -/
theorem scale_pos (hR : 2 ≤ R) : 0 < scale R := by
  have hr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  exact mul_pos (by nlinarith only [hr]) (by nlinarith only [hr])

/-- The lower endpoint uses integrality. The upper endpoint holds on the whole interval. -/
theorem certificate_range (hR : 2 ≤ R) {i : ℤ} (hi : -R ≤ i ∧ i ≤ R) :
    0 ≤ certificate R i ∧ certificate R i ≤ scale R := by
  have hr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hl : -(R : ℝ) ≤ i := by exact_mod_cast hi.1
  have hu : (i : ℝ) ≤ R := by exact_mod_cast hi.2
  have hv : 0 ≤ (R : ℝ) ^ 2 - 1 - i := by nlinarith only [hr, hu]
  constructor
  · have he : gap (-1) i = (i : ℝ) * (i + 1 : ℝ) := by
      unfold gap
      push_cast
      ring
    unfold certificate
    rw [← he]
    exact mul_nonneg (by linarith only [hv]) (gap_nonneg _ _)
  · have he : scale R - certificate R i =
          ((R : ℝ) - i) * ((R : ℝ) + i) * ((R : ℝ) ^ 2 - 1 - i) := by
      unfold scale certificate
      ring
    rw [← sub_nonneg, he]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (by linarith only [hl])) hv

private lemma certificate_sum (hq : ReproducesQuadratics s c (-μ)) (R : ℤ) :
    cubic s c μ + (∑ i ∈ s, c i * certificate R i) = -charge R μ := by
  have he (i : ℤ) : ((i : ℝ) - μ) ^ 3 + certificate R i =
      -(μ ^ 3) + ((R : ℝ) ^ 2 + 3 * μ ^ 2) * (0 + (i : ℝ) * 1) +
        ((R : ℝ) ^ 2 - 1 - 3 * μ) * (0 + (i : ℝ) * 1) ^ 2 := by
    unfold certificate
    ring
  unfold cubic
  rw [← sum_add_distrib]
  simp_rw [← mul_add, he]
  rw [hq]
  unfold charge
  ring

/-- The supporting line for every quadratic-exact signed rule, with either sign of μ. -/
theorem supporting_bound (hR : 2 ≤ R) (hs : ∀ i ∈ s, -R ≤ i ∧ i ≤ R)
    (hq : ReproducesQuadratics s c (-μ)) :
    cubic s c μ + charge R μ ≤ scale R * negativeMass s c := by
  have hsum : 0 ≤ (∑ i ∈ s, c i * certificate R i) + scale R * negativeMass s c := by
    rw [negativeMass, mul_sum, ← sum_add_distrib]
    refine sum_nonneg fun i hi => ?_
    obtain ⟨h₀, h₁⟩ := certificate_range hR (hs i hi)
    have ha := mul_le_mul_of_nonneg_right h₁ (le_max_right (-c i) 0)
    have hb := mul_nonneg h₀ (show 0 ≤ c i + max (-c i) 0 by
      linarith only [le_max_left (-c i) 0])
    linarith only [ha, hb]
  linarith only [hsum, certificate_sum hq R]

/-- A necessary mass bound for quadratic reproduction on any subset of the grid. -/
theorem quadratic_cost_le (hR : 2 ≤ R) (hs : ∀ i ∈ s, -R ≤ i ∧ i ≤ R)
    (hq : ReproducesQuadratics s c (-μ)) :
    quadraticCost R μ ≤ negativeMass s c := by
  have hg (i : ℤ) (hi : i ∈ s) : gap (-1) i ≤ (R : ℝ) ^ 2 + R := by
    have hl : -(R : ℝ) ≤ i := by exact_mod_cast (hs i hi).1
    have hu : (i : ℝ) ≤ R := by exact_mod_cast (hs i hi).2
    have hm := mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ (R : ℝ) + i + 1 by linarith only [hl])
    unfold gap
    push_cast
    nlinarith only [hm]
  have ht : ReproducesQuadratics s c (-(((-1 : ℤ) : ℝ) + (μ + 1))) := by
    rw [show (((-1 : ℤ) : ℝ) + (μ + 1)) = μ by push_cast; ring]
    exact hq
  have h := necessary ht hg (right_pos hR)
  rw [show (μ + 1) * (1 - (μ + 1)) = -μ * (μ + 1) by ring] at h
  exact h

/-- Absolute cubic error at a prescribed upper bound on negative mass. -/
theorem error_lower_bound (hR : 2 ≤ R) (hs : ∀ i ∈ s, -R ≤ i ∧ i ≤ R)
    (hq : ReproducesQuadratics s c (-μ)) (hb : negativeMass s c ≤ B) :
    max 0 (charge R μ - scale R * B) ≤ |cubic s c μ| := by
  have hp := mul_le_mul_of_nonneg_left hb (scale_pos hR).le
  refine max_le (abs_nonneg _) (le_trans ?_ (neg_le_abs _))
  linarith only [hp, supporting_bound hR hs hq]

/-- Numerical minus exact value on a physical cubic, at Courant number -μ.
All lower-order coefficients cancel, leaving the signed leading coefficient
times the cube of the mesh size and the centered unit-grid defect. -/
theorem cubic_profile_error (hq : ReproducesQuadratics s c (-μ)) (a b d e x h : ℝ) :
    (∑ i ∈ s, c i * (a + b * (x + (i : ℝ) * h) + d * (x + (i : ℝ) * h) ^ 2 +
      e * (x + (i : ℝ) * h) ^ 3)) -
    (a + b * (x + μ * h) + d * (x + μ * h) ^ 2 + e * (x + μ * h) ^ 3) =
      e * h ^ 3 * cubic s c μ := by
  -- Subtract e times the cube of the distance from the target.
  let y := x + μ * h
  have ht := hq (a + e * y ^ 3) (b - 3 * e * y ^ 2) (d + 3 * e * y) x h
  rw [sub_eq_iff_eq_add, add_comm (e * h ^ 3 * cubic s c μ)]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun z : ℝ => z + e * h ^ 3 * cubic s c μ) ht) ?_)
  · rw [cubic, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp [y]
    ring
  · dsimp [y]
    ring

/-- On the radius-one grid every quadratic-exact rule has the same cubic defect. -/
theorem radius_one (hs : ∀ i ∈ s, -1 ≤ i ∧ i ≤ 1)
    (hq : ReproducesQuadratics s c (-μ)) : cubic s c μ = -charge 1 μ := by
  have he : (∑ i ∈ s, c i * certificate 1 i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hb := hs i hi
    rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl | rfl | rfl
    all_goals norm_num [certificate]
  have h := certificate_sum hq 1
  rwa [he, add_zero] at h

/-- Increasing the budget cannot eliminate the radius-one cubic error. -/
theorem radius_one_obstruction (hs : ∀ i ∈ s, -1 ≤ i ∧ i ≤ 1)
    (hμ : μ ∈ Set.Ioo (-1 : ℝ) 0) (hq : ReproducesQuadratics s c (-μ)) :
    cubic s c μ < 0 := by
  rw [radius_one hs hq]
  apply neg_lt_zero.mpr
  unfold charge
  refine mul_pos (mul_pos (neg_pos.mpr hμ.2) (by linarith only [hμ.1])) ?_
  push_cast
  nlinarith only [hμ.2]

/-- Use negative masses l and r at the two outermost offsets. The other two entries
are fixed by unit mass and mean μ. -/
def four (R : ℤ) (μ l r : ℝ) (i : ℤ) : ℝ :=
  (if i = -R then -l else 0) +
  (if i = -1 then -μ + R * (l - r) else 0) +
  (if i = 0 then μ + 1 - ((R : ℝ) - 1) * l + ((R : ℝ) + 1) * r else 0) +
  (if i = R then -r else 0)

private lemma four_eval (ha : -R ∈ s) (hb : -1 ∈ s) (hc : 0 ∈ s) (hd : R ∈ s)
    (μ l r : ℝ) (f : ℤ → ℝ) :
    (∑ i ∈ s, f i * four R μ l r i) =
      f (-R) * (-l) + f (-1) * (-μ + R * (l - r)) +
      f 0 * (μ + 1 - ((R : ℝ) - 1) * l + ((R : ℝ) + 1) * r) + f R * (-r) := by
  simp [four, mul_add, mul_ite, sum_add_distrib, ha, hb, hc, hd]

variable {l r : ℝ}

private lemma four_quadratic (ha : -R ∈ s) (hb : -1 ∈ s) (hc : 0 ∈ s) (hd : R ∈ s)
    (hfit : ((R : ℝ) ^ 2 - R) * l + ((R : ℝ) ^ 2 + R) * r = -μ * (μ + 1)) :
    ReproducesQuadratics s (four R μ l r) (-μ) := by
  have h := four_eval ha hb hc hd μ l r (fun _ => 1)
  simp only [one_mul] at h
  rw [reproducesQuadratics_iff_moments]
  refine ⟨?_, ?_, ?_⟩
  · rw [h]
    ring
  · rw [four_eval ha hb hc hd μ l r (fun i => (i : ℝ))]
    push_cast
    ring
  · rw [four_eval ha hb hc hd μ l r (fun i => (i : ℝ) ^ 2)]
    push_cast
    linear_combination -hfit

private lemma four_mass_le (ha : -R ∈ s) (hd : R ∈ s) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hfit : ((R : ℝ) ^ 2 - R) * l + ((R : ℝ) ^ 2 + R) * r = -μ * (μ + 1)) :
    negativeMass s (four R μ l r) ≤ l + r := by
  -- The two bracketing coefficients are sums of nonnegative square terms.
  have h₁ : 0 ≤ -μ + R * (l - r) := by
    calc
      0 ≤ μ ^ 2 + (R : ℝ) ^ 2 * (l + r) := by positivity
      _ = _ := by linear_combination hfit
  have h₀ : 0 ≤ μ + 1 - ((R : ℝ) - 1) * l + ((R : ℝ) + 1) * r := by
    calc
      0 ≤ (μ + 1) ^ 2 + ((R : ℝ) - 1) ^ 2 * l + ((R : ℝ) + 1) ^ 2 * r := by positivity
      _ = _ := by linear_combination hfit
  have selected {x : ℝ} (hx : 0 ≤ x) (i j : ℤ) : 0 ≤ if i = j then x else 0 := by
    split
    · exact hx
    · exact le_rfl
  have neg (i j : ℤ) (x : ℝ) : (if i = j then -x else 0) = -(if i = j then x else 0) := by
    split <;> simp
  calc
    negativeMass s (four R μ l r) ≤
        ∑ i ∈ s, ((if i = -R then l else 0) + (if i = R then r else 0)) := by
      unfold negativeMass
      refine sum_le_sum fun i _ => max_le ?_ (add_nonneg (selected hl i (-R)) (selected hr i R))
      rw [four, neg i (-R) l, neg i R r]
      linarith only [selected h₁ i (-1), selected h₀ i 0]
    _ = l + r := by simp [sum_add_distrib, ha, hd]

private lemma four_cubic (ha : -R ∈ s) (hb : -1 ∈ s) (hc : 0 ∈ s) (hd : R ∈ s)
    (hq : ReproducesQuadratics s (four R μ l r) (-μ)) :
    cubic s (four R μ l r) μ = scale R * (l + r) - charge R μ := by
  have h : (∑ i ∈ s, four R μ l r i * certificate R i) = -scale R * (l + r) := by
    conv_lhs => enter [2, i]; rw [mul_comm]
    rw [four_eval ha hb hc hd μ l r (fun i => certificate R i)]
    unfold certificate scale
    push_cast
    ring
  have he := certificate_sum hq R
  rw [h] at he
  linarith only [he]

/-- The mass at exact cubic reproduction cannot be below the quadratic threshold. -/
theorem threshold_le (hR : 2 ≤ R) (hμ : μ ∈ Set.Icc (-1 : ℝ) 0) :
    quadraticCost R μ ≤ charge R μ / scale R := by
  have hp : 0 ≤ -μ * (μ + 1) := mul_nonneg (neg_nonneg.mpr hμ.2) (by linarith only [hμ.1])
  have hr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  rw [quadraticCost, div_le_div_iff₀ (right_pos hR) (scale_pos hR)]
  unfold charge
  calc
    _ = -μ * (μ + 1) * ((R : ℝ) ^ 2 - R) * ((R : ℝ) ^ 2 + R) := by unfold scale; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hr, hμ.2]) hp) (right_pos hR).le

private lemma split_budget (hR : 2 ≤ R) (hμ : μ ∈ Set.Icc (-1 : ℝ) 0)
    (hlo : quadraticCost R μ ≤ B) (hhi : scale R * B ≤ charge R μ) :
    ∃ l r : ℝ, 0 ≤ l ∧ 0 ≤ r ∧ l + r = B ∧
      ((R : ℝ) ^ 2 - R) * l + ((R : ℝ) ^ 2 + R) * r = -μ * (μ + 1) := by
  have hr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hp : 0 ≤ -μ * (μ + 1) := mul_nonneg (neg_nonneg.mpr hμ.2) (by linarith only [hμ.1])
  have hu : ((R : ℝ) ^ 2 - R) * B ≤ -μ * (μ + 1) := by
    apply (mul_le_mul_iff_right₀ (right_pos hR)).mp
    calc
      _ = scale R * B := by unfold scale; ring
      _ ≤ charge R μ := hhi
      _ ≤ _ := by
        unfold charge
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith only [hr, hμ.1]) hp
  have hd : 0 < 2 * (R : ℝ) := by linarith only [hr]
  let l := (((R : ℝ) ^ 2 + R) * B - -μ * (μ + 1)) / (2 * R)
  have hl : 0 ≤ l := by
    rw [quadraticCost, div_le_iff₀ (right_pos hR), mul_comm B] at hlo
    exact div_nonneg (sub_nonneg.mpr hlo) hd.le
  have hle : l ≤ B := by
    apply (div_le_iff₀ hd).mpr
    linear_combination hu
  refine ⟨l, B - l, hl, sub_nonneg.mpr hle, by ring, ?_⟩
  have he : ((R : ℝ) ^ 2 + R) * B - -μ * (μ + 1) = l * (2 * R) :=
    (div_mul_cancel₀ _ hd.ne').symm
  linear_combination he

/-- Every mass between the two thresholds is realized on the supporting line.
No inner nodes except -1 and 0 are needed. -/
theorem realized (hR : 2 ≤ R) (hs : ∀ i ∈ s, -R ≤ i ∧ i ≤ R)
    (ha : -R ∈ s) (hb : -1 ∈ s) (hc : 0 ∈ s) (hd : R ∈ s)
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 0)
    (hlo : quadraticCost R μ ≤ B) (hhi : scale R * B ≤ charge R μ) :
    ∃ c : ℤ → ℝ, ReproducesQuadratics s c (-μ) ∧ negativeMass s c = B ∧
      cubic s c μ = scale R * B - charge R μ := by
  obtain ⟨l, r, hl, hr, he, hfit⟩ := split_budget hR hμ hlo hhi
  have hq := four_quadratic ha hb hc hd hfit
  have h₃ := four_cubic ha hb hc hd hq
  rw [he] at h₃
  refine ⟨_, hq, le_antisymm ((four_mass_le ha hd hl hr hfit).trans he.le) ?_, h₃⟩
  have h := supporting_bound hR hs hq
  rw [h₃] at h
  apply (mul_le_mul_iff_right₀ (scale_pos hR)).mp
  linarith only [h]

/-- Exact minimum absolute cubic error under a cap on negative coefficient mass. -/
theorem minimum_cubic_error (hR : 2 ≤ R) (hs : ∀ i ∈ s, -R ≤ i ∧ i ≤ R)
    (ha : -R ∈ s) (hb : -1 ∈ s) (hc : 0 ∈ s) (hd : R ∈ s)
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 0) (hB : quadraticCost R μ ≤ B) :
    (∃ c : ℤ → ℝ, ReproducesQuadratics s c (-μ) ∧ negativeMass s c ≤ B ∧
      |cubic s c μ| = max 0 (charge R μ - scale R * B)) ∧
    (∀ c : ℤ → ℝ, ReproducesQuadratics s c (-μ) → negativeMass s c ≤ B →
      max 0 (charge R μ - scale R * B) ≤ |cubic s c μ|) := by
  refine ⟨?_, fun _ hq he => error_lower_bound hR hs hq he⟩
  have hpos := scale_pos hR
  rcases le_total B (charge R μ / scale R) with h | h
  · rw [le_div_iff₀ hpos, mul_comm B] at h
    obtain ⟨c, hq, hm, he⟩ := realized hR hs ha hb hc hd hμ hB h
    refine ⟨c, hq, hm.le, ?_⟩
    rw [he, abs_of_nonpos (sub_nonpos.mpr h), neg_sub, max_eq_right (sub_nonneg.mpr h)]
  · have ht : scale R * (charge R μ / scale R) = charge R μ := by
      rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
    obtain ⟨c, hq, hm, he⟩ := realized hR hs ha hb hc hd hμ (threshold_le hR hμ) ht.le
    refine ⟨c, hq, hm.le.trans h, ?_⟩
    rw [div_le_iff₀ hpos, mul_comm B] at h
    rw [he, ht, sub_self, abs_zero, max_eq_left (sub_nonpos.mpr h)]

/-- A quadratic-exact rule can reproduce cubics within the budget exactly when the
cap reaches the cubic threshold. The statement includes the endpoint shifts. -/
theorem cubic_threshold (hR : 2 ≤ R) (hs : ∀ i ∈ s, -R ≤ i ∧ i ≤ R)
    (ha : -R ∈ s) (hb : -1 ∈ s) (hc : 0 ∈ s) (hd : R ∈ s)
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 0) :
    (∃ c : ℤ → ℝ, ReproducesQuadratics s c (-μ) ∧ negativeMass s c ≤ B ∧ cubic s c μ = 0) ↔
      charge R μ / scale R ≤ B := by
  have hp := scale_pos hR
  constructor
  · rintro ⟨c, hq, hm, he⟩
    rw [div_le_iff₀ hp, mul_comm B]
    have h := supporting_bound hR hs hq
    rw [he, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left hm hp.le)
  · intro h
    have ht : scale R * (charge R μ / scale R) = charge R μ := by
      rw [mul_comm, div_mul_cancel₀ _ hp.ne']
    obtain ⟨c, hq, hm, he⟩ := realized hR hs ha hb hc hd hμ (threshold_le hR hμ) ht.le
    exact ⟨c, hq, hm.le.trans h, he.trans (sub_eq_zero.mpr ht)⟩

end

#print axioms SignedExtrema.scale_pos
#print axioms SignedExtrema.certificate_range
#print axioms SignedExtrema.supporting_bound
#print axioms SignedExtrema.quadratic_cost_le
#print axioms SignedExtrema.error_lower_bound
#print axioms SignedExtrema.cubic_profile_error
#print axioms SignedExtrema.radius_one
#print axioms SignedExtrema.radius_one_obstruction
#print axioms SignedExtrema.threshold_le
#print axioms SignedExtrema.realized
#print axioms SignedExtrema.minimum_cubic_error
#print axioms SignedExtrema.cubic_threshold

end SignedExtrema
