import Intermediate

/-!
# From three absolute differences to one scalar function

All quantities here are dimensionless. An endpoint speed is the nonnegative
root of the specified squared-speed identity. The case of equal parameters
gives the circular value. The proof does not require an evolution in time.
-/

namespace OrbitScaling

open PhyslibExt.Mechanics.NormalizedTwoImpulse (minimumCost hohmannSpeed)
open Real Set Filter Topology

noncomputable section

variable {x y R B : ℝ}

/-- Speed at radius x for the unordered pair of positive apsidal radii x,y. -/
def speed (x y : ℝ) : ℝ := √(2 / x - 2 / (x + y))

/-- Circular speed at x in the normalized scalar model. -/
def circular (x : ℝ) : ℝ := 1 / √x

/-- Three absolute differences, retaining both terms at the shared parameter B. -/
def total (R B : ℝ) : ℝ :=
  |speed 1 B - circular 1| + |speed B R - speed B 1| + |circular R - speed R B|

private theorem radicand (hx : 0 < x) (hy : 0 < y) :
    2 / x - 2 / (x + y) = 2 * y / (x * (x + y)) := by
  field_simp
  ring

private theorem radicand_pos (hx : 0 < x) (hy : 0 < y) : 0 < 2 / x - 2 / (x + y) := by
  rw [radicand hx hy]
  positivity

theorem speed_pos (hx : 0 < x) (hy : 0 < y) : 0 < speed x y :=
  sqrt_pos.mpr (radicand_pos hx hy)

/-- The original squared speed and nonnegativity characterize the chosen branch. -/
theorem speed_iff (hx : 0 < x) (hy : 0 < y) {v : ℝ} :
    v = speed x y ↔ 0 ≤ v ∧ v ^ 2 = 2 / x - 2 / (x + y) := by
  constructor
  · rintro rfl
    exact ⟨(speed_pos hx hy).le, sq_sqrt (radicand_pos hx hy).le⟩
  · rintro ⟨hv, he⟩
    rw [speed, ← he, sqrt_sq hv]

theorem speed_sq (hx : 0 < x) (hy : 0 < y) :
    speed x y ^ 2 = 2 * y / (x * (x + y)) :=
  ((speed_iff hx hy).mp rfl).2.trans (radicand hx hy)

theorem speed_self (hx : 0 < x) : speed x x = circular x := by
  rw [speed, show 2 / x - 2 / (x + x) = 1 / x by field_simp; ring,
    sqrt_div' 1 hx.le, sqrt_one]
  rfl

/-- With the first argument fixed, the opposite radius strictly increases the speed. -/
theorem speed_increasing (hx : 0 < x) : StrictMonoOn (speed x) (Ioi 0) := by
  intro a ha b _ hab
  have ha' : 0 < a := ha
  apply sqrt_lt_sqrt (radicand_pos hx ha').le
  exact sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num)
    (add_pos hx ha') (add_lt_add_right hab x)) _

/-- Switching the two endpoints preserves radius times speed. -/
theorem opposite (hx : 0 < x) (hy : 0 < y) : speed y x = x / y * speed x y := by
  have hp := speed_pos hx hy
  apply (pow_left_inj₀ (speed_pos hy hx).le (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [speed_sq hy hx, mul_pow, speed_sq hx hy]
  field_simp
  ring

/-- Adding the speeds for both arguments of a pair gives the second radical. -/
theorem pair_sum (hx : 0 < x) (hy : 0 < y) :
    speed x y + speed y x = √(2 / x) * √(1 + x / y) := by
  rw [opposite hx hy, ← one_add_mul]
  have hp := speed_pos hx hy
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow, speed_sq hx hy, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  field_simp
  ring

theorem speed_one (hy : 0 < y) : speed 1 y = √(2 / (1 + 1 / y)) := by
  unfold speed
  apply congrArg Real.sqrt
  field_simp
  ring

/-! ### Signs and reduction -/

/-- The first two differences are positive and the last is nonpositive.
Only the last can vanish. -/
theorem signs (hR : 1 < R) (hB : R ≤ B) :
    circular 1 < speed 1 B ∧ speed B 1 < speed B R ∧
    circular R ≤ speed R B ∧ (circular R = speed R B ↔ B = R) := by
  have hr := zero_lt_one.trans hR
  have hb := hr.trans_le hB
  have ho : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr zero_lt_one
  have hu : R ∈ Ioi 0 := mem_Ioi.mpr hr
  have hv : B ∈ Ioi 0 := mem_Ioi.mpr hb
  rw [← speed_self zero_lt_one, ← speed_self hr]
  refine ⟨speed_increasing zero_lt_one ho hv (hR.trans_le hB),
    speed_increasing hb ho hu hR, (speed_increasing hr).monotoneOn hu hv hB, ?_⟩
  exact ⟨fun he => (speed_increasing hr).injOn hv hu he.symm, by rintro rfl; rfl⟩

theorem last_zero_iff (hR : 1 < R) (hB : R ≤ B) :
    |circular R - speed R B| = 0 ↔ B = R := by
  rw [abs_eq_zero, sub_eq_zero]
  exact (signs hR hB).2.2.2

/-- The exact change of variables including the degenerate case B = R. -/
theorem total_cost (hR : 1 < R) (hB : R ≤ B) :
    total R B = OrbitIntermediate.cost R (1 / B) := by
  have hr := zero_lt_one.trans hR
  have hb := hr.trans_le hB
  obtain ⟨ha, hm, hc, _⟩ := signs hR hB
  unfold total OrbitIntermediate.cost
  rw [abs_of_pos (sub_pos.mpr ha), abs_of_pos (sub_pos.mpr hm), abs_of_nonpos (sub_nonpos.mpr hc),
    opposite zero_lt_one hb, speed_one hb, mul_one_div]
  have e := pair_sum hr hb
  unfold circular
  rw [sqrt_one]
  linarith only [e]

/-- Any four nonnegative values satisfying the squared-speed identities give the same cost. -/
theorem total_of_squares (hR : 1 < R) (hB : R ≤ B) {p q u v : ℝ}
    (hp : 0 ≤ p ∧ p ^ 2 = 2 / 1 - 2 / (1 + B))
    (hq : 0 ≤ q ∧ q ^ 2 = 2 / B - 2 / (B + 1))
    (hu : 0 ≤ u ∧ u ^ 2 = 2 / B - 2 / (B + R))
    (hv : 0 ≤ v ∧ v ^ 2 = 2 / R - 2 / (R + B)) :
    |p - circular 1| + |u - q| + |circular R - v| = OrbitIntermediate.cost R (1 / B) := by
  have hr := zero_lt_one.trans hR
  have hb := hr.trans_le hB
  rw [(speed_iff zero_lt_one hb).mpr hp, (speed_iff hb zero_lt_one).mpr hq,
    (speed_iff hb hr).mpr hu, (speed_iff hr hb).mpr hv]
  exact total_cost hR hB

/-- At B = R the final pair is circular and the first pair uses the two reference speeds. -/
theorem boundary_speeds (hR : 1 < R) :
    speed 1 R = hohmannSpeed R ∧ speed R 1 = hohmannSpeed R / R ∧
    speed R R = circular R := by
  have hr := zero_lt_one.trans hR
  have he : speed 1 R = hohmannSpeed R := by
    rw [speed_one hr, hohmannSpeed]
    apply congrArg Real.sqrt
    field_simp
    ring
  refine ⟨he, ?_, speed_self hr⟩
  rw [opposite zero_lt_one hr, he]
  ring

/-- The absolute-difference cost at the finite boundary matches the imported minimum. -/
theorem boundary (hR : 1 < R) : total R R = minimumCost R :=
  (total_cost hR le_rfl).trans (OrbitIntermediate.cost_right hR)

/-! ### Transporting the finite optimization domain -/

theorem image_eq (hR : 1 < R) :
    total R '' Ici R = OrbitIntermediate.cost R '' Ioc 0 (1 / R) := by
  ext c
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨1 / b, (OrbitIntermediate.reciprocal_iff hR).mpr hb, (total_cost hR hb).symm⟩
  · rintro ⟨t, ht, rfl⟩
    have he : 1 / (1 / t) = t := by simp
    have hb : R ≤ 1 / t := (OrbitIntermediate.reciprocal_iff hR).mp (by rwa [he])
    exact ⟨1 / t, hb, by rw [total_cost hR hb, he]⟩

/-- The finite values have the smaller of the two endpoint costs as their infimum. -/
theorem total_glb (hR : 1 < R) :
    IsGLB (total R '' Ici R) (min (OrbitIntermediate.cost R 0) (minimumCost R)) := by
  rw [image_eq hR]
  exact OrbitIntermediate.finite_glb hR

/-- A finite minimizer exists precisely when the right endpoint wins or ties. -/
theorem total_min_iff (hR : 1 < R) :
    (∃ v, IsLeast (total R '' Ici R) v) ↔ minimumCost R ≤ OrbitIntermediate.cost R 0 := by
  rw [image_eq hR]
  exact OrbitIntermediate.finite_min_iff hR

/-- Equality for finite B requires B = R, including an exact tie of the endpoint costs. -/
theorem total_eq_iff (hR : 1 < R) (hB : R ≤ B) :
    total R B = min (OrbitIntermediate.cost R 0) (minimumCost R) ↔
      B = R ∧ minimumCost R ≤ OrbitIntermediate.cost R 0 := by
  rw [total_cost hR hB]
  exact OrbitIntermediate.parameter_eq_iff hR hB

theorem total_limit (hR : 1 < R) :
    Tendsto (total R) atTop (𝓝 ((√2 - 1) * (1 + 1 / √R))) := by
  apply (OrbitIntermediate.limit_infty hR).congr'
  filter_upwards [eventually_ge_atTop R] with b hb
  exact (total_cost hR hb).symm

#print axioms speed_pos
#print axioms speed_iff
#print axioms speed_sq
#print axioms speed_self
#print axioms speed_increasing
#print axioms opposite
#print axioms pair_sum
#print axioms speed_one
#print axioms signs
#print axioms last_zero_iff
#print axioms total_cost
#print axioms total_of_squares
#print axioms boundary_speeds
#print axioms boundary
#print axioms image_eq
#print axioms total_glb
#print axioms total_min_iff
#print axioms total_eq_iff
#print axioms total_limit

end

end OrbitScaling
