import Quantitative

/-!
# Variance accumulated by finite conditional integer stencils

A stage uses integer offsets and a real mean `k + t`, the negative of the signed Courant
number. The stencil and weights can depend on all past offsets, most recent first.
`Valid` imposes the row conditions only along paths reached with positive weight.
The offset mean at a given stage is fixed across these histories. No independence
assumption is needed. The initial history can be empty or a prescribed prefix.

`run` evaluates the finite nested sums on a terminal test function, starting at a
real coordinate with unit mesh. `accumulated` adds conditional row costs along those
paths. The statements concern these kernels, with no assertion of spatial monotonicity
for an update whose coefficients vary from one output site to another.
-/

namespace LatticeComposition

open Finset

noncomputable section

/-- A conditional stencil with a prescribed decomposition of its mean. -/
structure Stage where
  k : ℤ
  t : ℝ
  lower : 0 ≤ t
  upper : t < 1
  support : List ℤ → Finset ℤ
  weight : List ℤ → ℤ → ℝ

/-- The row conditions at a particular history. Weights off the support are ignored. -/
structure Row (a : Stage) (h : List ℤ) : Prop where
  nonneg : ∀ i ∈ a.support h, 0 ≤ a.weight h i
  mass : ∑ i ∈ a.support h, a.weight h i = 1
  first : ∑ i ∈ a.support h, (i : ℝ) * a.weight h i = a.k + a.t

/-- Require the conditional law at the current node and at every positive successor. -/
def Valid : List Stage → List ℤ → Prop
  | [], _ => True
  | a :: l, h => Row a h ∧
      ∀ i ∈ a.support h, 0 < a.weight h i → Valid l (i :: h)

/-- Prescribed sum of offsets, including the integer parts. -/
def mean : List Stage → ℝ
  | [] => 0
  | a :: l => (a.k + a.t) + mean l

/-- Sum of the separate interpolation costs. -/
def budget : List Stage → ℝ
  | [] => 0
  | a :: l => a.t * (1 - a.t) + budget l

/-- Terminal expectation, as a finite tree of sums. -/
def run : List Stage → List ℤ → ℝ → (ℝ → ℝ) → ℝ
  | [], _, x, f => f x
  | a :: l, h, x, f => ∑ i ∈ a.support h, a.weight h i * run l (i :: h) (x + i) f

/-- Expected sum of row costs along the same tree. -/
def accumulated (g : Stage → List ℤ → ℝ) : List Stage → List ℤ → ℝ
  | [], _ => 0
  | a :: l, h => g a h + ∑ i ∈ a.support h, a.weight h i * accumulated g l (i :: h)

/-- Expected excess at one node. -/
def excess (a : Stage) (h : List ℤ) : ℝ :=
  ∑ i ∈ a.support h, a.weight h i * ((i : ℝ) - a.k) * ((i : ℝ) - a.k - 1)

/-- Probability of missing the two bracketing lattice points at this node. -/
def outside (a : Stage) (h : List ℤ) : ℝ :=
  ∑ i ∈ (a.support h).filter (fun i => i ≠ a.k ∧ i ≠ a.k + 1), a.weight h i

/-- Every reached row assigns zero weight outside its bracketing pair. -/
def Adjacent : List Stage → List ℤ → Prop
  | [], _ => True
  | a :: l, h => (∀ i ∈ a.support h, i ≠ a.k → i ≠ a.k + 1 → a.weight h i = 0) ∧
      ∀ i ∈ a.support h, 0 < a.weight h i → Adjacent l (i :: h)

variable {a : Stage} {l : List Stage} {h : List ℤ}

private lemma row_bounds (hr : Row a h) : 0 ≤ outside a h ∧ 2 * outside a h ≤ excess a h := by
  refine ⟨sum_nonneg fun i hi => hr.nonneg i (mem_filter.mp hi).1, ?_⟩
  have hb := LatticeVariance.concentration _ _ _ _ hr.nonneg hr.mass hr.first
  rw [LatticeVariance.identity _ _ _ _ hr.mass hr.first] at hb
  exact le_of_add_le_add_left hb

private lemma row_zero (hr : Row a h) :
    excess a h = 0 ↔ ∀ i ∈ a.support h, i ≠ a.k → i ≠ a.k + 1 → a.weight h i = 0 := by
  have he := LatticeVariance.equality_iff _ _ _ _ hr.nonneg hr.mass hr.first
  rw [LatticeVariance.identity _ _ _ _ hr.mass hr.first, add_eq_left] at he
  exact he

/-- A quadratic terminal test with arbitrary real coefficients. -/
def quad (p q r x : ℝ) : ℝ := p * x ^ 2 + q * x + r

private lemma row_quad (hr : Row a h) (x y p q r : ℝ) :
    ∑ i ∈ a.support h, a.weight h i * quad p q r (x + i + y) =
      quad p q r (x + ((a.k + a.t) + y)) + p * (a.t * (1 - a.t) + excess a h) := by
  unfold excess
  rw [← LatticeVariance.identity _ _ _ _ hr.mass hr.first]
  have he : ∀ i : ℤ, a.weight h i * quad p q r (x + i + y) =
      ((quad p q r (x + y) - p * (a.k + a.t) ^ 2) * a.weight h i +
       (2 * p * (x + y + (a.k + a.t)) + q) * ((i : ℝ) * a.weight h i)) +
        p * (a.weight h i * ((i : ℝ) - (a.k + a.t)) ^ 2) := by
    intro i
    unfold quad
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hr.mass, hr.first]
  unfold quad
  ring

/-- Every quadratic is transported by the net mean, plus its quadratic coefficient
times the sum of the interpolation budget and the expected excess. -/
theorem run_quadratic (hv : Valid l h) (x p q r : ℝ) :
    run l h x (quad p q r) =
      quad p q r (x + mean l) + p * (budget l + accumulated excess l h) := by
  induction l generalizing h x with
  | nil => simp [run, mean, budget, accumulated]
  | cons a l ih =>
    obtain ⟨hr, hn⟩ := hv
    have he : ∀ i ∈ a.support h, a.weight h i * run l (i :: h) (x + i) (quad p q r) =
        a.weight h i * quad p q r (x + i + mean l) +
          p * (a.weight h i * (budget l + accumulated excess l (i :: h))) := by
      intro i hi
      rcases (hr.nonneg i hi).eq_or_lt with hz | hp
      · simp [← hz]
      rw [ih (hn i hi hp)]
      ring
    have hs : ∑ i ∈ a.support h, a.weight h i * (budget l + accumulated excess l (i :: h)) =
        budget l + ∑ i ∈ a.support h, a.weight h i * accumulated excess l (i :: h) := by
      simp_rw [mul_add]
      rw [sum_add_distrib, ← sum_mul, hr.mass, one_mul]
    rw [run, mean, budget, accumulated, sum_congr rfl he, sum_add_distrib, row_quad hr,
      ← mul_sum, hs]
    ring

/-- The terminal action preserves constants and transports the identity by the net mean. -/
theorem affine_moments (hv : Valid l h) (x : ℝ) :
    run l h x (fun _ => 1) = 1 ∧ run l h x (fun y => y) = x + mean l := by
  constructor
  · have he : quad 0 0 1 = fun _ => 1 := by
      funext y
      simp [quad]
    simpa [he] using run_quadratic hv x 0 0 1
  · have he : quad 0 1 0 = fun y => y := by
      funext y
      simp [quad]
    simpa [he] using run_quadratic hv x 0 1 0

/-- Centred second moment of the sum of all integer offsets. -/
def variance (l : List Stage) (h : List ℤ) : ℝ :=
  run l h 0 (fun y => (y - mean l) ^ 2)

/-- Exact finite-path variance decomposition under conditional mean constraints. -/
theorem variance_eq (hv : Valid l h) :
    variance l h = budget l + accumulated excess l h := by
  have he : (fun y => (y - mean l) ^ 2) = quad 1 (-2 * mean l) (mean l ^ 2) := by
    funext y
    unfold quad
    ring
  rw [variance, he, run_quadratic hv]
  unfold quad
  ring

/-- Evaluate a quadratic on a mesh of spacing `d` from an arbitrary origin `x`.
The error in physical units is the quadratic coefficient times `d²` times the variance. -/
theorem grid_error (hv : Valid l h) (x d p q r : ℝ) :
    run l h 0 (fun y => quad p q r (x + d * y)) - quad p q r (x + d * mean l) =
      p * d ^ 2 * variance l h := by
  have he : (fun y => quad p q r (x + d * y)) =
      quad (p * d ^ 2) ((2 * p * x + q) * d) (quad p q r x) := by
    funext y
    unfold quad
    ring
  rw [he, run_quadratic hv, ← variance_eq hv]
  unfold quad
  ring

/-- Conditional variance of a stage at one specified history. -/
def rowVariance (a : Stage) (h : List ℤ) : ℝ :=
  ∑ i ∈ a.support h, a.weight h i * ((i : ℝ) - (a.k + a.t)) ^ 2

/-- The variance of the total offset is exactly the expected sum of conditional
variances, even if the rows at later stages depend on all the previous steps. -/
theorem variance_additive (hv : Valid l h) :
    variance l h = accumulated rowVariance l h := by
  rw [variance_eq hv]
  induction l generalizing h with
  | nil => simp [budget, accumulated]
  | cons a l ih =>
    obtain ⟨hr, hn⟩ := hv
    have he : ∀ i ∈ a.support h,
        a.weight h i * accumulated rowVariance l (i :: h) =
        a.weight h i * budget l + a.weight h i * accumulated excess l (i :: h) := by
      intro i hi
      rcases (hr.nonneg i hi).eq_or_lt with hz | hp
      · simp [← hz]
      rw [← ih (hn i hi hp), mul_add]
    have hrw : rowVariance a h = a.t * (1 - a.t) + excess a h :=
      LatticeVariance.identity _ _ _ _ hr.mass hr.first
    rw [budget, accumulated, accumulated, hrw, sum_congr rfl he, sum_add_distrib,
      ← sum_mul, hr.mass]
    ring

/-- Every expected departure from the adjacent pair adds at least two units of excess. -/
theorem accumulated_bounds (hv : Valid l h) :
    0 ≤ accumulated outside l h ∧ 2 * accumulated outside l h ≤ accumulated excess l h := by
  induction l generalizing h with
  | nil => simp [accumulated]
  | cons a l ih =>
    obtain ⟨hr, hn⟩ := hv
    obtain ⟨h₀, h₂⟩ := row_bounds hr
    rw [accumulated, accumulated, mul_add, mul_sum]
    constructor
    · refine add_nonneg h₀ (sum_nonneg ?_)
      intro i hi
      rcases (hr.nonneg i hi).eq_or_lt with hz | hp
      · rw [← hz, zero_mul]
      exact mul_nonneg hp.le (ih (hn i hi hp)).1
    · refine add_le_add h₂ (sum_le_sum ?_)
      intro i hi
      rw [mul_left_comm]
      rcases (hr.nonneg i hi).eq_or_lt with hz | hp
      · rw [← hz, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (ih (hn i hi hp)).2 hp.le

/-- The budget and the off-pair correction are both charged before the final averaging. -/
theorem concentration (hv : Valid l h) :
    budget l + 2 * accumulated outside l h ≤ variance l h := by
  rw [variance_eq hv]
  exact add_le_add le_rfl (accumulated_bounds hv).2

private lemma excess_nonneg (hv : Valid l h) : 0 ≤ accumulated excess l h := by
  obtain ⟨hp, he⟩ := accumulated_bounds hv
  exact (mul_nonneg (by norm_num) hp).trans he

/-- The summed budget is a lower bound irrespective of history dependence. -/
theorem budget_le_variance (hv : Valid l h) : budget l ≤ variance l h := by
  rw [variance_eq hv]
  exact le_add_of_nonneg_right (excess_nonneg hv)

private lemma accumulated_zero (hv : Valid l h) :
    accumulated excess l h = 0 ↔ Adjacent l h := by
  induction l generalizing h with
  | nil => simp [accumulated, Adjacent]
  | cons a l ih =>
    obtain ⟨hr, hn⟩ := hv
    obtain ⟨h₀, h₂⟩ := row_bounds hr
    have hx : 0 ≤ excess a h := (mul_nonneg (by norm_num) h₀).trans h₂
    have ht : ∀ i ∈ a.support h, 0 ≤ a.weight h i * accumulated excess l (i :: h) := by
      intro i hi
      rcases (hr.nonneg i hi).eq_or_lt with hz | hp
      · rw [← hz, zero_mul]
      exact mul_nonneg hp.le (excess_nonneg (hn i hi hp))
    rw [accumulated, Adjacent, ← row_zero hr]
    constructor
    · intro he
      have hs := sum_nonneg ht
      have ha : excess a h = 0 := by linarith
      rw [ha, zero_add] at he
      refine ⟨ha, ?_⟩
      intro i hi hp
      apply (ih (hn i hi hp)).mp
      exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg ht).mp he i hi)).resolve_left hp.ne'
    · rintro ⟨ha, hs⟩
      rw [ha, zero_add]
      refine sum_eq_zero ?_
      intro i hi
      rcases (hr.nonneg i hi).eq_or_lt with hz | hp
      · rw [← hz, zero_mul]
      rw [(ih (hn i hi hp)).mpr (hs i hi hp), mul_zero]

/-- Equality is equivalent to adjacent support at every node of positive path weight. -/
theorem equality_iff (hv : Valid l h) : variance l h = budget l ↔ Adjacent l h := by
  rw [variance_eq hv, add_eq_left, accumulated_zero hv]

/-- At an optimal node every test on the next offset is averaged with the unique
adjacent weights. The stencil need not list points of zero mass. -/
theorem optimal_row (hv : Valid (a :: l) h)
    (he : variance (a :: l) h = budget (a :: l)) (f : ℤ → ℝ) :
    ∑ i ∈ a.support h, a.weight h i * f i =
      (1 - a.t) * f a.k + a.t * f (a.k + 1) := by
  obtain ⟨hz, _⟩ := (equality_iff hv).mp he
  obtain ⟨hr, _⟩ := hv
  have hd : ∀ i ∈ a.support h, a.weight h i * f i =
      (f a.k - a.k * (f (a.k + 1) - f a.k)) * a.weight h i +
        (f (a.k + 1) - f a.k) * ((i : ℝ) * a.weight h i) := by
    intro i hi
    by_cases hl : i = a.k
    · subst i
      ring
    by_cases hu : i = a.k + 1
    · subst i
      rw [Int.cast_add, Int.cast_one]
      ring
    simp [hz i hi hl hu]
  rw [sum_congr rfl hd, sum_add_distrib, ← mul_sum, ← mul_sum, hr.mass, hr.first]
  ring

/-- Keep the prescribed mean and use the adjacent two-point stencil at every node. -/
def Stage.interpolate (a : Stage) : Stage :=
  { a with
    support := fun _ => {a.k, a.k + 1}
    weight := fun _ i => if i = a.k then 1 - a.t else a.t }

private lemma interpolation_row (a : Stage) (h : List ℤ) : Row a.interpolate h := by
  constructor
  · intro i _
    change 0 ≤ if i = a.k then 1 - a.t else a.t
    split
    · exact (sub_pos.mpr a.upper).le
    · exact a.lower
  all_goals
    simp [Stage.interpolate, show a.k ≠ a.k + 1 by omega, show a.k + 1 ≠ a.k by omega]
  ring

private lemma interpolate_spec (l : List Stage) (h : List ℤ) :
    Valid (l.map Stage.interpolate) h ∧ Adjacent (l.map Stage.interpolate) h ∧
      mean (l.map Stage.interpolate) = mean l ∧ budget (l.map Stage.interpolate) = budget l := by
  induction l generalizing h with
  | nil => simp [Valid, Adjacent, mean, budget]
  | cons a l ih =>
    obtain ⟨_, _, hm, hb⟩ := ih h
    rw [List.map_cons, Valid, Adjacent, mean, budget, mean, budget, hm, hb]
    refine ⟨⟨interpolation_row a h, fun i _ _ => (ih (i :: h)).1⟩, ⟨?_, ?_⟩, rfl, rfl⟩
    · intro i hi hk hu
      have hi' : i ∈ ({a.interpolate.k, a.interpolate.k + 1} : Finset ℤ) := hi
      simp [hk, hu] at hi'
    exact fun i _ _ => (ih (i :: h)).2.1

/-- The budget is attained for any list of prescribed means when supports are free. -/
theorem realized (l : List Stage) (h : List ℤ) :
    Valid (l.map Stage.interpolate) h ∧ mean (l.map Stage.interpolate) = mean l ∧
      variance (l.map Stage.interpolate) h = budget l := by
  obtain ⟨hv, ha, hm, hb⟩ := interpolate_spec l h
  exact ⟨hv, hm, ((equality_iff hv).mpr ha).trans hb⟩

/-- Count stages with nonintegral prescribed offsets. -/
def fractional : List Stage → ℕ
  | [] => 0
  | a :: l => if a.t = 0 then fractional l else fractional l + 1

private lemma budget_nonneg (l : List Stage) : 0 ≤ budget l := by
  induction l with
  | nil => exact le_rfl
  | cons a _ ih => exact add_nonneg (mul_nonneg a.lower (sub_pos.mpr a.upper).le) ih

private lemma budget_zero (l : List Stage) : budget l = 0 ↔ fractional l = 0 := by
  induction l with
  | nil => simp [budget, fractional]
  | cons a l ih =>
    by_cases hz : a.t = 0
    · simp [budget, fractional, hz, ih]
    have hp := mul_pos (lt_of_le_of_ne a.lower (Ne.symm hz)) (sub_pos.mpr a.upper)
    have hb : 0 < budget (a :: l) := add_pos_of_pos_of_nonneg hp (budget_nonneg l)
    simp [hb.ne', fractional, hz]

/-- The total offset has zero variance exactly for integral stages with optimal rows. -/
theorem variance_zero (hv : Valid l h) :
    variance l h = 0 ↔ fractional l = 0 ∧ Adjacent l h := by
  rw [← budget_zero, ← equality_iff hv]
  have h₀ := budget_nonneg l
  have h₁ := budget_le_variance hv
  constructor
  · intro he
    constructor <;> linarith
  · rintro ⟨he, hv'⟩
    exact hv'.trans he

/-- On the unit grid, reproduction of every quadratic is equivalent to using only
integer means and their exact shifts at all reached rows. -/
theorem quadratics_iff (hv : Valid l h) :
    (∀ x p q r : ℝ, run l h x (quad p q r) = quad p q r (x + mean l)) ↔
      fractional l = 0 ∧ Adjacent l h := by
  rw [← variance_zero hv]
  constructor
  · intro he
    have hv' := he 0 1 0 0
    rw [run_quadratic hv, ← variance_eq hv, one_mul, add_eq_left] at hv'
    exact hv'
  · intro hz x p q r
    rw [run_quadratic hv, ← variance_eq hv, hz, mul_zero, add_zero]

private lemma merge (s t : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (ht : 0 ≤ t) (ht' : t < 1) :
    ∃ n : ℤ, ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ s + t = n + u ∧
      u * (1 - u) ≤ s * (1 - s) + t * (1 - t) ∧
      (u * (1 - u) = s * (1 - s) + t * (1 - t) ↔ s = 0 ∨ t = 0) := by
  by_cases he : s + t < 1
  · refine ⟨0, s + t, add_nonneg hs ht, he, by simp, ?_, ?_⟩
    · nlinarith [mul_nonneg hs ht]
    constructor
    · intro h
      exact mul_eq_zero.mp (show s * t = 0 by nlinarith)
    · rintro (h | h) <;> simp [h]
  have hpos := mul_pos (sub_pos.mpr hs') (sub_pos.mpr ht')
  refine ⟨1, s + t - 1, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [Int.cast_one]
    ring
  · nlinarith
  constructor
  · intro h
    exfalso
    nlinarith
  · rintro (h | h) <;> linarith

/-- For the net mean, one interpolation costs at most the sum of the per-stage
interpolation costs. Equality holds exactly for at most one fractional stage. -/
theorem direct_regrid (l : List Stage) :
    ∃ k : ℤ, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ mean l = k + t ∧ t * (1 - t) ≤ budget l ∧
      (t * (1 - t) = budget l ↔ fractional l ≤ 1) := by
  induction l with
  | nil => exact ⟨0, 0, by norm_num [mean, budget, fractional]⟩
  | cons a l ih =>
    obtain ⟨k, t, ht, hu, hm, hb, he⟩ := ih
    obtain ⟨n, u, hu₀, hu₁, hs, hb', he'⟩ := merge a.t t a.lower a.upper ht hu
    refine ⟨a.k + k + n, u, hu₀, hu₁, ?_, ?_, ?_⟩
    · rw [mean, hm, Int.cast_add, Int.cast_add]
      linarith
    · exact hb'.trans (add_le_add le_rfl hb)
    have hiff : u * (1 - u) = budget (a :: l) ↔
        (a.t = 0 ∨ t = 0) ∧ fractional l ≤ 1 := by
      rw [budget, ← he', ← he]
      constructor
      · intro h
        constructor <;> linarith
      · rintro ⟨h₁, h₂⟩
        rw [h₁, h₂]
    rw [hiff, fractional]
    by_cases hz : a.t = 0
    · simp [hz]
    rw [ite_eq_right hz]
    constructor
    · rintro ⟨ha, hf⟩
      have ht₀ := ha.resolve_left hz
      have hb₀ := (budget_zero l).mp (by rw [← he.mpr hf, ht₀, zero_mul])
      omega
    · intro hf
      have hf₀ : fractional l = 0 := by omega
      have he₀ := (he.mpr (show fractional l ≤ 1 by omega)).trans ((budget_zero l).mpr hf₀)
      exact ⟨Or.inr ((mul_eq_zero.mp he₀).resolve_right (sub_pos.mpr hu).ne'), by omega⟩

/-- A direct two-point stencil realizes the net mean. Its saving over the actual
composition is at least the entire accumulated excess. Its variance matches the
composition exactly for adjacent rows with at most one fractional stage. -/
theorem direct_comparison (hv : Valid l h) :
    ∃ k : ℤ, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ mean l = k + t ∧
      (∃ c : ℤ → ℝ, (∀ i ∈ ({k, k + 1} : Finset ℤ), 0 ≤ c i) ∧
        (∑ i ∈ ({k, k + 1} : Finset ℤ), c i) = 1 ∧
        (∑ i ∈ ({k, k + 1} : Finset ℤ), (i : ℝ) * c i) = mean l ∧
        (∑ i ∈ ({k, k + 1} : Finset ℤ), c i * ((i : ℝ) - mean l) ^ 2) = t * (1 - t)) ∧
      t * (1 - t) + accumulated excess l h ≤ variance l h ∧
      (t * (1 - t) = variance l h ↔ fractional l ≤ 1 ∧ Adjacent l h) := by
  obtain ⟨k, t, ht, hu, hm, hb, he⟩ := direct_regrid l
  refine ⟨k, t, ht, hu, hm, ?_, ?_, ?_⟩
  · rw [hm]
    exact LatticeVariance.realized k t ht hu.le
  · rw [variance_eq hv]
    exact add_le_add hb le_rfl
  rw [← he, ← equality_iff hv]
  have hle := budget_le_variance hv
  constructor
  · intro hx
    constructor <;> linarith
  · rintro ⟨hx, hy⟩
    exact hx.trans hy.symm

/-- Two half-cell steps cost at least one half, in either direction. -/
example (a b : Stage) (ha : a.t = 1 / 2) (hb : b.t = 1 / 2) (hv : Valid [a, b] h) :
    1 / 2 ≤ variance [a, b] h := by
  apply le_trans _ (budget_le_variance hv)
  norm_num [budget, ha, hb]

end

#print axioms run_quadratic
#print axioms affine_moments
#print axioms variance_eq
#print axioms grid_error
#print axioms variance_additive
#print axioms accumulated_bounds
#print axioms concentration
#print axioms budget_le_variance
#print axioms equality_iff
#print axioms optimal_row
#print axioms realized
#print axioms variance_zero
#print axioms quadratics_iff
#print axioms direct_regrid
#print axioms direct_comparison

end LatticeComposition
