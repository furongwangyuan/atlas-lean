import Ratio
import Mathlib.Tactic.LinearCombination

/-!
# Identification of the Theis parameters from two drawdowns

Locations and times enter only through the ratio of squared radius to time.
The second reading corresponds to the larger value of this ratio. A parameter
pair is always ordered as (storativity, transmissivity).
-/

namespace TheisData

open PhyslibExt.EarthScience.Theis TheisRatio Set

noncomputable section

/-- Two observations with known dimensionless separation k. -/
structure Geometry where
  r : ℝ
  t : ℝ
  R : ℝ
  s : ℝ
  k : ℝ
  hr : 0 < r
  ht : 0 < t
  hR : 0 < R
  hs : 0 < s
  hk : 1 < k
  sep : R ^ 2 * t = k * r ^ 2 * s

variable (g : Geometry) {Q a b u : ℝ} {p : ℝ × ℝ}

/-- Similarity coordinate at the first reading. -/
def coord (p : ℝ × ℝ) : ℝ := theisVariable p.1 p.2 g.r g.t

/-- Positive pair matching a fixed first reading. -/
def first (Q a : ℝ) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ theisDrawdown Q p.1 p.2 g.r g.t = a

/-- Both equations of the inverse problem, with positivity. -/
def fits (Q a b : ℝ) (p : ℝ × ℝ) : Prop :=
  first g Q a p ∧ theisDrawdown Q p.1 p.2 g.R g.s = b

/-- Reconstruct the physical parameters from a first reading and coordinate. -/
def solution (Q a u : ℝ) : ℝ × ℝ :=
  let T := Q * wellFunction u / (4 * Real.pi * a)
  (4 * T * g.t * u / g.r ^ 2, T)

theorem coord_pos (h : first g Q a p) : 0 < coord g p := by
  obtain ⟨hS, hT, _⟩ := h
  have hr := g.hr
  have ht := g.ht
  unfold coord theisVariable
  positivity

theorem first_pos (hQ : 0 < Q) (h : first g Q a p) : 0 < a := by
  have hW := well_pos (coord_pos g h)
  rw [← h.2.2]
  exact mul_pos (div_pos hQ (mul_pos (mul_pos (by norm_num) Real.pi_pos) h.2.1)) hW

theorem second_coord (hT : 0 < p.2) :
    theisVariable p.1 p.2 g.R g.s = g.k * coord g p := by
  have ht := g.ht
  have hs := g.hs
  unfold coord theisVariable
  field_simp
  linear_combination p.1 * g.sep

theorem predict (h : first g Q a p) :
    theisDrawdown Q p.1 p.2 g.R g.s = a * ratio g.k (coord g p) := by
  have hW := well_pos (coord_pos g h)
  rw [← h.2.2]
  unfold theisDrawdown ratio
  rw [second_coord g h.2.1]
  change _ = Q / _ * wellFunction (coord g p) * _
  field_simp

theorem realize (hQ : 0 < Q) (ha : 0 < a) (hu : 0 < u) :
    first g Q a (solution g Q a u) ∧ coord g (solution g Q a u) = u := by
  have ht := g.ht
  have hr := g.hr
  have hW := well_pos hu
  have hπ := Real.pi_pos
  let T := Q * wellFunction u / (4 * Real.pi * a)
  have hT : 0 < T := by unfold T; positivity
  let S := 4 * T * g.t * u / g.r ^ 2
  have hS : 0 < S := by unfold S; positivity
  have hc : theisVariable S T g.r g.t = u := by
    unfold theisVariable S
    field_simp
  refine ⟨⟨hS, hT, ?_⟩, hc⟩
  change Q / (4 * Real.pi * T) * wellFunction (theisVariable S T g.r g.t) = a
  rw [hc]
  unfold T
  field_simp

theorem reconstruct (h : first g Q a p) (ha : 0 < a) :
    p = solution g Q a (coord g p) := by
  have hT := h.2.1
  have ht := g.ht
  have hr := g.hr
  have hπ := Real.pi_pos
  have hv : Q * wellFunction (coord g p) / (4 * Real.pi * a) = p.2 := by
    have e : Q / (4 * Real.pi * p.2) * wellFunction (coord g p) = a := h.2.2
    field_simp at e ⊢
    linarith
  unfold solution
  rw [hv]
  refine Prod.ext ?_ rfl
  dsimp only [coord, theisVariable]
  field_simp

theorem read_ratio (ha : 0 < a) (h : fits g Q a b p) :
    ratio g.k (coord g p) = b / a := by
  rw [eq_div_iff ha.ne', mul_comm, ← predict g h.1]
  exact h.2

theorem ordered (hQ : 0 < Q) (h : fits g Q a b p) : 0 < b ∧ b < a := by
  have ha := first_pos g hQ h.1
  obtain ⟨hl, hu⟩ := ratio_mem g.hk (coord_pos g h.1)
  rw [← h.2, predict g h.1]
  exact ⟨mul_pos ha hl, mul_lt_of_lt_one_right ha hu⟩

theorem solve_at (hQ : 0 < Q) (ha : 0 < a) (hu : 0 < u)
    (e : ratio g.k u = b / a) :
    fits g Q a b (solution g Q a u) := by
  obtain ⟨h, hc⟩ := realize g hQ ha hu
  refine ⟨h, ?_⟩
  rw [predict g h, hc, e]
  field_simp

/-- Positive, strictly ordered readings characterize solvability. Every
solvable pair determines both physical parameters for known pumping rate. -/
theorem identify (hQ : 0 < Q) :
    (∃! p : ℝ × ℝ, fits g Q a b p) ↔ 0 < b ∧ b < a := by
  constructor
  · rintro ⟨p, h, _⟩
    exact ordered g hQ h
  rintro ⟨hb, hba⟩
  have ha := hb.trans hba
  obtain ⟨u, ⟨hu, e⟩, unique⟩ := recover g.hk
    (show b / a ∈ Ioo (0 : ℝ) 1 from ⟨div_pos hb ha, (div_lt_one ha).mpr hba⟩)
  refine ⟨solution g Q a u, solve_at g hQ ha hu e, ?_⟩
  intro v hv
  have same := unique (coord g v) ⟨coord_pos g hv.1, read_ratio g ha hv⟩
  exact (reconstruct g hv.1 ha).trans (by rw [same])

/-- A single positive reading permits distinct parameter pairs, even at fixed Q. -/
theorem one_not_unique (hQ : 0 < Q) (ha : 0 < a) :
    ∃ p v, first g Q a p ∧ first g Q a v ∧ p ≠ v := by
  obtain ⟨h₁, c₁⟩ := realize g hQ ha zero_lt_one
  obtain ⟨h₂, c₂⟩ := realize g hQ ha (show (0 : ℝ) < 2 by norm_num)
  refine ⟨_, _, h₁, h₂, ?_⟩
  intro he
  rw [he, c₂] at c₁
  norm_num at c₁

/-- If the rate is unknown, preserving both observations amounts exactly to
scaling both fitted parameters in proportion to the chosen new rate. -/
theorem rate_scaling (hQ : 0 < Q) (h : fits g Q a b p)
    {c : ℝ} (hc : 0 < c) (v : ℝ × ℝ) :
    fits g (c * Q) a b v ↔ v = (c * p.1, c * p.2) := by
  have same (r t : ℝ) : theisDrawdown (c * Q) (c * p.1) (c * p.2) r t =
      theisDrawdown Q p.1 p.2 r t := by
    unfold theisDrawdown theisVariable
    rw [show r ^ 2 * (c * p.1) = c * (r ^ 2 * p.1) by ring,
        show 4 * (c * p.2) * t = c * (4 * p.2 * t) by ring,
        show 4 * Real.pi * (c * p.2) = c * (4 * Real.pi * p.2) by ring,
        mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne']
  have w : fits g (c * Q) a b (c * p.1, c * p.2) :=
    ⟨⟨mul_pos hc h.1.1, mul_pos hc h.1.2.1, (same g.r g.t).trans h.1.2.2⟩,
      (same g.R g.s).trans h.2⟩
  exact ⟨fun hv => ((identify g (mul_pos hc hQ)).mpr (ordered g hQ h)).unique hv w,
    fun he => he.symm ▸ w⟩

end

end TheisData

#print axioms TheisData.coord_pos
#print axioms TheisData.first_pos
#print axioms TheisData.second_coord
#print axioms TheisData.predict
#print axioms TheisData.realize
#print axioms TheisData.reconstruct
#print axioms TheisData.read_ratio
#print axioms TheisData.ordered
#print axioms TheisData.solve_at
#print axioms TheisData.identify
#print axioms TheisData.one_not_unique
#print axioms TheisData.rate_scaling
