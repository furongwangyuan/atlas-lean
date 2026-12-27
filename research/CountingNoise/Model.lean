import Cutoff
import Lattice

/-!
# When can a finite count law explain two measured moments?

The law lives on nonnegative integers. Only the measured mean and variance
are specified. The count at efficiency p is represented through the two
binomial thinning moment equations. All source witnesses have finite support.
-/

namespace CountingModel

open CountingLattice CountingCutoff Set

noncomputable section

variable {m v M V p l h : ℝ}

/-- Second factorial moment divided by mean squared. -/
def normalized (m v : ℝ) : ℝ := (v-m+m^2)/m^2

/-- The two moment equations, without imposing a particular efficiency window. -/
def model (M V p : ℝ) : Prop :=
  ∃ m v, Feasible m v ∧ M = p*m ∧ V = p^2*v + p*(1-p)*m

/-- Pull the integer supporting lines back to reciprocal mean. -/
theorem source (hm : 0 < m) :
    Feasible m v ↔ admissible (normalized m v) (1/m) := by
  have sign : Feasible m v → 0 ≤ v := by
    intro f
    have vmin := (feasible_iff hm).mp f
    exact le_trans (mul_nonneg (sub_nonneg.mpr (Nat.floor_le hm.le))
      (sub_nonneg.mpr (Nat.lt_floor_add_one _).le)) vmin
  have line (k : ℕ) : test k (1/m) ≤ normalized m v ↔
      2*(k : ℝ)*m - (k : ℝ)*((k : ℝ)+1) ≤ v-m+m^2 := by
    unfold test normalized
    field_simp
  constructor
  · intro f
    refine ⟨?_, fun k => (line k).mpr ((feasible_iff_all hm).mp f k)⟩
    unfold normalized
    field_simp
    linarith [sign f]
  intro h
  exact (feasible_iff_all hm).mpr fun k => (line k).mp (h.2 k)

theorem invariant (hp : 0 < p) (hm : 0 < m) :
    normalized (p*m) (p^2*v + p*(1-p)*m) = normalized m v := by
  unfold normalized
  field_simp
  ring

/-- The variance restriction and the integer lattice together are exact. -/
theorem model_iff (hM : 0 < M) (hp : 0 < p) :
    model M V p ↔ admissible (normalized M V) (p/M) := by
  constructor
  · rintro ⟨m, v, f, rfl, rfl⟩
    have hm := pos_of_mul_pos_right hM hp.le
    rw [invariant hp hm, show p/(p*m) = 1/m by field_simp]
    exact (source hm).mp f
  intro ha
  let m := M/p
  let v := (V-(1-p)*M)/p^2
  have hm : 0 < m := div_pos hM hp
  have hm' : M = p*m := by unfold m; field_simp
  have hv' : V = p^2*v + p*(1-p)*m := by
    unfold v m
    field_simp
    ring
  refine ⟨m, v, (source hm).mpr ?_, hm', hv'⟩
  rw [hm', hv', invariant hp hm, show p/(p*m) = 1/m by field_simp] at ha
  exact ha

/-- Overdispersed or equidispersed observations place no further restriction
on positive efficiencies in the physical range. -/
theorem above (hM : 0 < M) (hp : 0 < p) (h : M ≤ V) : model M V p := by
  apply (model_iff hM hp).mpr
  apply high _ (div_pos hp hM)
  unfold normalized
  exact (one_le_div (by positivity : 0 < M^2)).mpr (by linarith)

/-- Negative second factorial moment is impossible, independent of efficiency. -/
theorem below (hM : 0 < M) (hp : 0 < p) (h : V-M+M^2 < 0) : ¬ model M V p :=
  fun e => negative (div_neg_of_neg_of_pos h (by positivity : 0 < M^2))
    ((model_iff hM hp).mp e)

/-- The exact lower endpoint in the underdispersed case. -/
def floorEfficiency (M V : ℝ) : ℝ :=
  let c := normalized M V
  threshold c ⌊1/(1-c)⌋₊ * M

theorem under (hM : 0 < M) (hp : 0 < p) (h : V < M)
    (hF : 0 ≤ V-M+M^2) : model M V p ↔ floorEfficiency M V ≤ p := by
  have hc : 0 ≤ normalized M V := div_nonneg hF (sq_nonneg M)
  have hc' : normalized M V < 1 :=
    (div_lt_one (by positivity : 0 < M^2)).mpr (by linarith)
  rw [model_iff hM hp, low hc hc', le_div_iff₀ hM]
  rfl

/-- A closed calibration interval is cut at the sharp lower endpoint. -/
theorem calibrated (hM : 0 < M) (hl : 0 < l) (hv : V < M) (hF : 0 ≤ V-M+M^2) :
    {p | p ∈ Icc l h ∧ model M V p} = Icc (max l (floorEfficiency M V)) h := by
  ext x
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hf⟩
    exact ⟨max_le h₁ ((under hM (hl.trans_le h₁) hv hF).mp hf), h₂⟩
  rintro ⟨h₁, h₂⟩
  obtain ⟨a,b⟩ := max_le_iff.mp h₁
  exact ⟨⟨a, h₂⟩, (under hM (hl.trans_le a) hv hF).mpr b⟩

/-- The elementary nonnegative-variance lower bound is always weaker. -/
theorem relaxation (hM : 0 < M) (h : V < M) (hF : 0 ≤ V-M+M^2) :
    1 - V/M ≤ floorEfficiency M V := by
  have hc : 0 ≤ normalized M V := div_nonneg hF (sq_nonneg M)
  have hc' : normalized M V < 1 :=
    (div_lt_one (by positivity : 0 < M^2)).mpr (by linarith)
  have e : 1 - V/M = (1-normalized M V)*M := by
    unfold normalized
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (dominates (index hc hc')) hM.le

/-- An exact example where an efficiency clears the elementary variance
threshold but fails the integer condition. A nearby efficiency works. -/
theorem example_gap :
    1 - (1/3 : ℝ)/1 < 3/4 ∧ ¬ model 1 (1/3) (3/4) ∧ model 1 (1/3) (4/5) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro hf
    have hh := ((model_iff (by norm_num) (by norm_num)).mp hf).2 1
    norm_num [test, normalized] at hh
  refine ⟨5/4, 5/24, ?_, by norm_num, by norm_num⟩
  rw [feasible_iff (by norm_num : (0:ℝ) < 5/4)]
  have he : ⌊(5/4 : ℝ)⌋₊ = 1 := by
    exact Nat.floor_eq_iff (by norm_num : (0:ℝ) ≤ 5/4) |>.mpr ⟨by norm_num, by norm_num⟩
  norm_num [lower, he]

end

end CountingModel

#print axioms CountingModel.source
#print axioms CountingModel.invariant
#print axioms CountingModel.model_iff
#print axioms CountingModel.above
#print axioms CountingModel.below
#print axioms CountingModel.under
#print axioms CountingModel.calibrated
#print axioms CountingModel.relaxation
#print axioms CountingModel.example_gap
