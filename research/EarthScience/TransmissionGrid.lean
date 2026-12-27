import FrozenBand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transmission bins for evaluation at twice the fitting amount

The reuse error at twice the fitting amount is the within-bin variance of
the transmitted fraction. Equal spacing in that fraction controls the last
unbounded coefficient interval as well as the finite intervals.
-/

open Set MeasureTheory Filter
open PhyslibExt.EarthScience.Malkmus

namespace TransmissionGrid

/-- A weighted second-moment identity and the sharp range bound, with no
normalization of the mass. Only the three displayed integrals are needed. -/
theorem variance_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f y : α → ℝ} {a b m : ℝ}
    (hp : 0 ≤ᵐ[μ] f) (hr : ∀ᵐ x ∂μ, a ≤ y x ∧ y x ≤ b)
    (h0 : Integrable f μ) (h1 : Integrable (fun x => f x * y x) μ)
    (h2 : Integrable (fun x => f x * (y x)^2) μ)
    (hm : (∫ x, f x ∂μ) * m = ∫ x, f x * y x ∂μ) :
    let R := (∫ x, f x * (y x)^2 ∂μ) - (∫ x, f x ∂μ) * m^2
    R = (∫ x, f x * (y x - m)^2 ∂μ) ∧
    R ≤ (∫ x, f x ∂μ) * ((b - a)^2 / 4) := by
  dsimp only
  constructor
  · have he : (fun x => f x * (y x - m)^2) =
        fun x => f x * y x ^ 2 - f x * y x * (2 * m) + f x * m^2 := by
      funext x
      ring
    have hsub : Integrable (fun x => f x * y x ^ 2 - f x * y x * (2 * m)) μ :=
      h2.sub (h1.mul_const (2 * m))
    rw [he, integral_add hsub (h0.mul_const (m^2)),
      integral_sub h2 (h1.mul_const (2 * m)), integral_mul_const (2 * m),
      integral_mul_const (m^2), ← hm]
    ring
  · have hle : (fun x => f x * (y x)^2) ≤ᵐ[μ]
        (fun x => f x * y x * (a + b) - f x * (a * b)) := by
      filter_upwards [hp, hr] with x hx hxy
      have hg : 0 ≤ f x := hx
      exact le_of_sub_nonneg (by
        convert mul_nonneg hg (mul_nonneg (sub_nonneg.mpr hxy.1) (sub_nonneg.mpr hxy.2)) using 1
        ring)
    have hlin : Integrable (fun x => f x * y x * (a + b) - f x * (a * b)) μ :=
      (h1.mul_const (a + b)).sub (h0.mul_const (a * b))
    have hint := integral_mono_ae h2 hlin hle
    rw [integral_sub (h1.mul_const (a + b)) (h0.mul_const (a * b)),
      integral_mul_const (a + b), integral_mul_const (a * b), ← hm] at hint
    have hg : 0 ≤ ∫ x, f x ∂μ := integral_nonneg_of_ae hp
    linarith only [hint, mul_nonneg hg (sq_nonneg (m - (a + b) / 2))]

variable {n : ℕ} {b : Fin (n + 1) → ℝ} {S B u : ℝ}

private lemma fit {I : Set ℝ} (hu : 0 < u)
    (hp : 0 < deltaH S B u I ∧ deltaH S B u I ≤ deltaG S B I) :
    deltaG S B I * Real.exp (-meanCoefficient S B u I * u) = deltaH S B u I := by
  have hg := hp.1.trans_le hp.2
  rw [neg_mul, meanCoefficient, mul_right_comm, one_div, inv_mul_cancel₀ hu.ne', one_mul,
    Real.exp_neg, Real.exp_log (div_pos hg hp.1), inv_div, mul_div_cancel₀ _ hg.ne']

private lemma double_exp (k u : ℝ) :
    Real.exp (-k * u)^2 = Real.exp (-k * (2 * u)) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private lemma cell {i : Fin (n + 1)} (hb : b 0 = 0) (hmo : StrictMono b) :
    MeasurableSet (bin b i) ∧ bin b i ⊆ Ioi 0 := by
  have h0 (j) := hb.symm.trans_le (hmo.monotone (Fin.zero_le j))
  cases i using Fin.lastCases with
  | last =>
    rw [bin, Fin.lastCases_last]
    exact ⟨measurableSet_Ioi, fun _ hk => (h0 _).trans_lt hk⟩
  | cast j =>
    rw [bin, Fin.lastCases_castSucc]
    exact ⟨measurableSet_Ioc, fun _ hk => (h0 _).trans_lt hk.1⟩

/-- The exact error on one bin at amount 2u equals its weighted squared
deviation at u. The range bound can be used on the unbounded tail. -/
theorem cell_error (hS : 0 < S) (hB : 0 < B) (hu : 0 < u)
    (hb : b 0 = 0) (hmo : StrictMono b) (i : Fin (n + 1)) {lo hi : ℝ}
    (hr : ∀ k ∈ bin b i, lo ≤ Real.exp (-k * u) ∧ Real.exp (-k * u) ≤ hi) :
    let I := bin b i
    let c := meanCoefficient S B u I
    let R := deltaH S B (2 * u) I - deltaG S B I * Real.exp (-c * (2 * u))
    R = (∫ k in I, density S B k * (Real.exp (-k * u) - Real.exp (-c * u))^2) ∧
    R ≤ deltaG S B I * ((hi - lo)^2 / 4) := by
  have h₁ := (transmission_preserved hS hB hu hb hmo).1 i
  have h₂ := (transmission_preserved hS hB (show 0 < 2 * u by positivity) hb hmo).1 i
  have hI := cell (i := i) hb hmo
  let μ := volume.restrict (bin b i)
  have hp : 0 ≤ᵐ[μ] density S B :=
    (ae_restrict_mem hI.1).mono fun k hk => (density_pos hS hB (hI.2 hk)).le
  have h0 : Integrable (density S B) μ := Integrable.of_integral_ne_zero (h₁.1.trans_le h₁.2).ne'
  have h1 : Integrable (fun k => density S B k * Real.exp (-k * u)) μ :=
    Integrable.of_integral_ne_zero h₁.1.ne'
  have h2 : Integrable (fun k => density S B k * Real.exp (-k * u)^2) μ := by
    simp_rw [double_exp]
    exact Integrable.of_integral_ne_zero h₂.1.ne'
  have h := variance_bound (y := fun k => Real.exp (-k * u)) (m := Real.exp
    (-meanCoefficient S B u (bin b i) * u)) hp ((ae_restrict_mem hI.1).mono hr)
    h0 h1 h2 (fit hu h₁)
  dsimp only at h
  simp_rw [double_exp] at h
  exact h

/-- Transmitted fraction at cut i of an (n+1)-bin grid. -/
noncomputable def edge (i : Fin (n + 1)) : ℝ := 1 - (i.val : ℝ) / (n + 1 : ℝ)

/-- Place the cuts uniformly in transmission at the fitting amount u. -/
noncomputable def cuts (u : ℝ) (i : Fin (n + 1)) : ℝ := -Real.log (edge i) / u

private lemma edge_pos (i : Fin (n + 1)) : 0 < edge i := by
  apply sub_pos.mpr
  rw [div_lt_one (by positivity : (0 : ℝ) < n + 1)]
  exact_mod_cast i.isLt

theorem ordered_cuts (hu : 0 < u) :
    cuts (n := n) u 0 = 0 ∧ StrictMono (cuts (n := n) u) := by
  constructor
  · simp [cuts, edge]
  · intro i j hij
    apply div_lt_div_of_pos_right _ hu
    apply neg_lt_neg
    apply Real.log_lt_log (edge_pos j)
    apply sub_lt_sub_left
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (show i.val < j.val from hij)) (by positivity)

private lemma edge_exp (hu : 0 < u) (i : Fin (n + 1)) :
    Real.exp (-cuts u i * u) = edge i := by
  rw [neg_mul, cuts, div_mul_cancel₀ _ hu.ne', neg_neg, Real.exp_log (edge_pos i)]

/-- Every cell, including the last infinite interval, has transmitted width at most
1/(n+1) at the fit. The last cell needs no bound on the coefficient. -/
theorem transmitted_width (hu : 0 < u) (i : Fin (n + 1))
    (k : ℝ) (hk : k ∈ bin (cuts u) i) :
    edge i - 1 / (n + 1 : ℝ) ≤ Real.exp (-k * u) ∧ Real.exp (-k * u) ≤ edge i := by
  have hmono : StrictAnti (fun x : ℝ => Real.exp (-x * u)) := by
    intro x y h
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg h) hu)
  cases i using Fin.lastCases with
  | last =>
    rw [bin, Fin.lastCases_last, mem_Ioi] at hk
    have he : edge (Fin.last n) - 1 / (n + 1 : ℝ) = 0 := by
      simp only [edge, Fin.val_last]
      field_simp
      ring
    rw [he]
    exact ⟨(Real.exp_pos _).le, (hmono hk).le.trans_eq (edge_exp hu _)⟩
  | cast j =>
    rw [bin, Fin.lastCases_castSucc, mem_Ioc] at hk
    have he : edge j.castSucc - 1 / (n + 1 : ℝ) = edge j.succ := by
      simp only [edge, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [he, ← edge_exp hu j.succ, ← edge_exp hu j.castSucc]
    exact ⟨hmono.antitone hk.2, (hmono hk.1).le⟩

private lemma membership (hmo : StrictMono b) (i : Fin (n + 1)) (k : ℝ) :
    k ∈ bin b i ↔ b i < k ∧ ∀ j, i < j → k ≤ b j := by
  cases i using Fin.lastCases with
  | last =>
    rw [bin, Fin.lastCases_last, mem_Ioi]
    exact ⟨fun hk => ⟨hk, fun j hj => ((Fin.le_last j).not_gt hj).elim⟩, And.left⟩
  | cast j =>
    rw [bin, Fin.lastCases_castSucc, mem_Ioc]
    exact ⟨fun hk => ⟨hk.1, fun r hr =>
      hk.2.trans (hmo.monotone (Fin.castSucc_lt_iff_succ_le.mp hr))⟩,
      fun hk => ⟨hk.1, hk.2 _ Fin.castSucc_lt_succ⟩⟩

/-- The sum of the bin masses is independent of the cuts. This does not
require a separate normalization theorem for the Malkmus density. -/
theorem mass_total (hS : 0 < S) (hB : 0 < B) (hb : b 0 = 0) (hmo : StrictMono b) :
    (∑ i, deltaG S B (bin b i)) = ∫ k in Ioi (0 : ℝ), density S B k := by
  have hcell (i) := cell (i := i) hb hmo
  have hd : Pairwise (fun i j => Disjoint (bin b i) (bin b j)) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    intro k hi hj
    rw [membership hmo] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.1.not_ge (hi.2 j h)
    · exact hi.1.not_ge (hj.2 i h)
  have he : (⋃ i, bin b i) = Ioi 0 := by
    apply le_antisymm (iUnion_subset fun i => (hcell i).2)
    intro k hk
    let good := Finset.univ.filter fun i => b i < k
    have hn : good.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.trans_lt hk⟩⟩
    refine mem_iUnion.mpr ⟨good.max' hn, (membership hmo _ _).mpr
      ⟨(Finset.mem_filter.mp (good.max'_mem hn)).2, ?_⟩⟩
    intro j hj
    exact le_of_not_gt fun h => hj.not_ge
      (good.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hi (i) := (integrableOn_density hS hB).mono_set (hcell i).2
  have hadd := integral_iUnion_fintype (fun i => (hcell i).1) hd hi
  rw [he] at hadd
  exact hadd.symm

/-- For n+1 equal transmission intervals and any positive band parameters, the
strict underestimate at twice the fitting amount costs at most 1/(4(n+1)²)
times the total mass. There is no coefficient cutoff or tail correction. -/
theorem quadratic_bound (n : ℕ) (hS : 0 < S) (hB : 0 < B) (hu : 0 < u) :
    let T := ∫ k in Ioi (0 : ℝ), density S B k * Real.exp (-k * (2 * u))
    let error := T - FrozenBand.frozen S B (cuts (n := n) u) u (2 * u)
    0 < error ∧ error ≤ (∫ k in Ioi (0 : ℝ), density S B k) / (4 * (n + 1 : ℝ)^2) := by
  dsimp only
  let c := cuts (n := n) u
  let d : ℝ := 1 / (n + 1 : ℝ)
  obtain ⟨hz, hm⟩ := ordered_cuts (n := n) hu
  have hu₂ : 0 < 2 * u := by positivity
  constructor
  · exact sub_pos.mpr ((FrozenBand.direction hS hB hu hu₂ hz hm).1.mpr (by linarith))
  have h₂ := transmission_preserved hS hB hu₂ hz hm
  have ht : (∫ k in Ioi (0 : ℝ), density S B k * Real.exp (-k * (2 * u))) =
      ∑ i, deltaH S B (2 * u) (bin c i) := by
    rw [← h₂.2]
    exact Finset.sum_congr rfl fun i _ => fit hu₂ (h₂.1 i)
  rw [ht, FrozenBand.frozen, ← Finset.sum_sub_distrib]
  apply le_trans (b := ∑ i, deltaG S B (bin c i) * (d^2 / 4))
  · refine Finset.sum_le_sum fun i _ => ?_
    have h := (cell_error hS hB hu hz hm i (transmitted_width hu i)).2
    rw [sub_sub_cancel] at h
    exact h
  · rw [← Finset.sum_mul, mass_total hS hB hz hm]
    apply le_of_eq
    unfold d
    rw [div_pow, one_pow, div_div, mul_one_div, mul_comm ((n + 1 : ℝ)^2) 4]

#print axioms TransmissionGrid.variance_bound
#print axioms TransmissionGrid.cell_error
#print axioms TransmissionGrid.ordered_cuts
#print axioms TransmissionGrid.transmitted_width
#print axioms TransmissionGrid.mass_total
#print axioms TransmissionGrid.quadratic_bound

end TransmissionGrid
