import PhyslibExt.EarthScience.MalkmusBins
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass and transmission of a Malkmus band

Local supplement to MalkmusBins. A scaled square and inversion on the
positive axis reduce normalization to a single Gaussian integral. Exponential
tilting then changes the band parameters and a constant multiplier only.
-/

open Real Set MeasureTheory
open PhyslibExt.EarthScience.Malkmus

namespace MalkmusExact

noncomputable section

variable {S B u : ℝ}

/-! ## A. A Gaussian on the positive axis -/

private def shift (x : ℝ) := x - x⁻¹

private def gaussian (B y : ℝ) := √B * Real.exp (-(π * B / 4) * y ^ 2)

private lemma shift_image : shift '' Ioi (0 : ℝ) = univ := by
  apply eq_univ_of_forall
  intro y
  let a := √(y ^ 2 + 4)
  have ha : a ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ a := Real.sqrt_nonneg _
  let x := (y + a) / 2
  have hx : 0 < x := by
    unfold x
    nlinarith [sq_nonneg (a + y)]
  refine ⟨x, hx, ?_⟩
  rw [shift]
  field_simp
  unfold x
  nlinarith only [ha]

private lemma shift_integral (hB : 0 < B) :
    (∫ x in Ioi (0 : ℝ), (1 + (x ^ 2)⁻¹) * gaussian B (shift x)) = 2 := by
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt shift (1 + (x ^ 2)⁻¹) (Ioi 0) x := by
    rw [← sub_neg_eq_add]
    exact ((hasDerivAt_id' x).sub (hasDerivAt_inv (mem_Ioi.mp hx).ne')).hasDerivWithinAt
  have hm : MonotoneOn shift (Ioi (0 : ℝ)) :=
    fun _ hx _ _ h => sub_le_sub h (inv_anti₀ (mem_Ioi.mp hx) h)
  have hj := integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi hd hm (gaussian B)
  simp only [shift_image, setIntegral_univ, smul_eq_mul] at hj
  rw [← hj]
  unfold gaussian
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul hB.le,
    Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  have hp := Real.pi_pos
  field_simp
  norm_num

private lemma inversion (g : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), (x ^ 2)⁻¹ * g x⁻¹) = ∫ x in Ioi (0 : ℝ), g x := by
  have h := integral_comp_rpow_Ioi g (show (-1 : ℝ) ≠ 0 by norm_num)
  norm_num [smul_eq_mul, Real.rpow_neg_one] at h
  exact h

/-! ## B. The two equal summands in the Jacobian -/

private lemma density_square (hS : 0 < S) (hB : 0 < B) {x : ℝ} (hx : 0 < x) :
    (x ^ 2)⁻¹ * gaussian B (shift x) = 2 * x * (S * density S B (S * x ^ 2)) := by
  have hp : (S * x ^ 2) ^ (3 / 2 : ℝ) = S * x ^ 2 * (√S * x) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul hS.le, Real.sqrt_sq hx.le]
  have he : -(π * B / 4) * shift x ^ 2 =
      π * B / 4 * (2 - S / (S * x ^ 2) - S * x ^ 2 / S) := by
    unfold shift
    field_simp
    ring
  unfold density gaussian
  rw [hp, he, Real.sqrt_mul hB.le]
  have hs := Real.sqrt_pos.mpr hS
  field_simp

private lemma square_integral (hS : 0 < S) (hB : 0 < B) :
    (∫ x in Ioi (0 : ℝ), (x ^ 2)⁻¹ * gaussian B (shift x)) =
      ∫ k in Ioi (0 : ℝ), density S B k := by
  have hscale := integral_comp_mul_left_Ioi' (density S B) 0 hS
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hscale
  have hsq := integral_comp_rpow_Ioi_of_pos (g := fun k => S * density S B (S * k))
    (show (0 : ℝ) < 2 by norm_num)
  norm_num [smul_eq_mul] at hsq
  refine (setIntegral_congr_fun measurableSet_Ioi ?_).trans (hsq.trans hscale)
  exact fun x hx => density_square hS hB (mem_Ioi.mp hx)

private lemma mass_pos (hS : 0 < S) (hB : 0 < B) :
    0 < ∫ k in Ioi (0 : ℝ), density S B k := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] density S B :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hk => (density_pos hS hB hk).le
  have hs : Ioi (0 : ℝ) ⊆ Function.support (density S B) :=
    fun _ hk => (density_pos hS hB hk).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn (integrableOn_density hS hB),
    inter_eq_right.mpr hs, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The public density has total mass one on the entire positive axis. -/
theorem density_mass (hS : 0 < S) (hB : 0 < B) :
    (∫ k in Ioi (0 : ℝ), density S B k) = 1 := by
  let G (x : ℝ) := gaussian B (shift x)
  have hi (x : ℝ) : G x⁻¹ = G x := by
    unfold G gaussian shift
    rw [inv_inv, ← neg_sub x x⁻¹, neg_sq]
  have he := inversion G
  simp only [hi] at he
  have hmass := square_integral hS hB
  change (∫ x in Ioi (0 : ℝ), (x ^ 2)⁻¹ * G x) = _ at hmass
  have hl := hmass.symm ▸ mass_pos hS hB
  have hr := he ▸ hl
  have hleft := Integrable.of_integral_ne_zero hl.ne'
  have hright := Integrable.of_integral_ne_zero hr.ne'
  have hj := shift_integral hB
  simp only [add_mul, one_mul] at hj
  rw [integral_add hright hleft] at hj
  linarith only [hj, he, hmass]

/-! ## C. The Laplace transform by exponential tilting -/

private lemma tilt (hS : 0 < S) (hB : 0 < B) {r : ℝ} (hr : 0 < r)
    (hsq : r ^ 2 = 1 + 4 * S * u / (π * B)) {k : ℝ} (hk : 0 < k) :
    density S B k * Real.exp (-k * u) =
      Real.exp (π * B / 2 * (1 - r)) * density (S / r) (B * r) k := by
  have hp := Real.pi_pos
  have he : π * B / 4 * (2 - S / k - k / S) + -k * u =
      π * B / 2 * (1 - r) + π * (B * r) / 4 * (2 - S / r / k - k / (S / r)) := by
    have hu : u = π * B * (r ^ 2 - 1) / (4 * S) := by
      rw [hsq]
      field_simp
      ring
    rw [hu]
    field_simp
    ring
  unfold density
  rw [show B * r * (S / r) = B * S by field_simp, mul_assoc, ← Real.exp_add, he,
    Real.exp_add]
  ring

/-- Full exponential transform on the open domain of the positive tilt parameter. -/
theorem transmission_of_pos (hS : 0 < S) (hB : 0 < B)
    (hd : 0 < 1 + 4 * S * u / (π * B)) :
    (∫ k in Ioi (0 : ℝ), density S B k * Real.exp (-k * u)) =
      Real.exp (π * B / 2 * (1 - √(1 + 4 * S * u / (π * B)))) := by
  let r := √(1 + 4 * S * u / (π * B))
  have hr : 0 < r := Real.sqrt_pos.mpr hd
  have hsq : r ^ 2 = 1 + 4 * S * u / (π * B) := Real.sq_sqrt hd.le
  calc
    _ = ∫ k in Ioi (0 : ℝ), Real.exp (π * B / 2 * (1 - r)) *
          density (S / r) (B * r) k :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ hk => tilt hS hB hr hsq hk)
    _ = _ := by
      rw [integral_const_mul, density_mass (div_pos hS hr) (mul_pos hB hr), mul_one]

/-- Exact transmission at every nonnegative absorber amount, including zero. -/
theorem transmission (hS : 0 < S) (hB : 0 < B) (hu : 0 ≤ u) :
    (∫ k in Ioi (0 : ℝ), density S B k * Real.exp (-k * u)) =
      Real.exp (π * B / 2 * (1 - √(1 + 4 * S * u / (π * B)))) :=
  transmission_of_pos hS hB (by positivity)

/-- The fitted sum is the closed band transmission for every admissible partition. -/
theorem fitted_sum {n : ℕ} {b : Fin (n + 1) → ℝ} (hS : 0 < S) (hB : 0 < B)
    (hu : 0 < u) (hb : b 0 = 0) (hmono : StrictMono b) :
    (∑ i, deltaG S B (bin b i) * Real.exp (-meanCoefficient S B u (bin b i) * u)) =
      Real.exp (π * B / 2 * (1 - √(1 + 4 * S * u / (π * B)))) :=
  (transmission_preserved hS hB hu hb hmono).2.trans (transmission hS hB hu.le)

end
end MalkmusExact

#print axioms MalkmusExact.density_mass
#print axioms MalkmusExact.transmission_of_pos
#print axioms MalkmusExact.transmission
#print axioms MalkmusExact.fitted_sum
