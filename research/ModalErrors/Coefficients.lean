import PhyslibExt.Elasticity.ParabolicSineCoefficients
import PhyslibExt.ClassicalMechanics.WaveEquation.MidpointPluck
import Profile

/-!
# Common modal weights for two initial configurations

The length-one beam and length-two string use different spatial wavenumbers
at the same mode index. Applying both coefficient theorems fixes the sign
and length factors in the finite reconstructions and their squared norms.
-/

namespace ModeEnergy

open Real Finset ModeProfile
open PhyslibExt.ClassicalMechanics.WaveEquation

noncomputable section

/-- Normalized beam coefficient, with the integral on the physical beam. -/
def beamAmp (n : ℕ) : ℝ :=
  2 * (∫ x in (0 : ℝ)..1, x * (x - 1) / 10 * sin ((n : ℝ) * π * x))

/-- Contribution to the squared norm of the second derivative on [0,1]. -/
def bending (j : ℕ) : ℝ :=
  (2 * wave j) ^ 4 * beamAmp (2 * j + 1) ^ 2 / 2

/-- Contribution to the squared norm of the first derivative on [0,2]. -/
def slope (j : ℕ) : ℝ :=
  wave j ^ 2 * midpointPluckCoeff (2 * j + 1) ^ 2

/-- Both input modules give zero for every positive even mode. -/
theorem even_zero (k : ℕ) (hk : 0 < k) :
    beamAmp (2 * k) = 0 ∧ midpointPluckCoeff (2 * k) = 0 := by
  refine ⟨?_, (midpointPluck_sineCoefficients.2 k hk).1⟩
  have h := BeamModes.sineCoeff_parabolicDeflection ⟨2 * k, by omega⟩
  change beamAmp (2 * k) = if Even (2 * k) then 0 else _ at h
  rw [ite_eq_left (even_two_mul k)] at h
  exact h

/-- The signed beam coefficient at an odd index, in string wavenumber units. -/
theorem beam_odd (j : ℕ) :
    beamAmp (2 * j + 1) = -1 / (10 * wave j ^ 3) := by
  have h := BeamModes.sineCoeff_parabolicDeflection ⟨2 * j + 1, by omega⟩
  change beamAmp (2 * j + 1) = if Even (2 * j + 1) then 0 else
    -4 / (5 * π ^ 3 * ((2 * j + 1 : ℕ) : ℝ) ^ 3) at h
  have ho : Odd (2 * j + 1) := ⟨j, rfl⟩
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho)] at h
  rw [h]
  unfold wave
  push_cast
  have hpos : 0 < 2 * (j : ℝ) + 1 := by positivity
  field_simp
  ring

/-- The midpoint phase fixes the alternating sign of every string coefficient. -/
theorem string_odd (j : ℕ) :
    midpointPluckCoeff (2 * j + 1) = sin (wave j) / (5 * wave j ^ 2) := by
  rw [(midpointPluck_sineCoefficients.1 (2 * j + 1) (by omega)).2]
  unfold wave
  push_cast
  have hpos : 0 < 2 * (j : ℝ) + 1 := by positivity
  field_simp
  ring

/-- Signed relationship between the two measured coefficients. -/
theorem coefficient_ratio (j : ℕ) :
    midpointPluckCoeff (2 * j + 1) =
      -(2 * wave j) * sin (wave j) * beamAmp (2 * j + 1) := by
  rw [beam_odd, string_odd]
  have h := (wave_pos j).ne'
  field_simp
  ring

/-- Reconstruction on the physical intervals with the original coefficients. -/
theorem partial_profiles (m : ℕ) (x t : ℝ) :
    beam m t = (∑ j ∈ range m,
      beamAmp (2 * j + 1) * sin (((2 * j + 1 : ℕ) : ℝ) * π * t)) ∧
    pluck m x = (∑ j ∈ range m,
      midpointPluckCoeff (2 * j + 1) * sin (((2 * j + 1 : ℕ) : ℝ) * π / 2 * x)) := by
  constructor
  · unfold beam
    refine sum_congr rfl fun j _ => ?_
    rw [beam_odd]
    unfold beamTerm wave
    push_cast
    ring_nf
  · unfold pluck
    refine sum_congr rfl fun j _ => ?_
    rw [string_odd]
    unfold pluckTerm wave
    push_cast
    rfl

theorem phase_square (j : ℕ) : sin (wave j) ^ 2 = 1 := by
  simpa only [cos_wave, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    using sin_sq_add_cos_sq (wave j)

/-- Both derivative norms and the midpoint value have the same modal weights
when divided by the corresponding full-profile quantities. -/
theorem common_weights (j : ℕ) :
    25 * bending j = 50 * slope j ∧
    50 * slope j = 10 * pluckTerm j 1 ∧
    10 * pluckTerm j 1 = 2 / (wave j ^ 2) := by
  unfold bending slope pluckTerm
  rw [beam_odd, string_odd, mul_one, div_pow (sin (wave j)), phase_square, div_mul_eq_mul_div, ← sq, phase_square]
  have hw := (wave_pos j).ne'
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- The three normalized truncation deficits coincide for every cutoff. -/
theorem common_deficit (m : ℕ) :
    1 - 25 * (∑ j ∈ range m, bending j) = 10 * residual m ∧
    1 - 50 * (∑ j ∈ range m, slope j) = 10 * residual m := by
  have key (j : ℕ) : 50 * slope j = 10 * (1 / (5 * wave j ^ 2)) := by
    rw [(common_weights j).2.1, (common_weights j).2.2]
    ring
  have ha : 25 * (∑ j ∈ range m, bending j) = 50 * (∑ j ∈ range m, slope j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_congr rfl fun j _ => (common_weights j).1
  have hb : 50 * (∑ j ∈ range m, slope j) =
      10 * (∑ j ∈ range m, 1 / (5 * wave j ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_congr rfl fun j _ => key j
  rw [ha, hb]
  unfold ModeProfile.residual
  constructor <;> ring

end

end ModeEnergy

#print axioms ModeEnergy.even_zero
#print axioms ModeEnergy.beam_odd
#print axioms ModeEnergy.string_odd
#print axioms ModeEnergy.coefficient_ratio
#print axioms ModeEnergy.partial_profiles
#print axioms ModeEnergy.phase_square
#print axioms ModeEnergy.common_weights
#print axioms ModeEnergy.common_deficit
