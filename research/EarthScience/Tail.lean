import Exact

/-!
# A tail bound for the positive Malkmus density

A nonpositive Laplace argument gives an exponential moment. For a cut
at or above the band strength the choice of argument is explicit.
-/

open Real Set MeasureTheory
open PhyslibExt.EarthScience.Malkmus

namespace MalkmusExact

variable {S B R u : ℝ}

/-- An exponential moment bounds the mass above any nonnegative cut. -/
theorem tail_laplace (hS : 0 < S) (hB : 0 < B) (hR : 0 ≤ R)
    (hu : u ≤ 0) (hd : 0 < 1 + 4 * S * u / (π * B)) :
    (∫ k in Ioi R, density S B k) ≤
      Real.exp (π * B / 2 * (1 - √(1 + 4 * S * u / (π * B))) + R * u) := by
  let F (k : ℝ) := density S B k * Real.exp (-k * u)
  have hT : (∫ k in Ioi (0 : ℝ), F k) =
      Real.exp (π * B / 2 * (1 - √(1 + 4 * S * u / (π * B)))) :=
    transmission_of_pos hS hB hd
  have hi : IntegrableOn F (Ioi 0) volume := by
    apply Integrable.of_integral_ne_zero
    rw [hT]
    exact (Real.exp_pos _).ne'
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] F :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hk =>
      (mul_pos (density_pos hS hB hk) (Real.exp_pos _)).le
  have hs : Ioi R ⊆ Ioi 0 := Ioi_subset_Ioi hR
  calc
    _ ≤ ∫ k in Ioi R, F k * Real.exp (R * u) := by
      refine setIntegral_mono_on ((integrableOn_density hS hB).mono_set hs)
        (Integrable.mul_const (hi.mono_set hs) _) measurableSet_Ioi ?_
      intro k hk
      unfold F
      rw [mul_assoc, ← Real.exp_add, ← add_mul]
      apply le_mul_of_one_le_right (density_pos hS hB (hs hk)).le
      exact Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (by linarith only [mem_Ioi.mp hk]) hu)
    _ ≤ (∫ k in Ioi (0 : ℝ), F k) * Real.exp (R * u) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (setIntegral_mono_set hi hn hs.eventuallySubset)
        (Real.exp_pos _).le
    _ = _ := by rw [hT, Real.exp_add]

/-- Above the strength S the optimizing tilt has square root S/R.
At R = S this reduces to the unit mass bound. -/
theorem tail_mass (hS : 0 < S) (hB : 0 < B) (hR : S ≤ R) :
    (∫ k in Ioi R, density S B k) ≤
      Real.exp (-(π * B / 4) * (R / S + S / R - 2)) := by
  have hR0 := hS.trans_le hR
  have hr := div_pos hS hR0
  have hr1 : S / R ≤ 1 := (div_le_iff₀ hR0).mpr (by simpa only [one_mul] using hR)
  let u := π * B * ((S / R) ^ 2 - 1) / (4 * S)
  have hu : u ≤ 0 := by
    have hu' : (S / R) ^ 2 - 1 ≤ 0 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu') (by positivity)
  have hd : 1 + 4 * S * u / (π * B) = (S / R) ^ 2 := by
    have hp := Real.pi_pos
    unfold u
    field_simp
    ring
  have h := tail_laplace hS hB hR0.le hu (by rw [hd]; positivity)
  rw [hd, Real.sqrt_sq hr.le] at h
  have he : π * B / 2 * (1 - S / R) + R * u =
      -(π * B / 4) * (R / S + S / R - 2) := by
    unfold u
    field_simp
    ring
  rwa [he] at h

/-- A simpler exponential bound from twice the band strength onward. -/
theorem tail_decay (hS : 0 < S) (hB : 0 < B) (hR : 2 * S ≤ R) :
    (∫ k in Ioi R, density S B k) ≤ Real.exp (-(π * B * R / (16 * S))) := by
  have hR0 : 0 < R := by linarith
  have hq : R / (4 * S) ≤ R / S + S / R - 2 := by
    field_simp
    nlinarith only [mul_nonneg (show 0 ≤ 3 * R - 2 * S by linarith) (sub_nonneg.mpr hR)]
  refine (tail_mass hS hB (by linarith : S ≤ R)).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ -(π * B / 4) * (R / (4 * S)) :=
      mul_le_mul_of_nonpos_left hq (neg_nonpos.mpr (by positivity))
    _ = _ := by ring

end MalkmusExact

#print axioms MalkmusExact.tail_laplace
#print axioms MalkmusExact.tail_mass
#print axioms MalkmusExact.tail_decay
