import PhyslibExt.EarthScience.SphericalThermal
import PhyslibExt.EarthScience.ThermalSpeed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing thermal speeds under explicit inertia conventions

The two submitted models have different inertia factors. The dimensionless attenuation
compares like inertia conventions. The last theorem restores the factor for the two PRs.
-/

namespace ThermalLimit

open Real Filter Topology EarthScience PhyslibExt.EarthScience.ThermalSpeed

/-- Speed relative to the matched-inertia uniform similarity law.
The continuous extension at zero does not prescribe either dimensional speed there. -/
noncomputable def attenuation (τ : ℝ) : ℝ := cos (τ / 2) / √(sinc (τ / 2))

/-- The ascent is strictly slower than the matched uniform reference in the interior. -/
theorem attenuation_range {τ : ℝ} (ht : τ ∈ Set.Ioo (0 : ℝ) π) :
    0 < attenuation τ ∧ attenuation τ < 1 := by
  have hp : 0 < τ / 2 := half_pos ht.1
  have hπ : τ / 2 < π / 2 := by linarith only [ht.2]
  have hc : 0 < cos (τ / 2) := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hp, hπ⟩
  have hc₁ : cos (τ / 2) < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hπ.le hp
  have hs : cos (τ / 2) ≤ sinc (τ / 2) := cos_le_sinc (by rwa [abs_of_pos hp])
  have hr := sqrt_pos.mpr (hc.trans_le hs)
  refine ⟨div_pos hc hr, ?_⟩
  rw [attenuation, div_lt_one hr, lt_sqrt hc.le]
  exact lt_of_lt_of_le (by simpa only [sq, mul_one] using mul_lt_mul_of_pos_left hc₁ hc) hs

/-- The matched ratio tends to one at launch and zero at the first turning point. -/
theorem attenuation_limits :
    Tendsto attenuation (𝓝[>] 0) (𝓝 1) ∧ Tendsto attenuation (𝓝[<] π) (𝓝 0) := by
  have hc (s : ℝ) (hs : 0 < sinc (s / 2)) : ContinuousAt attenuation s := by
    have h : Continuous (fun t : ℝ => t / 2) := continuous_id.div_const _
    exact (continuous_cos.comp h).continuousAt.div
      (continuous_sinc.comp h).sqrt.continuousAt (sqrt_pos.mpr hs).ne'
  have hsπ : 0 < sinc (π / 2) :=
    sinc_pos (by rw [abs_of_pos pi_div_two_pos]; exact half_lt_self pi_pos)
  have h₀ : Tendsto attenuation (𝓝 0) (𝓝 1) := by
    simpa [attenuation] using (hc 0 (by simp)).tendsto
  have hπ : Tendsto attenuation (𝓝 π) (𝓝 0) := by
    simpa [attenuation] using (hc π hsπ).tendsto
  exact ⟨h₀.mono_left nhdsWithin_le_nhds, hπ.mono_left nhdsWithin_le_nhds⟩

private lemma fourth_root {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  simpa [one_div] using Real.rpow_inv_natCast_pow hx (by decide : (4 : ℕ) ≠ 0)

private lemma half_angle {τ : ℝ} (ht : τ ∈ Set.Ioo (0 : ℝ) π) :
    τ ^ 2 * sin τ ^ 4 = 8 * attenuation τ ^ 4 * (1 - cos τ) ^ 3 := by
  let u := τ / 2
  have hu : 0 < u := half_pos ht.1
  have hs : 0 < sin u := sin_pos_of_pos_of_lt_pi hu ((half_lt_self ht.1).trans ht.2)
  have ht' : 2 * u = τ := mul_div_cancel₀ _ two_ne_zero
  have hd : sin τ = 2 * sin u * cos u := by rw [← ht', sin_two_mul]
  have he : 1 - cos τ = 2 * sin u ^ 2 := by
    rw [← ht', cos_two_mul]
    linarith only [sin_sq_add_cos_sq u]
  have hr : (√(sinc u)) ^ 4 = (sin u / u) ^ 2 := by
    rw [sinc_of_ne_zero hu.ne', show 4 = 2 * 2 by rfl, pow_mul,
      sq_sqrt (div_nonneg hs.le hu.le)]
  change τ ^ 2 * sin τ ^ 4 = 8 * (cos u / √(sinc u)) ^ 4 * (1 - cos τ) ^ 3
  rw [hd, he, div_pow, hr, div_pow, div_div_eq_mul_div]
  conv_rhs => rw [← mul_div_assoc, div_mul_eq_mul_div]
  rw [eq_div_iff (pow_ne_zero 2 hs.ne'), ← ht']
  ring

/-- Differentiate the submitted height law only at interior points. The fourth-power
form compares the dimensionless speed to its positive leading singular coefficient. -/
theorem ascent_law
    {v m f z : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc 0 π)) (hm : ContinuousOn m (Set.Icc 0 π))
    (hf : ContinuousOn f (Set.Icc 0 π)) (hz : ContinuousOn z (Set.Icc 0 π))
    (hdv : DifferentiableOn ℝ v (Set.Ioo 0 π))
    (hp : ∀ t ∈ Set.Ioo (0 : ℝ) π, 0 < v t)
    (hv₀ : v 0 = 0) (hm₀ : m 0 = 0) (hf₀ : f 0 = 1) (hz₀ : z 0 = 0)
    (hdV : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt (fun s => v s ^ (4 / 3 : ℝ)) (m t) t)
    (hdm : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt m (f t) t)
    (hdf : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt f (-m t) t)
    (hdz : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt z (m t / v t) t)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) π) :
    0 < m τ / v τ ∧ τ ^ 2 * (m τ / v τ) ^ 4 = 8 * attenuation τ ^ 4 := by
  have ht : τ ∈ Set.Icc (0 : ℝ) π := ⟨hτ.1.le, hτ.2.le⟩
  have hmτ := (sphericalThermal_momentum_buoyancy hm hf hm₀ hf₀ hdm hdf ht).1
  refine ⟨div_pos (by rw [hmτ]; exact sin_pos_of_mem_Ioo hτ) (hp τ hτ), ?_⟩
  have hpow (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) π) : (z s / 4) ^ 4 = 1 - cos s := by
    rw [sphericalThermal_height hv hm hf hz hdv hp hv₀ hm₀ hf₀ hz₀ hdV hdm hdf hdz hs,
      mul_div_cancel_left₀ _ (by norm_num), fourth_root (sub_nonneg.mpr (cos_le_one s))]
  have hd : HasDerivAt (fun s => (z s / 4) ^ 4) ((z τ / 4) ^ 3 * (m τ / v τ)) τ := by
    refine (((hdz τ hτ).div_const 4).pow 4).congr_deriv ?_
    norm_num
    ring
  have he : HasDerivAt (fun s => (z s / 4) ^ 4) (sin τ) τ := by
    have hs : HasDerivAt (fun t => 1 - cos t) (sin τ) τ := by
      simpa using (hasDerivAt_cos τ).const_sub 1
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with u hu using hpow u ⟨hu.1.le, hu.2.le⟩
  have hc : 0 < 1 - cos τ := by
    apply sub_pos.mpr
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hτ.2.le hτ.1
  apply mul_right_cancel₀ (pow_ne_zero 3 hc.ne')
  calc
    _ = τ ^ 2 * ((z τ / 4) ^ 3 * (m τ / v τ)) ^ 4 := by rw [← hpow τ ht]; ring
    _ = _ := by rw [hd.unique he]; exact half_angle hτ

/-- The uniform model keeps both virtual-origin limits and the extra half mass. -/
theorem uniform_law {μ a B : ℝ} {R V w : ℝ → ℝ} {t : ℝ}
    (hm : 0 < μ) (ha : 0 < a) (hB : 0 < B)
    (hR : ∀ s : ℝ, 0 < s → 0 < R s) (hw : ∀ s : ℝ, 0 < s → 0 < w s)
    (hV : ∀ s : ℝ, 0 < s → V s = μ * R s ^ 3)
    (hdV : ∀ s : ℝ, 0 < s → HasDerivAt V (a * R s ^ 2 * w s) s)
    (hdQ : ∀ s : ℝ, 0 < s → HasDerivAt (fun u => (3 / 2 : ℝ) * (V u * w u)) B s)
    (hV₀ : Tendsto V (𝓝[>] 0) (𝓝 0))
    (hQ₀ : Tendsto (fun s => V s * w s) (𝓝[>] 0) (𝓝 0)) (ht : 0 < t) :
    0 < w t ∧ 4 * a ^ 3 * t ^ 2 * w t ^ 4 = 9 * μ ^ 2 * B := by
  have ht4 : √t ^ 4 = t ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt ht.le]
  refine ⟨hw t ht, ?_⟩
  rw [thermal_speed hm ha hB hR hw hV hdV hdQ hV₀ hQ₀ ht, mul_pow, div_pow,
    fourth_root (by positivity), fourth_root hB.le, ht4, div_mul_div_comm,
    mul_div_cancel₀ _ (by positivity)]

/-- An explicit finite-time error bound for comparison at the same inertia. -/
theorem attenuation_error {τ : ℝ} (ht : τ ∈ Set.Ioo (0 : ℝ) π) :
    0 < 1 - attenuation τ ∧ 1 - attenuation τ < τ ^ 2 / 8 := by
  have hp : 0 < τ / 2 := half_pos ht.1
  have hu : τ / 2 < π / 2 := by linarith only [ht.2]
  have hc : 0 < cos (τ / 2) := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hp, hu⟩
  have hs := hc.trans_le (cos_le_sinc (by rwa [abs_of_pos hp]))
  have he : cos (τ / 2) ≤ attenuation τ := by
    rw [attenuation, le_div_iff₀ (sqrt_pos.mpr hs)]
    exact mul_le_of_le_one_right hc.le (sqrt_le_one.mpr (sinc_le_one _))
  refine ⟨sub_pos.mpr (attenuation_range ht).2, ?_⟩
  linarith only [he, one_sub_sq_div_two_lt_cos hp.ne']

/-- The initial and terminal limits with the two different inertia factors retained. -/
theorem pr_limits :
    Tendsto (fun τ => (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * attenuation τ) (𝓝[>] 0)
      (𝓝 ((3 / 2 : ℝ) ^ (1 / 4 : ℝ))) ∧
    Tendsto (fun τ => (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * attenuation τ) (𝓝[<] π) (𝓝 0) := by
  constructor
  · simpa only [mul_one] using attenuation_limits.1.const_mul ((3 / 2 : ℝ) ^ (1 / 4 : ℝ))
  · simpa only [mul_zero] using attenuation_limits.2.const_mul ((3 / 2 : ℝ) ^ (1 / 4 : ℝ))

/-- In the no-added-mass model, r is the radius scale and s the physical speed scale.
The two scale relations give precisely the fourth-power condition used below. -/
theorem dimensional_scale {μ a B N r s : ℝ} (ha : 0 < a)
    (hr : 3 * μ ^ 2 * N ^ 2 * r ^ 4 = 4 * a * B) (hs : 4 * a * s = 3 * μ * r * N) :
    64 * a ^ 3 * s ^ 4 = 27 * μ ^ 2 * B * N ^ 2 := by
  apply mul_left_cancel₀ (show 4 * a ≠ 0 by positivity)
  calc
    _ = (4 * a * s) ^ 4 := by ring
    _ = (3 * μ * r * N) ^ 4 := by rw [hs]
    _ = 27 * μ ^ 2 * N ^ 2 * (3 * μ ^ 2 * N ^ 2 * r ^ 4) := by ring
    _ = _ := by rw [hr]; ring

/-- Feed in ascent_law at τ = N t and uniform_law at t. The dimensional speed scale s
comes from the no-added-mass volume and momentum balances with initial total buoyancy B.
At equal shape and entrainment coefficients, the PRs differ by a fourth root of 3/2. -/
theorem pr_ratio {μ a B t N s u w : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) (hτ : N * t ∈ Set.Ioo (0 : ℝ) π)
    (hscale : 64 * a ^ 3 * s ^ 4 = 27 * μ ^ 2 * B * N ^ 2)
    (hstrat : 0 < u ∧ (N * t) ^ 2 * u ^ 4 = 8 * attenuation (N * t) ^ 4)
    (huni : 0 < w ∧ 4 * a ^ 3 * t ^ 2 * w ^ 4 = 9 * μ ^ 2 * B) :
    s * u / w = (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * attenuation (N * t) := by
  have hleft := div_pos (mul_pos hs hstrat.1) huni.1
  have hright : 0 < (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * attenuation (N * t) :=
    mul_pos (by positivity) (attenuation_range hτ).1
  apply (pow_left_inj₀ hleft.le hright.le (by decide : (4 : ℕ) ≠ 0)).mp
  rw [div_pow, mul_pow ((3 / 2 : ℝ) ^ (1 / 4 : ℝ)), fourth_root (by norm_num),
    div_eq_iff (pow_ne_zero 4 huni.1.ne')]
  apply mul_left_cancel₀ (show 64 * a ^ 3 * t ^ 2 ≠ 0 by positivity)
  calc
    _ = (64 * a ^ 3 * s ^ 4) * (t ^ 2 * u ^ 4) := by ring
    _ = 27 * μ ^ 2 * B * ((N * t) ^ 2 * u ^ 4) := by rw [hscale]; ring
    _ = 24 * (4 * a ^ 3 * t ^ 2 * w ^ 4) * attenuation (N * t) ^ 4 := by
      rw [hstrat.2, huni.2]
      ring
    _ = _ := by ring

#print axioms attenuation_range
#print axioms attenuation_limits
#print axioms ascent_law
#print axioms uniform_law
#print axioms attenuation_error
#print axioms pr_limits
#print axioms dimensional_scale
#print axioms pr_ratio

end ThermalLimit
