import PhyslibExt.EarthScience.Theis.Drawdown
import PhyslibExt.EarthScience.Theis.Series
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservation and storage quantiles for the ideal Theis solution

We integrate the radial density on annuli before taking the inner radius
to zero. The resulting normalized disk fraction is strictly increasing
and strictly concave in the similarity variable, including its continuous
extension at zero. Quantiles refer to storage released inside a disk.
-/

open Filter Set Topology MeasureTheory PhyslibExt.EarthScience.Theis

noncomputable section
namespace TheisStorage

/-- Fraction of total released storage inside a disk of similarity coordinate u. -/
def fraction (u : ℝ) : ℝ := 1 - Real.exp (-u) + u * wellFunction u

/-- Cumulative volume-equivalent deficit in the disk at time t. -/
def deficit (Q S T R t : ℝ) : ℝ := Q * t * fraction (theisVariable S T R t)

/-- Volume-equivalent deficit per unit radius, integrated around the circle. -/
def radialDensity (Q S T t r : ℝ) : ℝ :=
  2 * Real.pi * S * r * theisDrawdown Q S T r t

/-- Differentiating the disk fraction cancels both exponential terms. -/
theorem fraction_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt fraction (wellFunction u) u := by
  have hi := hasDerivAt_id' u
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * -1) u := hi.neg.exp
  refine (((hasDerivAt_const u (1 : ℝ)).sub he).add
    (hi.mul (hasDerivAt_wellFunction hu))).congr_deriv ?_
  field_simp
  ring

/-- The singular well function admits a vanishing integrated storage limit at the center. -/
theorem fraction_zero : Tendsto fraction (𝓝[>] 0) (𝓝 0) := by
  let b := fun u : ℝ => 1 - Real.exp (-u) - u * Real.eulerMascheroniConstant - u * Real.log u
  have hb : Continuous b := by
    have h₁ : Continuous (fun u : ℝ => 1 - Real.exp (-u)) :=
      continuous_const.sub (Real.continuous_exp.comp continuous_neg)
    have h₂ : Continuous (fun u : ℝ => u * Real.eulerMascheroniConstant) :=
      continuous_id'.mul continuous_const
    exact (h₁.sub h₂).sub Real.continuous_mul_log
  have hb0 : b 0 = 0 := by simp [b]
  have hb' : Continuous (fun u => b u + u * u) := hb.add (continuous_id'.mul continuous_id')
  have hlo : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    simpa only [hb0] using (hb.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hhi : Tendsto (fun u => b u + u * u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [hb0, zero_mul, add_zero] using (hb'.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine hlo.squeeze' hhi ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    change 0 < u at hu
    dsimp [fraction, b]
    linarith [mul_pos hu (wellFunction_log_error hu).1]
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    change 0 < u at hu
    dsimp [fraction, b]
    linarith [mul_lt_mul_of_pos_left (wellFunction_log_error hu).2 hu]

/-- The fraction tends to one as the dimensionless area tends to infinity. -/
theorem fraction_infty : Tendsto fraction atTop (𝓝 1) := by
  have hz : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hw : Tendsto (fun u : ℝ => u * wellFunction u) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      refine mul_nonneg hu.le (integral_nonneg_of_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact div_nonneg (Real.exp_pos _).le (hu.trans hy).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      unfold wellFunction
      rw [← integral_const_mul, ← integral_exp_neg_Ioi u]
      refine integral_mono_of_nonneg ?_ (integrableOn_exp_neg_Ioi u) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact mul_nonneg hu.le (div_nonneg (Real.exp_pos _).le (hu.trans hy).le)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        change u * (Real.exp (-y) / y) ≤ Real.exp (-y)
        rw [← mul_div_assoc, div_le_iff₀ (hu.trans hy), mul_comm u]
        exact mul_le_mul_of_nonneg_left hy.le (Real.exp_pos _).le
  have hf := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).add hw
  rw [sub_zero, add_zero] at hf
  exact hf

variable {Q S T R t : ℝ}

private lemma positive (hS : 0 < S) (hT : 0 < T) (hR : 0 < R) (ht : 0 < t) :
    0 < theisVariable S T R t := by
  unfold theisVariable
  positivity

private lemma arg_radial (S T R t : ℝ) :
    HasDerivAt (fun r => theisVariable S T r t) (2 * R * S / (4 * T * t)) R := by
  simpa [theisVariable] using ((hasDerivAt_pow 2 R).mul_const S).div_const (4 * T * t)

/-- At a positive radius the derivative of the deficit is the radial density. -/
theorem radial (Q : ℝ) (hS : 0 < S) (hT : 0 < T) (hR : 0 < R) (ht : 0 < t) :
    HasDerivAt (fun r => deficit Q S T r t) (radialDensity Q S T t R) R := by
  have hd := (fraction_deriv (positive hS hT hR ht)).comp R (arg_radial S T R t)
  refine (hd.const_mul (Q * t)).congr_deriv ?_
  unfold radialDensity theisDrawdown
  have hπ := Real.pi_pos
  field_simp

/-- Shrinking disks contain vanishing deficit. -/
theorem center (Q : ℝ) (hS : 0 < S) (hT : 0 < T) (ht : 0 < t) :
    Tendsto (fun r => deficit Q S T r t) (𝓝[>] 0) (𝓝 0) := by
  have hu : Tendsto (fun r => theisVariable S T r t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall
      fun _ hr => positive hS hT hr ht⟩
    have hc : Continuous (fun r => theisVariable S T r t) := by
      unfold theisVariable
      fun_prop (disch := positivity)
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [theisVariable] using hc.tendsto 0
  have hl := (fraction_zero.comp hu).const_mul (Q * t)
  rw [mul_zero] at hl
  exact hl

/-- The full spatial limit accounts for all volume withdrawn up to time t. -/
theorem total (Q : ℝ) (hS : 0 < S) (hT : 0 < T) (ht : 0 < t) :
    Tendsto (fun r => deficit Q S T r t) atTop (𝓝 (Q * t)) := by
  have hu : Tendsto (fun r => theisVariable S T r t) atTop atTop :=
    ((tendsto_pow_atTop (α := ℝ) (show (2 : ℕ) ≠ 0 by decide)).atTop_mul_const hS).atTop_div_const
      (show 0 < 4 * T * t by positivity)
  have hl := (fraction_infty.comp hu).const_mul (Q * t)
  rw [mul_one] at hl
  exact hl

/-- The integral approaches the proposed volume as the excluded inner radius tends to zero. -/
theorem disk (Q : ℝ) (hS : 0 < S) (hT : 0 < T) (hR : 0 < R) (ht : 0 < t) :
    Tendsto (fun a => ∫ r in a..R, radialDensity Q S T t r)
      (𝓝[>] 0) (𝓝 (deficit Q S T R t)) := by
  have hl := (tendsto_const_nhds (x := deficit Q S T R t)).sub (center Q hS hT ht)
  rw [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with a ha haR
  change 0 < a at ha
  change a < R at haR
  have hr : ∀ r ∈ uIcc a R, 0 < r := by
    rw [uIcc_of_le haR.le]
    exact fun _ h => lt_of_lt_of_le ha h.1
  have hc : ContinuousOn (radialDensity Q S T t) (uIcc a R) := by
    intro r h
    have hw := (hasDerivAt_wellFunction (positive hS hT (hr r h) ht)).comp r
      (arg_radial S T r t)
    have hz : ContinuousAt (fun x : ℝ => 2 * Real.pi * S * x) r :=
      continuousAt_const.mul (continuousAt_id' r)
    have hk : ContinuousAt (fun _ : ℝ => Q / (4 * Real.pi * T)) r := continuousAt_const
    exact (hz.mul (hk.mul hw.continuousAt)).continuousWithinAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r h => radial Q hS hT (hr r h) ht) (hc.intervalIntegrable)).symm

/-- Volume depletion per time equals withdrawal plus the signed outward Darcy discharge. -/
theorem budget (Q : ℝ) (hS : 0 < S) (hT : 0 < T) (hR : 0 < R) (ht : 0 < t) :
    HasDerivAt (deficit Q S T R)
      (Q + 2 * Real.pi * T * R * radialDeriv (theisDrawdown Q S T) R t) t := by
  rw [radial_flux Q hT hS hR ht]
  have hd : HasDerivAt (fun τ => 4 * T * τ) (4 * T) t := by
    simpa using (hasDerivAt_id' t).const_mul (4 * T)
  have hu : HasDerivAt (theisVariable S T R) (-theisVariable S T R t / t) t := by
    refine ((hasDerivAt_const t (R ^ 2 * S)).fun_div hd (by dsimp; positivity)).congr_deriv ?_
    unfold theisVariable
    field_simp
    ring
  have hf := (fraction_deriv (positive hS hT hR ht)).comp t hu
  refine (((hasDerivAt_id' t).const_mul Q).mul hf).congr_deriv ?_
  simp only [Function.comp_apply, fraction]
  field_simp
  ring


/-! ### Strict shape on the extended nonnegative axis -/

variable {u p q : ℝ}

private lemma well_nonneg (hu : 0 < u) : 0 ≤ wellFunction u := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact div_nonneg (Real.exp_pos _).le (hu.trans hy).le

/-- The well function has strictly negative derivative throughout its physical domain. -/
theorem well_decreasing : StrictAntiOn wellFunction (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun _ hu => (hasDerivAt_wellFunction hu).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(hasDerivAt_wellFunction hx).deriv]
    exact neg_lt_zero.mpr (div_pos (Real.exp_pos _) hx)

/-- The well function is positive at each finite, positive argument. -/
theorem well_pos (hu : 0 < u) : 0 < wellFunction u := by
  have h : u < u+1 := by linarith
  exact (well_nonneg (hu.trans h)).trans_lt (well_decreasing hu (hu.trans h) h)

/-- The value of the integrated fraction at zero agrees with its right limit. -/
theorem fraction_at_zero : fraction 0 = 0 := by simp [fraction]

/-- Continuity includes zero even though the pointwise drawdown diverges there. -/
theorem fraction_continuous : ContinuousOn fraction (Ici 0) := by
  intro x hx
  rcases (mem_Ici.mp hx).eq_or_lt with h | h
  · subst x
    apply continuousWithinAt_Ioi_iff_Ici.mp
    unfold ContinuousWithinAt
    rw [fraction_at_zero]
    exact fraction_zero
  · exact (fraction_deriv h).continuousAt.continuousWithinAt

/-- Larger similarity coordinates collect strictly more storage. -/
theorem fraction_strictMono : StrictMonoOn fraction (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) fraction_continuous
  rw [interior_Ici]
  intro x hx
  rw [(fraction_deriv hx).deriv]
  exact well_pos hx

/-- Diminishing gains in the similarity coordinate, equivalently in squared radius. -/
theorem fraction_strictConcave : StrictConcaveOn ℝ (Ici 0) fraction := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _) fraction_continuous
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(fraction_deriv hx).deriv, (fraction_deriv hy).deriv]
  exact well_decreasing hx hy hxy

/-- Every positive, finite disk contains a strict fraction of the total. -/
theorem fraction_bounds (hu : 0 < u) : 0 < fraction u ∧ fraction u < 1 := by
  have h : u < u+1 := by linarith
  have hb : fraction (u+1) ≤ 1 := by
    apply ge_of_tendsto fraction_infty
    filter_upwards [eventually_gt_atTop (u+1)] with x hx
    exact (fraction_strictMono (hu.trans h).le ((hu.trans h).trans hx).le hx).le
  exact ⟨fraction_at_zero.symm.trans_lt
      (fraction_strictMono (mem_Ici.mpr le_rfl) hu.le hu),
    (fraction_strictMono hu.le (hu.trans h).le h).trans_le hb⟩

/-- Exponential upper bound on the discarded tail integral, used to certify
a finite cutoff when evaluating the fraction. -/
theorem well_upper (hu : 0 < u) : wellFunction u < Real.exp (-u)/u := by
  have h := (fraction_bounds hu).2
  unfold fraction at h
  rw [lt_div_iff₀ hu]
  linarith only [h]

/-- The image of positive similarity coordinates is exactly the open unit interval. -/
theorem fraction_range : fraction '' Ioi 0 = Ioo 0 1 := by
  apply subset_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact fraction_bounds hx
  · exact isPreconnected_Ioi.intermediate_value_Ioo (l₁ := 𝓝[>] (0:ℝ)) (l₂ := atTop)
      inf_le_right
      (le_principal_iff.mpr (eventually_gt_atTop (0 : ℝ)))
      (fraction_continuous.mono Ioi_subset_Ici_self) fraction_zero fraction_infty

/-- Each prescribed interior fraction has exactly one positive similarity coordinate. -/
theorem unique_quantile (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃! u : ℝ, 0 < u ∧ fraction u = p := by
  obtain ⟨x,hx,he⟩ := show p ∈ fraction '' Ioi 0 by rw [fraction_range]; exact hp
  refine ⟨x,⟨hx,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  exact fraction_strictMono.injOn hy.le (mem_Ioi.mp hx).le (hy'.trans he.symm)

/-! ### Conservation as an integral over the full positive radial axis -/

/-- The dimensionless storage density has total integral one. -/
theorem normalized_integral :
    IntegrableOn wellFunction (Ioi 0) ∧ (∫ u in Ioi (0 : ℝ), wellFunction u) = 1 := by
  have hc := fraction_continuous 0 (mem_Ici.mpr (le_refl (0:ℝ)))
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt fraction (wellFunction x) x :=
    fun _ h => fraction_deriv h
  have hn : ∀ x ∈ Ioi (0:ℝ), 0 ≤ wellFunction x := fun _ h => well_nonneg h
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn fraction_infty, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn fraction_infty, fraction_at_zero, sub_zero]

private lemma deficit_zero (Q S T t : ℝ) : deficit Q S T 0 t = 0 := by
  simp [deficit, theisVariable, fraction_at_zero]

/-- The density on every exterior annulus is integrable, including when the
excluded inner radius is zero. Its integral is the complementary volume. -/
theorem exterior (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (ht : 0 < t) (hR : 0 ≤ R) :
    IntegrableOn (radialDensity Q S T t) (Ioi R) ∧
    (∫ r in Ioi R, radialDensity Q S T t r) = Q*t - deficit Q S T R t := by
  have hc : ContinuousWithinAt (fun r => deficit Q S T r t) (Ici R) R := by
    rcases hR.eq_or_lt with h | h
    · subst R
      apply continuousWithinAt_Ioi_iff_Ici.mp
      unfold ContinuousWithinAt
      dsimp only
      rw [deficit_zero]
      exact center Q hS hT ht
    · exact (radial Q hS hT h ht).continuousAt.continuousWithinAt
  have hd : ∀ r ∈ Ioi R, HasDerivAt (fun x => deficit Q S T x t) (radialDensity Q S T t r) r :=
    fun _ hr => radial Q hS hT (hR.trans_lt hr) ht
  have hn : ∀ r ∈ Ioi R, 0 ≤ radialDensity Q S T t r := by
    intro r hr
    have hp := hR.trans_lt (mem_Ioi.mp hr)
    have hw := well_pos (positive hS hT hp ht)
    unfold radialDensity theisDrawdown
    positivity
  have hl := total Q hS hT ht
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn hl,
    integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn hl⟩

/-- The integral over all positive radii exactly equals withdrawal. -/
theorem total_integral (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (ht : 0 < t) :
    (∫ r in Ioi (0 : ℝ), radialDensity Q S T t r) = Q*t := by
  rw [(exterior hQ hS hT ht le_rfl).2,deficit_zero,sub_zero]

/-- The ordinary integral on the punctured disk agrees with the inner-radius limit. -/
theorem disk_integral (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (ht : 0 < t) (hR : 0 ≤ R) :
    (∫ r in Ioc (0 : ℝ) R, radialDensity Q S T t r) = deficit Q S T R t := by
  have hr := exterior hQ hS hT ht hR
  have he := intervalIntegral.integral_Ioi_sub_Ioi' (exterior hQ hS hT ht le_rfl).1 hr.1
  rw [intervalIntegral.integral_of_le hR, total_integral hQ hS hT ht, hr.2, sub_sub_cancel] at he
  exact he.symm

/-! ### Similarity quantiles and their physical radii -/

/-- The unique dimensionless location of the target storage fraction. -/
def quantile (hp : p ∈ Ioo (0 : ℝ) 1) : ℝ := (unique_quantile hp).exists.choose

/-- The quantile lies strictly inside the physical coordinate domain. -/
theorem quantile_spec (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < quantile hp ∧ fraction (quantile hp) = p :=
  (unique_quantile hp).exists.choose_spec

/-- An enclosure for a quantile follows from strict inequalities on its two test values. -/
theorem quantile_bracket {a b : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : fraction a < p) (hu : p < fraction b) : a < quantile hp ∧ quantile hp < b := by
  obtain ⟨hx,he⟩ := quantile_spec hp
  exact ⟨(fraction_strictMono.lt_iff_lt ha hx.le).mp (hl.trans_eq he.symm),
    (fraction_strictMono.lt_iff_lt hx.le hb).mp (he.trans_lt hu)⟩

/-- Larger target fractions require strictly larger similarity coordinates. -/
theorem quantile_lt_iff (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    quantile hp < quantile hq ↔ p < q := by
  obtain ⟨hx,he⟩ := quantile_spec hp
  obtain ⟨hy,hf⟩ := quantile_spec hq
  exact ((fraction_strictMono.lt_iff_lt hx.le hy.le).symm.trans (by rw [he,hf]))

/-- Physical radius containing a prescribed fraction of total storage release. -/
def radius (S T t : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : ℝ :=
  Real.sqrt (4*T*t*quantile hp/S)

/-- The dimensionless radius coefficient is independent of pumping rate and time. -/
theorem radius_scale (hS : 0 < S) (hT : 0 < T) (ht : 0 < t) (hp : p ∈ Ioo (0 : ℝ) 1) :
    radius S T t hp = 2 * Real.sqrt (quantile hp) * Real.sqrt (T*t/S) := by
  have hs := div_pos (mul_pos hT ht) hS
  rw [radius, show 4*T*t*quantile hp/S = 4*quantile hp*(T*t/S) by ring,
    Real.sqrt_mul' _ hs.le, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- For positive withdrawal the disk deficit grows strictly with physical radius. -/
theorem deficit_strictMono (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (ht : 0 < t) :
    StrictMonoOn (fun r => deficit Q S T r t) (Ici 0) := by
  intro x hx y hy hxy
  have hx' := mem_Ici.mp hx
  have hs : x^2 < y^2 := by
    linarith only [mul_pos (sub_pos.mpr hxy) (show 0 < y+x by linarith only [hx',hxy])]
  have hu : theisVariable S T x t < theisVariable S T y t :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hs hS) (by positivity)
  have ha : 0 ≤ theisVariable S T x t := by unfold theisVariable; positivity
  exact mul_lt_mul_of_pos_left (fraction_strictMono ha (ha.trans hu.le) hu) (mul_pos hQ ht)

/-- At the explicit radius the disk contains the chosen fraction of withdrawal. -/
theorem radius_spec (Q : ℝ) (hS : 0 < S) (hT : 0 < T) (ht : 0 < t)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < radius S T t hp ∧ deficit Q S T (radius S T t hp) t = Q*t*p := by
  obtain ⟨hu,he⟩ := quantile_spec hp
  have ha : theisVariable S T (radius S T t hp) t = quantile hp := by
    unfold radius theisVariable
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  exact ⟨by unfold radius; positivity, by rw [deficit, ha, he]⟩

/-- The positive physical quantile radius is unique, with the integrand evaluated
only at positive radii. -/
theorem unique_radius (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (ht : 0 < t)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃! R : ℝ, 0 < R ∧ (∫ r in Ioc (0 : ℝ) R, radialDensity Q S T t r) = Q*t*p := by
  obtain ⟨hr,he⟩ := radius_spec Q hS hT ht hp
  refine ⟨radius S T t hp, ⟨hr, (disk_integral hQ hS hT ht hr.le).trans he⟩, ?_⟩
  rintro x ⟨hx,h⟩
  rw [disk_integral hQ hS hT ht hx.le] at h
  exact (deficit_strictMono hQ hS hT ht).injOn hx.le hr.le (h.trans he.symm)

/-- At a quantile radius the interior and exterior integrals partition withdrawal
in the prescribed proportions. -/
theorem radius_shares (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (ht : 0 < t)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫ r in Ioc (0 : ℝ) (radius S T t hp), radialDensity Q S T t r) = Q*t*p ∧
    (∫ r in Ioi (radius S T t hp), radialDensity Q S T t r) = Q*t*(1-p) := by
  obtain ⟨hr,he⟩ := radius_spec Q hS hT ht hp
  refine ⟨(disk_integral hQ hS hT ht hr.le).trans he, ?_⟩
  rw [(exterior hQ hS hT ht hr.le).2,he,mul_sub,mul_one]

/-- A smaller disk contains less than the target fraction, and conversely. -/
theorem radius_threshold (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (ht : 0 < t)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hR : 0 ≤ R) :
    (∫ r in Ioc (0 : ℝ) R, radialDensity Q S T t r) < Q*t*p ↔ R < radius S T t hp := by
  obtain ⟨hr,he⟩ := radius_spec Q hS hT ht hp
  rw [disk_integral hQ hS hT ht hR, ← he]
  exact (deficit_strictMono hQ hS hT ht).lt_iff_lt hR hr.le

end TheisStorage
end

#print axioms TheisStorage.fraction_deriv
#print axioms TheisStorage.fraction_zero
#print axioms TheisStorage.fraction_infty
#print axioms TheisStorage.radial
#print axioms TheisStorage.center
#print axioms TheisStorage.total
#print axioms TheisStorage.disk
#print axioms TheisStorage.budget
#print axioms TheisStorage.well_decreasing
#print axioms TheisStorage.well_pos
#print axioms TheisStorage.fraction_at_zero
#print axioms TheisStorage.fraction_continuous
#print axioms TheisStorage.fraction_strictMono
#print axioms TheisStorage.fraction_strictConcave
#print axioms TheisStorage.fraction_bounds
#print axioms TheisStorage.well_upper
#print axioms TheisStorage.fraction_range
#print axioms TheisStorage.unique_quantile
#print axioms TheisStorage.normalized_integral
#print axioms TheisStorage.exterior
#print axioms TheisStorage.total_integral
#print axioms TheisStorage.disk_integral
#print axioms TheisStorage.quantile_spec
#print axioms TheisStorage.quantile_bracket
#print axioms TheisStorage.quantile_lt_iff
#print axioms TheisStorage.radius_scale
#print axioms TheisStorage.deficit_strictMono
#print axioms TheisStorage.radius_spec
#print axioms TheisStorage.unique_radius
#print axioms TheisStorage.radius_shares
#print axioms TheisStorage.radius_threshold
