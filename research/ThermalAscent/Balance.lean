import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimensional ascent of a thermal with arbitrary launch radius

The volume equation gives the radius derivative away from release. The
fourth power of the radius has a derivative proportional to the momentum.
Its relation to the buoyancy remains meaningful at zero stratification.
Only the four state variables have endpoint data. All balances involving
the speed apply on the open interval.
-/

namespace ThermalBalance

open Real Set Filter Topology

/-- Ascent balances with shape factor `μ`, entrainment `a` and effective
inertia `γ`. The initial radius is `Ri` and the initial integrated buoyancy
is `B`. The fields `R`, `P`, `H`, `Z` and `w` are radius, volume times
speed, integrated buoyancy, rise height and speed. -/
structure Balances (T μ a γ N Ri B : ℝ) (R P H Z w : ℝ → ℝ) : Prop where
  duration : 0 < T
  shape : 0 < μ
  entrainment : 0 < a
  inertia : 0 < γ
  buoyancy : 0 < B
  initial : 0 ≤ Ri
  radius : ContinuousOn R (Icc 0 T)
  momentum : ContinuousOn P (Icc 0 T)
  total : ContinuousOn H (Icc 0 T)
  rise : ContinuousOn Z (Icc 0 T)
  radius_zero : R 0 = Ri
  momentum_zero : P 0 = 0
  total_zero : H 0 = B
  rise_zero : Z 0 = 0
  positive : ∀ t ∈ Ioo (0 : ℝ) T, 0 < R t
  transport : ∀ t ∈ Ioo (0 : ℝ) T, P t = μ * R t ^ 3 * w t
  volume_rate : ∀ t ∈ Ioo (0 : ℝ) T,
    HasDerivAt (fun s => μ * R s ^ 3) (a * R t ^ 2 * w t) t
  momentum_rate : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt P (H t / γ) t
  total_rate : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt H (-(N ^ 2) * P t) t
  rise_rate : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt Z (w t) t

variable {T μ a γ N Ri B t : ℝ} {R P H Z w : ℝ → ℝ}

-- Continuous endpoint values suffice to fix each invariant.
private lemma invariant {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 T))
    (hd : ∀ u ∈ Ioo (0 : ℝ) T, HasDerivAt F 0 u) (ht : t ∈ Icc (0 : ℝ) T) :
    F t = F 0 := by
  rcases ht.1.eq_or_lt with he | hp
  · exact congrArg F he.symm
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hp
    (hc.mono (Icc_subset_Icc_right ht.2))
    (fun u hu => hd u ⟨hu.1, hu.2.trans_le ht.2⟩)
  exact sub_eq_zero.mp (by simpa using ((eq_div_iff (sub_pos.mpr hp).ne').mp hs).symm)

/-- Invert the differential of the cubic volume at positive interior radii. -/
theorem radius_rate (h : Balances T μ a γ N Ri B R P H Z w) (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt R (a * w t / (3 * μ)) t := by
  have hc := h.radius.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hcub : HasDerivAt (fun x : ℝ => μ * x ^ 3) (μ * (3 * R t ^ 2)) (R t) := by
    simpa using (hasDerivAt_pow 3 (R t)).const_mul μ
  have hμ := h.shape
  have hR := h.positive t ht
  have hd := HasDerivAt.of_comp_left hc hcub (h.volume_rate t ht)
    (by positivity) EventuallyEq.rfl
  refine hd.congr_deriv ?_
  field_simp

/-- Height is proportional to the increase in radius over the whole interval. -/
theorem height (h : Balances T μ a γ N Ri B R P H Z w) (ht : t ∈ Icc (0 : ℝ) T) :
    Z t = 3 * μ / a * (R t - Ri) := by
  let F (u : ℝ) := Z u - 3 * μ / a * R u
  have hc : ContinuousOn F (Icc 0 T) := h.rise.sub (h.radius.const_mul _)
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) T) : HasDerivAt F 0 u := by
    refine ((h.rise_rate u hu).sub ((radius_rate h hu).const_mul (3 * μ / a))).congr_deriv ?_
    have hμ := h.shape
    have ha := h.entrainment
    field_simp
    ring
  have he := invariant hc hd ht
  dsimp [F] at he
  rw [h.rise_zero, h.radius_zero] at he
  rw [mul_sub]
  linarith only [he]

/-- The fourth power of the radius integrates the momentum with a constant multiplier. -/
theorem fourth_rate (h : Balances T μ a γ N Ri B R P H Z w) (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun u => R u ^ 4) (4 * a / (3 * μ ^ 2) * P t) t := by
  refine ((radius_rate h ht).fun_pow 4).congr_deriv ?_
  rw [h.transport t ht]
  have hμ := h.shape
  norm_num
  field_simp

/-- The integrated buoyancy and fourth-power radius increment obey one identity
even for a uniform ambient fluid. -/
theorem conserved (h : Balances T μ a γ N Ri B R P H Z w) (ht : t ∈ Icc (0 : ℝ) T) :
    N ^ 2 * (R t ^ 4 - Ri ^ 4) = 4 * a / (3 * μ ^ 2) * (B - H t) := by
  let C := 4 * a / (3 * μ ^ 2)
  let F (u : ℝ) := N ^ 2 * R u ^ 4 + C * H u
  have hc : ContinuousOn F (Icc 0 T) :=
    ((h.radius.pow 4).const_mul _).add (h.total.const_mul C)
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) T) : HasDerivAt F 0 u := by
    refine (((fourth_rate h hu).const_mul (N ^ 2)).add
      ((h.total_rate u hu).const_mul C)).congr_deriv ?_
    dsimp [C]
    ring
  have he := invariant hc hd ht
  dsimp [F, C] at he
  rw [h.radius_zero, h.total_zero] at he
  linarith only [he]

/-- The oscillator frequency accounts for the effective inertia. -/
noncomputable def frequency (γ N : ℝ) : ℝ := N / √γ

/-- Momentum and integrated buoyancy for positive stratification. -/
theorem oscillator (h : Balances T μ a γ N Ri B R P H Z w) (hN : 0 < N)
    (ht : t ∈ Icc (0 : ℝ) T) :
    P t = B * sin (frequency γ N * t) / (γ * frequency γ N) ∧
    H t = B * cos (frequency γ N * t) := by
  let ω := frequency γ N
  have hγ := h.inertia
  have hp : 0 < ω := div_pos hN (sqrt_pos.mpr hγ)
  have hw : γ * ω ^ 2 = N ^ 2 := by
    unfold ω frequency
    rw [div_pow, sq_sqrt hγ.le, mul_div_cancel₀ _ hγ.ne']
  let X (u : ℝ) := γ * ω * P u - B * sin (ω * u)
  let Y (u : ℝ) := H u - B * cos (ω * u)
  have hx (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) T) : HasDerivAt X (ω * Y u) u := by
    refine (((h.momentum_rate u hu).const_mul (γ * ω)).sub
      ((hasDerivAt_const_mul ω).sin.const_mul B)).congr_deriv ?_
    dsimp [Y]
    field_simp
  have hy (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) T) : HasDerivAt Y (-ω * X u) u := by
    refine ((h.total_rate u hu).sub ((hasDerivAt_const_mul ω).cos.const_mul B)).congr_deriv ?_
    rw [← hw]
    dsimp [X]
    ring
  let E (u : ℝ) := X u ^ 2 + Y u ^ 2
  have hphase : Continuous (fun u => ω * u) := continuous_const.mul continuous_id
  have hX : ContinuousOn X (Icc 0 T) :=
    (h.momentum.const_mul _).sub ((Real.continuous_sin.comp hphase).continuousOn.const_mul _)
  have hY : ContinuousOn Y (Icc 0 T) :=
    h.total.sub ((Real.continuous_cos.comp hphase).continuousOn.const_mul _)
  have hc : ContinuousOn E (Icc 0 T) := (hX.pow 2).add (hY.pow 2)
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) T) : HasDerivAt E 0 u := by
    refine (((hx u hu).fun_pow 2).add ((hy u hu).fun_pow 2)).congr_deriv ?_
    norm_num
    ring
  have he : X t ^ 2 + Y t ^ 2 = 0 := by
    simpa [E, X, Y, h.momentum_zero, h.total_zero] using invariant hc hd ht
  obtain ⟨ex, ey⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he
  have hxt : γ * ω * P t = B * sin (ω * t) := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ex)
  refine ⟨?_, sub_eq_zero.mp (eq_zero_of_pow_eq_zero ey)⟩
  exact (eq_div_iff (mul_pos hγ hp).ne').mpr ((mul_comm _ _).trans hxt)

/-- Integrated stratified solution, including the release and terminal states. -/
theorem stratified (h : Balances T μ a γ N Ri B R P H Z w) (hN : 0 < N)
    (ht : t ∈ Icc (0 : ℝ) T) :
    P t = B * sin (frequency γ N * t) / (γ * frequency γ N) ∧
    H t = B * cos (frequency γ N * t) ∧
    R t ^ 4 = Ri ^ 4 + 4 * a * B / (3 * μ ^ 2 * N ^ 2) * (1 - cos (frequency γ N * t)) ∧
    Z t = 3 * μ / a * (R t - Ri) := by
  obtain ⟨hp, hb⟩ := oscillator h hN ht
  refine ⟨hp, hb, ?_, height h ht⟩
  have he := conserved h ht
  rw [hb] at he
  have hμ := h.shape
  apply mul_left_cancel₀ (pow_ne_zero 2 hN.ne')
  calc
    _ = N ^ 2 * Ri ^ 4 + 4 * a / (3 * μ ^ 2) * (B - B * cos (frequency γ N * t)) := by
      linarith only [he]
    _ = _ := by field_simp

/-- Uniform fluid has constant integrated buoyancy and a quadratic
increment in the fourth power of the radius. -/
theorem uniform (h : Balances T μ a γ 0 Ri B R P H Z w) (ht : t ∈ Icc (0 : ℝ) T) :
    P t = B * t / γ ∧ H t = B ∧
    R t ^ 4 = Ri ^ 4 + 2 * a * B * t ^ 2 / (3 * μ ^ 2 * γ) ∧
    Z t = 3 * μ / a * (R t - Ri) := by
  have hb (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : H u = B := by
    have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) T) : HasDerivAt H 0 x := by
      simpa using h.total_rate x hx
    exact (invariant h.total hd hu).trans h.total_zero
  have hp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : P u = B * u / γ := by
    let F (x : ℝ) := P x - B * x / γ
    have hc : ContinuousOn F (Icc 0 T) :=
      h.momentum.sub ((continuous_const.mul continuous_id).div_const _).continuousOn
    have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) T) : HasDerivAt F 0 x := by
      refine ((h.momentum_rate x hx).sub ((hasDerivAt_const_mul B).div_const γ)).congr_deriv ?_
      rw [hb x (Ioo_subset_Icc_self hx), sub_self]
    apply sub_eq_zero.mp
    simpa [F, h.momentum_zero] using invariant hc hd hu
  refine ⟨hp t ht, hb t ht, ?_, height h ht⟩
  let C := 2 * a * B / (3 * μ ^ 2 * γ)
  let F (u : ℝ) := R u ^ 4 - C * u ^ 2
  have hc : ContinuousOn F (Icc 0 T) :=
    (h.radius.pow 4).sub ((continuous_id.pow 2).continuousOn.const_mul C)
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) T) : HasDerivAt F 0 u := by
    refine ((fourth_rate h hu).sub ((hasDerivAt_pow 2 u).const_mul C)).congr_deriv ?_
    rw [hp u (Ioo_subset_Icc_self hu)]
    norm_num [C]
    ring
  have he : R t ^ 4 - C * t ^ 2 = Ri ^ 4 := by
    simpa [F, h.radius_zero] using invariant hc hd ht
  rw [sub_eq_iff_eq_add.mp he]
  unfold C
  ring

/-- Dividing momentum by volume recovers the interior speed. -/
theorem speed (h : Balances T μ a γ N Ri B R P H Z w) (ht : t ∈ Ioo (0 : ℝ) T) :
    w t = P t / (μ * R t ^ 3) := by
  rw [h.transport t ht, mul_div_cancel_left₀ _ (mul_pos h.shape (pow_pos (h.positive t ht) _)).ne']

/-- The stratified solution rises strictly through the first half cycle. -/
theorem ascent (h : Balances T μ a γ N Ri B R P H Z w) (hN : 0 < N)
    (hT : frequency γ N * T ≤ π) :
    (∀ u ∈ Ioo (0 : ℝ) T, 0 < w u) ∧ StrictMonoOn Z (Icc 0 T) := by
  have hw (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) T) : 0 < w u := by
    have hw : 0 < frequency γ N := div_pos hN (sqrt_pos.mpr h.inertia)
    have hs := sin_pos_of_pos_of_lt_pi (mul_pos hw hu.1)
      ((mul_lt_mul_of_pos_left hu.2 hw).trans_le hT)
    rw [speed h hu, (oscillator h hN (Ioo_subset_Icc_self hu)).1]
    exact div_pos (div_pos (mul_pos h.buoyancy hs) (mul_pos h.inertia hw))
      (mul_pos h.shape (pow_pos (h.positive u hu) _))
  refine ⟨hw, strictMonoOn_of_deriv_pos (convex_Icc _ _) h.rise ?_⟩
  rw [interior_Icc]
  intro u hu
  rw [(h.rise_rate u hu).deriv]
  exact hw u hu

-- The derivative of P extends from the interior by continuity of H.
private lemma endpoint_rate (h : Balances T μ a γ N Ri B R P H Z w)
    (ht : t ∈ Icc (0 : ℝ) T) (he : t ∉ Ioo (0 : ℝ) T) :
    HasDerivWithinAt P (H t / γ) (Ioo 0 T) t := by
  have hd : DifferentiableOn ℝ P (Ioo 0 T) :=
    fun u hu => (h.momentum_rate u hu).differentiableAt.differentiableWithinAt
  have hc := (h.momentum t ht).mono Ioo_subset_Icc_self
  have hl : Tendsto (fun u => deriv P u) (𝓝[Ioo 0 T] t) (𝓝 (H t / γ)) := by
    refine (((h.total t ht).mono Ioo_subset_Icc_self).tendsto.div_const γ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (h.momentum_rate u hu).deriv.symm
  rcases ht.1.eq_or_lt with h0 | hp
  · subst t
    rw [nhdsWithin_Ioo_eq_nhdsGT h.duration] at hl
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hd hc
      (Ioo_mem_nhdsGT h.duration) hl).mono (fun _ hu => hu.1.le)
  · have hT := ht.2.eq_or_lt.resolve_right (fun hu => he ⟨hp, hu⟩)
    subst t
    rw [nhdsWithin_Ioo_eq_nhdsLT h.duration] at hl
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv hd hc
      (Ioo_mem_nhdsLT h.duration) hl).mono (fun _ hu => hu.2.le)

private lemma endpoint_speed (h : Balances T μ a γ N Ri B R P H Z w)
    (ht : t ∈ Icc (0 : ℝ) T) (he : t ∉ Ioo (0 : ℝ) T) (hp : P t = 0) (hr : R t ≠ 0) :
    Tendsto w (𝓝[Ioo 0 T] t) (𝓝 0) ∧
    Tendsto (fun x => w x / (x - t)) (𝓝[Ioo 0 T] t) (𝓝 (H t / γ / (μ * R t ^ 3))) := by
  have hv : Tendsto (fun u => μ * R u ^ 3) (𝓝[Ioo 0 T] t) (𝓝 (μ * R t ^ 3)) :=
    (((h.radius t ht).mono Ioo_subset_Icc_self).tendsto.pow 3).const_mul μ
  have hn := mul_ne_zero h.shape.ne' (pow_ne_zero 3 hr)
  constructor
  · have hl := ((h.momentum t ht).mono Ioo_subset_Icc_self).tendsto.div hv hn
    rw [hp, zero_div] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (speed h hu).symm
  · have hs := (hasDerivWithinAt_iff_tendsto_slope' he).mp (endpoint_rate h ht he)
    refine (hs.div hv hn).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [Pi.div_apply, slope_def_field, hp, sub_zero, div_right_comm, speed h hu]

/-- At finite launch radius the speed vanishes linearly, with a slope
independent of the stratification. No value of `w 0` is assumed. -/
theorem launch (h : Balances T μ a γ N Ri B R P H Z w) (hi : 0 < Ri) :
    Tendsto w (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x => w x / x) (𝓝[>] 0) (𝓝 (B / (γ * μ * Ri ^ 3))) := by
  have he := endpoint_speed h (left_mem_Icc.mpr h.duration.le)
    (by simp) h.momentum_zero (by rw [h.radius_zero]; exact hi.ne')
  simpa only [nhdsWithin_Ioo_eq_nhdsGT h.duration, h.total_zero, h.radius_zero, sub_zero,
    div_div, mul_assoc] using he

/-- At the first turning point the speed approaches zero from above.
The coefficient is proportional to the inverse terminal volume. -/
theorem turnover (h : Balances T μ a γ N Ri B R P H Z w) (hN : 0 < N)
    (hT : frequency γ N * T = π) :
    P T = 0 ∧ H T = -B ∧ Tendsto w (𝓝[<] T) (𝓝 0) ∧
    Tendsto (fun x => w x / (T - x)) (𝓝[<] T) (𝓝 (B / (γ * μ * R T ^ 3))) := by
  have ht : T ∈ Icc (0 : ℝ) T := right_mem_Icc.mpr h.duration.le
  obtain ⟨hp, hb, hr, _⟩ := stratified h hN ht
  rw [hT, sin_pi, mul_zero, zero_div] at hp
  rw [hT, cos_pi, mul_neg_one] at hb
  have hne : R T ≠ 0 := by
    have hμ := h.shape
    have ha := h.entrainment
    have hB := h.buoyancy
    have hpos : 0 < R T ^ 4 := by
      rw [hr, hT, cos_pi]
      norm_num
      positivity
    exact fun hz => hpos.ne' (by rw [hz]; norm_num)
  obtain ⟨hw, hl⟩ := endpoint_speed h ht (by simp) hp hne
  rw [nhdsWithin_Ioo_eq_nhdsLT h.duration] at hw hl
  refine ⟨hp, hb, hw, ?_⟩
  have hd : -(-B / γ / (μ * R T ^ 3)) = B / (γ * μ * R T ^ 3) := by ring
  have hs := hl.neg
  rw [hb, hd] at hs
  refine hs.congr' ?_
  filter_upwards with u
  rw [← neg_sub u T, div_neg]

end ThermalBalance

#print axioms ThermalBalance.radius_rate
#print axioms ThermalBalance.height
#print axioms ThermalBalance.fourth_rate
#print axioms ThermalBalance.conserved
#print axioms ThermalBalance.oscillator
#print axioms ThermalBalance.stratified
#print axioms ThermalBalance.uniform
#print axioms ThermalBalance.speed
#print axioms ThermalBalance.ascent
#print axioms ThermalBalance.launch
#print axioms ThermalBalance.turnover
