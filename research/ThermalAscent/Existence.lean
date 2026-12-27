import Balance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field

/-!
# Explicit thermal trajectories and the zero-radius limit

The nonnegative fourth root of the prescribed profile solves the volume
equation. At zero initial radius, only the state and its one-sided limits
enter the model. The speed assigned at either endpoint is immaterial.
-/

namespace ThermalBalance

open Real Set Filter Topology

variable {T μ a γ N Ri B t : ℝ} {R P H Z w : ℝ → ℝ}

/-- Radius associated with a fourth-power profile. -/
noncomputable def radiusOf (Q : ℝ → ℝ) (u : ℝ) : ℝ := √(√(Q u))

/-- Rise measured from the launch position. -/
noncomputable def riseOf (μ a Ri : ℝ) (Q : ℝ → ℝ) (u : ℝ) : ℝ :=
  3 * μ / a * (radiusOf Q u - Ri)

/-- Interior velocity. At a zero-volume endpoint the totalized quotient
assigns a placeholder value that does not occur in the balances. -/
noncomputable def velocityOf (μ : ℝ) (Q P : ℝ → ℝ) (u : ℝ) : ℝ :=
  P u / (μ * radiusOf Q u ^ 3)

private lemma pow_radius {Q : ℝ → ℝ} (hq : 0 ≤ Q t) : radiusOf Q t ^ 4 = Q t := by
  rw [radiusOf, show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hq]

-- Apply the inverse differential only in the interior, where Q is positive.
private lemma construct {Q : ℝ → ℝ}
    (hT : 0 < T) (hm : 0 < μ) (ha : 0 < a) (hg : 0 < γ) (hi : 0 ≤ Ri) (hb : 0 < B)
    (hq : ContinuousOn Q (Icc 0 T)) (hp : ContinuousOn P (Icc 0 T)) (hh : ContinuousOn H (Icc 0 T))
    (hq₀ : Q 0 = Ri ^ 4) (hp₀ : P 0 = 0) (hh₀ : H 0 = B)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) T, 0 < Q u)
    (dq : ∀ u ∈ Ioo (0 : ℝ) T, HasDerivAt Q (4 * a / (3 * μ ^ 2) * P u) u)
    (dp : ∀ u ∈ Ioo (0 : ℝ) T, HasDerivAt P (H u / γ) u)
    (dh : ∀ u ∈ Ioo (0 : ℝ) T, HasDerivAt H (-(N ^ 2) * P u) u) :
    Balances T μ a γ N Ri B (radiusOf Q) P H (riseOf μ a Ri Q) (velocityOf μ Q P) := by
  have hc : ContinuousOn (radiusOf Q) (Icc 0 T) := hq.sqrt.sqrt
  have hr (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) T) : 0 < radiusOf Q u :=
    sqrt_pos.mpr (sqrt_pos.mpr (hpos u hu))
  have hr₀ : radiusOf Q 0 = Ri :=
    (pow_left_inj₀ (sqrt_nonneg _) hi (by decide : (4 : ℕ) ≠ 0)).mp
      ((pow_radius (hq₀.symm ▸ pow_nonneg hi 4 : 0 ≤ Q 0)).trans hq₀)
  have dr (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) T) :
      HasDerivAt (radiusOf Q) (a * velocityOf μ Q P u / (3 * μ)) u := by
    have hs := hc.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hd : HasDerivAt (fun x : ℝ => x ^ 4) (4 * radiusOf Q u ^ 3) (radiusOf Q u) := by
      simpa using hasDerivAt_pow 4 (radiusOf Q u)
    have hne := hr u hu
    have he : (fun x : ℝ => x ^ 4) ∘ radiusOf Q =ᶠ[𝓝 u] Q := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx using pow_radius (hpos x hx).le
    refine (HasDerivAt.of_comp_left hs hd (dq u hu) (by positivity) he).congr_deriv ?_
    unfold velocityOf
    field_simp
  refine ⟨hT, hm, ha, hg, hb, hi, hc, hp, hh, ?_, hr₀, hp₀, hh₀, ?_, hr, ?_, ?_, dp, dh, ?_⟩
  · exact (hc.sub continuousOn_const).const_mul _
  · simp [riseOf, hr₀]
  · intro u hu
    exact (mul_div_cancel₀ (P u) (mul_pos hm (pow_pos (hr u hu) _)).ne').symm
  · intro u hu
    refine (((dr u hu).fun_pow 3).const_mul μ).congr_deriv ?_
    norm_num
    field_simp
  · intro u hu
    refine (((dr u hu).sub_const Ri).const_mul (3 * μ / a)).congr_deriv ?_
    field_simp

/-- A stratified solution on any initial subinterval of the first ascent,
including either zero or positive launch radius. -/
theorem stratified_solution (hT : 0 < T) (hm : 0 < μ) (ha : 0 < a) (hg : 0 < γ)
    (hi : 0 ≤ Ri) (hb : 0 < B) (hn : 0 < N) (hphase : frequency γ N * T ≤ π) :
    let ω := frequency γ N
    let Q := fun u => Ri ^ 4 + 4 * a * B / (3 * μ ^ 2 * N ^ 2) * (1 - cos (ω * u))
    let P := fun u => B * sin (ω * u) / (γ * ω)
    let H := fun u => B * cos (ω * u)
    Balances T μ a γ N Ri B (radiusOf Q) P H (riseOf μ a Ri Q) (velocityOf μ Q P) := by
  intro ω Q P H
  have hw : 0 < ω := div_pos hn (sqrt_pos.mpr hg)
  have hw2 : γ * ω ^ 2 = N ^ 2 := by
    unfold ω frequency
    rw [div_pow, sq_sqrt hg.le, mul_div_cancel₀ _ hg.ne']
  have hc : Continuous (fun u => ω * u) := continuous_const.mul continuous_id
  have hcos := (Real.continuous_cos.comp hc).continuousOn (s := Icc 0 T)
  have hsin := (Real.continuous_sin.comp hc).continuousOn (s := Icc 0 T)
  refine construct hT hm ha hg hi hb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact continuousOn_const.add ((continuousOn_const.sub hcos).const_mul _)
  · exact (hsin.const_mul _).div_const _
  · exact hcos.const_mul _
  · simp [Q]
  · simp [P]
  · simp [H]
  · intro u hu
    have hθ := mul_pos hw hu.1
    have hπ := ((mul_lt_mul_of_pos_left hu.2 hw).trans_le hphase).le
    have hdrop : 0 < 1 - cos (ω * u) :=
      sub_pos.mpr (by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ hθ)
    exact add_pos_of_nonneg_of_pos (pow_nonneg hi _) (mul_pos (by positivity) hdrop)
  · intro u _
    refine ((((hasDerivAt_const_mul ω).cos.const_sub 1).const_mul
      (4 * a * B / (3 * μ ^ 2 * N ^ 2))).const_add (Ri ^ 4)).congr_deriv ?_
    unfold P
    rw [← hw2]
    field_simp
  · intro u _
    refine (((hasDerivAt_const_mul ω).sin.const_mul B).div_const (γ * ω)).congr_deriv ?_
    unfold H
    field_simp
  · intro u _
    refine ((hasDerivAt_const_mul ω).cos.const_mul B).congr_deriv ?_
    unfold P
    rw [← hw2]
    field_simp

/-- A uniform-fluid solution on any bounded time interval. -/
theorem uniform_solution (hT : 0 < T) (hm : 0 < μ) (ha : 0 < a) (hg : 0 < γ)
    (hi : 0 ≤ Ri) (hb : 0 < B) :
    let Q := fun u => Ri ^ 4 + 2 * a * B * u ^ 2 / (3 * μ ^ 2 * γ)
    let P := fun u => B * u / γ
    Balances T μ a γ 0 Ri B (radiusOf Q) P (fun _ => B)
      (riseOf μ a Ri Q) (velocityOf μ Q P) := by
  intro Q P
  refine construct hT hm ha hg hi hb ?_ ?_ continuousOn_const ?_ ?_ rfl ?_ ?_ ?_ ?_
  · exact continuousOn_const.add (((continuous_id.pow 2).continuousOn.const_mul _).div_const _)
  · exact (continuous_id.continuousOn.const_mul _).div_const _
  · simp [Q]
  · simp [P]
  · intro u hu
    have h := hu.1
    unfold Q
    positivity
  · intro u _
    refine ((((hasDerivAt_pow 2 u).const_mul (2 * a * B)).div_const
      (3 * μ ^ 2 * γ)).const_add (Ri ^ 4)).congr_deriv ?_
    norm_num [P]
    field_simp
    ring
  · intro u _
    exact (hasDerivAt_const_mul B).div_const γ
  · intro u _
    simpa using hasDerivAt_const u B

private lemma nonnegative_radius (h : Balances T μ a γ N Ri B R P H Z w)
    (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ R t :=
  le_on_closure (f := fun _ => 0) (g := R) (s := Ioo (0 : ℝ) T)
    (fun u hu => (h.positive u hu).le) continuousOn_const
    (by rw [closure_Ioo h.duration.ne]; exact h.radius)
    (by rwa [closure_Ioo h.duration.ne])

/-- The same model data fix all four state variables on the closed interval
and the speed at every strictly interior time. -/
theorem unique_state {R' P' H' Z' w' : ℝ → ℝ} (hn : 0 ≤ N)
    (h : Balances T μ a γ N Ri B R P H Z w) (g : Balances T μ a γ N Ri B R' P' H' Z' w') :
    (∀ u ∈ Icc (0 : ℝ) T, R u = R' u ∧ P u = P' u ∧ H u = H' u ∧ Z u = Z' u) ∧
    (∀ u ∈ Ioo (0 : ℝ) T, w u = w' u) := by
  have states (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      R u = R' u ∧ P u = P' u ∧ H u = H' u ∧ Z u = Z' u := by
    have hs : P u = P' u ∧ H u = H' u ∧ R u ^ 4 = R' u ^ 4 := by
      rcases hn.eq_or_lt with he | hp
      · subst N
        obtain ⟨p, b, q, _⟩ := uniform h hu
        obtain ⟨p', b', q', _⟩ := uniform g hu
        exact ⟨p.trans p'.symm, b.trans b'.symm, q.trans q'.symm⟩
      · obtain ⟨p, b, q, _⟩ := stratified h hp hu
        obtain ⟨p', b', q', _⟩ := stratified g hp hu
        exact ⟨p.trans p'.symm, b.trans b'.symm, q.trans q'.symm⟩
    have hr := (pow_left_inj₀ (nonnegative_radius h hu) (nonnegative_radius g hu)
      (by decide : (4 : ℕ) ≠ 0)).mp hs.2.2
    exact ⟨hr, hs.1, hs.2.1, by rw [height h hu, height g hu, hr]⟩
  refine ⟨states, ?_⟩
  intro u hu
  obtain ⟨hr, hp, _⟩ := states u (Ioo_subset_Icc_self hu)
  rw [speed h hu, speed g hu, hr, hp]

private lemma sine (x : ℝ) : x * sinc x = sin x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-- A single expression for the observable profiles covers uniform and
stratified fluids, including the launch time. -/
theorem response (hn : 0 ≤ N) (h : Balances T μ a γ N Ri B R P H Z w)
    (ht : t ∈ Icc (0 : ℝ) T) :
    P t = B * t * sinc (frequency γ N * t) / γ ∧
    R t ^ 4 = Ri ^ 4 + 2 * a * B / (3 * μ ^ 2 * γ) * t ^ 2 *
      sinc (frequency γ N * t / 2) ^ 2 := by
  rcases hn.eq_or_lt with he | hn
  · subst N
    obtain ⟨hp, _, hr, _⟩ := uniform h ht
    rw [hp, hr]
    simp [frequency]
    ring
  obtain ⟨hp, _, hr, _⟩ := stratified h hn ht
  let ω := frequency γ N
  have hg := h.inertia
  have hm := h.shape
  have hw : 0 < ω := div_pos hn (sqrt_pos.mpr hg)
  have hw2 : γ * ω ^ 2 = N ^ 2 := by
    unfold ω frequency
    rw [div_pow, sq_sqrt hg.le, mul_div_cancel₀ _ hg.ne']
  have hcos : 1 - cos (ω * t) = 2 * (ω * t / 2 * sinc (ω * t / 2)) ^ 2 := by
    rw [sine, sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
    ring
  constructor
  · rw [hp, ← sine]
    have hω : 0 < frequency γ N := hw
    field_simp
  · rw [hr, hcos, ← hw2]
    change Ri ^ 4 + 4 * a * B / (3 * μ ^ 2 * (γ * ω ^ 2)) *
        (2 * (ω * t / 2 * sinc (ω * t / 2)) ^ 2) =
      Ri ^ 4 + 2 * a * B / (3 * μ ^ 2 * γ) * t ^ 2 * sinc (ω * t / 2) ^ 2
    field_simp
    ring

/-- The positive leading coefficient for a zero-volume release. -/
noncomputable def launchScale (μ a γ B : ℝ) : ℝ :=
  B / γ / (μ * (√(√(2 * a * B / (3 * μ ^ 2 * γ)))) ^ 3)

/-- Fourth-power normalization under arbitrary positive inertia. -/
theorem scale_identity (hm : 0 < μ) (ha : 0 < a) (hg : 0 < γ) (hb : 0 < B) :
    0 < launchScale μ a γ B ∧ launchScale μ a γ B ^ 4 = 27 * μ ^ 2 * B / (8 * γ * a ^ 3) := by
  let K := 2 * a * B / (3 * μ ^ 2 * γ)
  have hk : 0 < K := by unfold K; positivity
  have hd : (√(√K)) ^ 4 = K := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hk.le]
  unfold launchScale
  refine ⟨by positivity, ?_⟩
  rw [div_pow, div_pow, mul_pow, pow_right_comm _ 3 4, hd]
  unfold K
  field_simp
  ring

/-- Momentum is asymptotically linear in time and radius is asymptotically
linear in the square root of time when the initial volume vanishes. -/
theorem virtual_origin (hn : 0 ≤ N) (h : Balances T μ a γ N 0 B R P H Z w) :
    Tendsto (fun u => P u / u) (𝓝[>] 0) (𝓝 (B / γ)) ∧
    Tendsto (fun u => R u / √u) (𝓝[>] 0) (𝓝 (√(√(2 * a * B / (3 * μ ^ 2 * γ))))) := by
  let ω := frequency γ N
  let K := 2 * a * B / (3 * μ ^ 2 * γ)
  have hK : 0 < K := div_pos (mul_pos (mul_pos two_pos h.entrainment) h.buoyancy)
    (mul_pos (mul_pos (by norm_num) (pow_pos h.shape _)) h.inertia)
  have hc : Continuous (fun u => ω * u) := continuous_const.mul continuous_id
  have hp : Tendsto (fun u => B * sinc (ω * u) / γ) (𝓝[>] 0) (𝓝 (B / γ)) := by
    have hcont : Continuous (fun u => B * sinc (ω * u) / γ) :=
      ((continuous_sinc.comp hc).const_mul B).div_const γ
    simpa using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hq : Tendsto (fun u => K * sinc (ω * u / 2) ^ 2) (𝓝[>] 0) (𝓝 K) := by
    have hcont : Continuous (fun u => K * sinc (ω * u / 2) ^ 2) :=
      ((continuous_sinc.comp (hc.div_const 2)).pow 2).const_mul K
    simpa using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  constructor
  · refine hp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h.duration] with u hu
    rw [(response hn h (Ioo_subset_Icc_self hu)).1]
    have hu' := hu.1
    have hg := h.inertia
    unfold ω
    field_simp
  · refine hq.sqrt.sqrt.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h.duration] with u hu
    have hu' := hu.1
    have hr := h.positive u hu
    apply (pow_left_inj₀ (sqrt_nonneg _) (div_nonneg hr.le (sqrt_nonneg _))
      (by decide : (4 : ℕ) ≠ 0)).mp
    have hfour (y : ℝ) (hy : 0 ≤ y) : (√(√y)) ^ 4 = y := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hy]
    have hsq : √u ^ 4 = u ^ 2 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt hu'.le]
    rw [hfour _ (by positivity), div_pow, hsq, (response hn h (Ioo_subset_Icc_self hu)).2]
    change K * sinc (ω * u / 2) ^ 2 = (0 ^ 4 + K * u ^ 2 * sinc (ω * u / 2) ^ 2) / u ^ 2
    rw [eq_div_iff (pow_ne_zero 2 hu'.ne')]
    ring

/-- With zero initial radius, the velocity diverges like the reciprocal
square root of time. This conclusion holds in both fluid regimes. -/
theorem singular_launch (hn : 0 ≤ N) (h : Balances T μ a γ N 0 B R P H Z w) :
    Tendsto (fun u => √u * w u) (𝓝[>] 0) (𝓝 (launchScale μ a γ B)) ∧
    Tendsto (fun u => u ^ 2 * w u ^ 4) (𝓝[>] 0) (𝓝 (27 * μ ^ 2 * B / (8 * γ * a ^ 3))) ∧
    Tendsto w (𝓝[>] 0) atTop := by
  have hm := h.shape
  have ha := h.entrainment
  have hg := h.inertia
  have hb := h.buoyancy
  obtain ⟨hs, he⟩ := scale_identity hm ha hg hb
  obtain ⟨hp, hr⟩ := virtual_origin hn h
  have hw : Tendsto (fun u => √u * w u) (𝓝[>] 0) (𝓝 (launchScale μ a γ B)) := by
    refine (hp.div ((hr.pow 3).const_mul μ) (by positivity)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h.duration] with u hu
    change P u / u / (μ * (R u / √u) ^ 3) = √u * w u
    rw [speed h hu]
    have hu' := hu.1
    have hr' := h.positive u hu
    field_simp
    rw [sq_sqrt hu'.le]
  refine ⟨hw, ?_, ?_⟩
  · rw [← he]
    refine (hw.pow 4).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h.duration] with u hu
    rw [mul_pow, show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt hu.1.le]
  · have hinv : Tendsto (fun u => (√u)⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [Function.comp_def, sqrt_inv] using
        (Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero)
    refine (hw.pos_mul_atTop hs hinv).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h.duration] with u hu
    rw [mul_right_comm, mul_inv_cancel₀ (sqrt_pos.mpr hu.1).ne', one_mul]

end ThermalBalance

#print axioms ThermalBalance.stratified_solution
#print axioms ThermalBalance.uniform_solution
#print axioms ThermalBalance.unique_state
#print axioms ThermalBalance.response
#print axioms ThermalBalance.scale_identity
#print axioms ThermalBalance.virtual_origin
#print axioms ThermalBalance.singular_launch
