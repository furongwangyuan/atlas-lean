import ErrorFactors

/-!
# Sharp uniform error for three transport coefficients

The measurement depths are exact, and wind transport can have an arbitrary
absolute error at each depth. Even an estimator that sees the entire response
curve cannot improve any of the three worst-case error bounds. The lower
bound uses two positive parameter vectors with positive residual inflow.
-/

open Set OceanIdentification

namespace OceanDesign

noncomputable section

/-- The same coordinates describe true coefficients, estimates and error radii. -/
structure Coeff where
  A : ℝ
  B : ℝ
  U : ℝ

/-- Calibrated wind transport as a function of depth. -/
def wind (v : Coeff) (x : ℝ) : ℝ := v.A * x ^ 2 + v.B * x - v.U / x

/-- A strict interior class with positive residual inflow from depth a onwards. -/
def strictClass (a : ℝ) (v : Coeff) : Prop :=
  0 < v.A ∧ 0 < v.B ∧ 0 < v.U ∧ v.U < v.A * a ^ 3

/-- A transcript with a deterministic absolute error cap over the allowed depths. -/
def agrees (S : Set ℝ) (ε : ℝ) (v : Coeff) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ S, |f x - wind v x| ≤ ε

/-- All three coefficient errors satisfy their respective bounds. -/
def within (r y v : Coeff) : Prop :=
  |y.A - v.A| ≤ r.A ∧ |y.B - v.B| ≤ r.B ∧ |y.U - v.U| ≤ r.U

/-- An estimator with access to every admissible measurement. -/
def guarantees (a : ℝ) (S : Set ℝ) (ε : ℝ) (estimate : (ℝ → ℝ) → Coeff)
    (r : Coeff) : Prop :=
  ∀ v, strictClass a v → ∀ f, agrees S ε v f → within r (estimate f) v

/-- Invert just the observations at the three specified depths. -/
def three (a b c : ℝ) (f : ℝ → ℝ) : Coeff :=
  ⟨northern a b c (f a) (f b) (f c), eddy a b c (f a) (f b) (f c),
    mixing a b c (f a) (f b) (f c)⟩

/-- The radii achieved by the inverse at the three points. -/
def radii (a b c ε : ℝ) : Coeff :=
  ⟨ε * gain a c b, ε * eddyGain a c b, ε * mixingGain a c b⟩

variable {a b c x ε : ℝ} {S : Set ℝ} {v : Coeff}

/-- The strict sign hypothesis implies both positive wind and positive residual. -/
theorem positive_wind (ha : 0 < a) (hv : strictClass a v) (hx : a ≤ x) :
    0 < wind v x ∧ 0 < wind v x - v.B * x := by
  obtain ⟨hA, hB, _, hU⟩ := hv
  have h := ha.trans_le hx
  have hc := hU.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha.le hx 3) hA.le)
  have hd : v.U / x < v.A * x ^ 2 := by
    rw [div_lt_iff₀ h]
    rw [pow_succ, ← mul_assoc] at hc
    exact hc
  unfold wind
  constructor <;> linarith only [hd, mul_pos hB h]

private theorem exact_row (v : Coeff) (hx : 0 < x) :
    supply v.A v.B x (wind v x) = v.U := by
  unfold supply wind
  field_simp
  ring

/-- The upper bound requires only three measurements. No sign assumptions are used. -/
theorem three_upper (ha : 0 < a) (hb : b ∈ Ioo a c)
    (h₁ : a ∈ S) (h₂ : b ∈ S) (h₃ : c ∈ S) {f : ℝ → ℝ} (hf : agrees S ε v f) :
    within (radii a b c ε) (three a b c f) v := by
  have hbp := ha.trans hb.1
  have hcp := hbp.trans hb.2
  obtain ⟨hA, hB, hU⟩ := (identification_iff ha hb.1 hb.2).mp
    ⟨exact_row v ha, exact_row v hbp, exact_row v hcp⟩
  have hz := identification_bounds (u := wind v a) (v := wind v b) (w := wind v c)
    ha hb (hf a h₁) (hf b h₂) (hf c h₃)
  have cancel (p q : ℝ) : p + (q - p) = q := by ring
  rw [cancel, cancel, cancel, ← hA, ← hB, ← hU] at hz
  exact hz

/-- Two admissible laws that differ maximally while a common wind curve fits both. -/
theorem witness_pair (ha : 0 < a) (hb : b ∈ Ioo a c) (hε : 0 < ε)
    (hs : S ⊆ Icc a c) (hband : ∀ x ∈ S, |perturbation a c b x| ≤ 1) :
    ∃ l r : Coeff, ∃ f : ℝ → ℝ,
      strictClass a l ∧ strictClass a r ∧ agrees S ε l f ∧ agrees S ε r f ∧
      l.A - r.A = 2 * ε * gain a c b ∧
      r.B - l.B = 2 * ε * eddyGain a c b ∧
      r.U - l.U = 2 * ε * mixingGain a c b := by
  have hc := (ha.trans hb.1).trans hb.2
  obtain ⟨hq, he, hu⟩ := gains_pos ha hb
  let q := ε * gain a c b
  let e := ε * eddyGain a c b
  let u := ε * mixingGain a c b
  let t := 4 * u / a ^ 3
  have qp : 0 < q := mul_pos hε hq
  have ep : 0 < e := mul_pos hε he
  have up : 0 < u := mul_pos hε hu
  have tp : 0 < t := div_pos (by positivity) (by positivity)
  have te : t * a ^ 3 = 4 * u := div_mul_cancel₀ _ (by positivity)
  let l : Coeff := ⟨3*q+t, e, u⟩
  let r : Coeff := ⟨q+t, 3*e, 3*u⟩
  let f := fun x => (wind l x + wind r x) / 2
  have hl : strictClass a l := by
    change 0 < 3*q+t ∧ 0 < e ∧ 0 < u ∧ u < (3*q+t) * a ^ 3
    refine ⟨by positivity, ep, up, ?_⟩
    rw [add_mul, te]
    linarith only [up, mul_pos qp (pow_pos ha 3)]
  have hr : strictClass a r := by
    change 0 < q+t ∧ 0 < 3*e ∧ 0 < 3*u ∧ 3*u < (q+t) * a ^ 3
    refine ⟨by positivity, by positivity, by positivity, ?_⟩
    rw [add_mul, te]
    linarith only [up, mul_pos qp (pow_pos ha 3)]
  have span (x : ℝ) (hx : x ∈ S) :
      wind l x - wind r x = 2 * (ε * perturbation a c b x) := by
    rw [perturbation_eq ha hc (ha.trans_le (hs hx).1)]
    change (3*q+t) * x^2 + e*x - u / x - ((q+t) * x^2 + 3*e*x - 3*u / x) = _
    dsimp [q, e, u]
    ring
  have cap (x : ℝ) (hx : x ∈ S) : |ε * perturbation a c b x| ≤ ε := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (hband x hx)
  refine ⟨l, r, f, hl, hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h : f x - wind l x = -(ε * perturbation a c b x) := by
      dsimp [f]
      linarith only [span x hx]
    rw [h, abs_neg]
    exact cap x hx
  · intro x hx
    have h : f x - wind r x = ε * perturbation a c b x := by
      dsimp [f]
      linarith only [span x hx]
    rw [h]
    exact cap x hx
  · change 3*q+t-(q+t) = _
    dsimp [q]
    ring
  · change 3*e-e = _
    dsimp [e]
    ring
  · change 3*u-u = _
    dsimp [u]
    ring

/-- Any estimator that achieves uniform radii must accommodate both members of
the indistinguishable pair. The adverse member may differ by coordinate. -/
theorem universal_lower (ha : 0 < a) (hb : b ∈ Ioo a c) (hε : 0 < ε)
    (hs : S ⊆ Icc a c) (hband : ∀ x ∈ S, |perturbation a c b x| ≤ 1)
    {estimate : (ℝ → ℝ) → Coeff} {r : Coeff}
    (h : guarantees a S ε estimate r) :
    ε * gain a c b ≤ r.A ∧ ε * eddyGain a c b ≤ r.B ∧ ε * mixingGain a c b ≤ r.U := by
  obtain ⟨y, z, f, hy, hz, hfy, hfz, hA, hB, hU⟩ := witness_pair ha hb hε hs hband
  obtain ⟨ay, by₁, uy⟩ := h y hy f hfy
  obtain ⟨az, bz, uz⟩ := h z hz f hfz
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hA, (abs_le.mp ay).1, (abs_le.mp az).2]
  · linarith only [hB, (abs_le.mp by₁).2, (abs_le.mp bz).1]
  · linarith only [hU, (abs_le.mp uy).2, (abs_le.mp uz).1]

/-- Exact simultaneous minimax radii over the full interval. -/
theorem minimax (ha : 0 < a) (hb : b ∈ Ioo a c) (he : equation a c b = 0)
    (hε : 0 < ε) :
    guarantees a (Icc a c) ε (three a b c) (radii a b c ε) ∧
    ∀ estimate r, guarantees a (Icc a c) ε estimate r →
      ε * gain a c b ≤ r.A ∧ ε * eddyGain a c b ≤ r.B ∧
        ε * mixingGain a c b ≤ r.U := by
  have hac := (hb.1.trans hb.2).le
  constructor
  · intro y _ f hf
    exact three_upper ha hb (left_mem_Icc.mpr hac) ⟨hb.1.le, hb.2.le⟩
      (right_mem_Icc.mpr hac) hf
  · intro est r h
    exact universal_lower ha hb hε (fun _ hx => hx) (fun _ => band ha hb he) h

#print axioms OceanDesign.positive_wind
#print axioms OceanDesign.three_upper
#print axioms OceanDesign.witness_pair
#print axioms OceanDesign.universal_lower
#print axioms OceanDesign.minimax

end

end OceanDesign
