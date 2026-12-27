import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering a thermal from three samples

The observations p, q, r are fourth powers of radii at one, two and three time steps
after a known release. The algebraic model follows from the cosine profile in
Inversion.md. The parameters are the fourth power i of the initial radius, the
positive first increment u and the transformed frequency z in [2, 3].
-/

namespace ThermalInversion

noncomputable section

variable {p q r i u z : ℝ}

/-- A common set of model parameters for all three readings. -/
structure Model (p q r i u z : ℝ) : Prop where
  init : 0 ≤ i
  inc : 0 < u
  lower : 2 ≤ z
  upper : z ≤ 3
  first : p = i + u
  second : q = i + (z + 1) * u
  third : r = i + z ^ 2 * u

/-- A consistency test involving only polynomials in the readings. -/
def Consistent (p q r : ℝ) : Prop :=
  0 < p ∧ p < q ∧ 3 * (q - p) ≤ 2 * (r - p) ∧
    3 * (r - p) ≤ 8 * (q - p) ∧ (q - p) ^ 2 ≤ p * r

/-- Ratio of third-minus-first to second-minus-first readings. -/
def slope (z : ℝ) : ℝ := z - 1 / z

/-- The positive solution to the slope equation. -/
def decode (s : ℝ) : ℝ := (s + Real.sqrt (s ^ 2 + 4)) / 2

/-- Third reading extrapolated from the first pair at a fixed slope. -/
def predict (s p q : ℝ) : ℝ := p + s * (q - p)

private lemma slope_mul (hz : 0 < z) : slope z * z = z ^ 2 - 1 := by
  unfold slope
  field_simp

private lemma slope_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : slope x < slope y :=
  sub_lt_sub hxy (one_div_lt_one_div_of_lt hx hxy)

private lemma slope_bounds (hl : 2 ≤ z) (hu : z ≤ 3) :
    3 / 2 ≤ slope z ∧ slope z ≤ 8 / 3 := by
  have h2 : slope 2 = 3 / 2 := by norm_num [slope]
  have h3 : slope 3 = 8 / 3 := by norm_num [slope]
  rw [← h2, ← h3]
  exact ⟨hl.eq_or_lt.elim (fun h => le_of_eq (congrArg slope h))
      (fun h => (slope_lt (by norm_num) h).le),
    hu.eq_or_lt.elim (fun h => le_of_eq (congrArg slope h))
      (fun h => (slope_lt (by linarith only [hl]) h).le)⟩

private lemma decode_slope (hz : 0 < z) : decode (slope z) = z := by
  have he : slope z ^ 2 + 4 = (2*z - slope z) ^ 2 := by
    nlinarith only [slope_mul hz]
  have hp : 0 ≤ 2*z - slope z := by
    unfold slope
    linarith only [hz, one_div_pos.mpr hz]
  unfold decode
  rw [he, Real.sqrt_sq hp]
  ring

private lemma slope_decode {s : ℝ} (hl : 3 / 2 ≤ s) (hu : s ≤ 8 / 3) :
    2 ≤ decode s ∧ decode s ≤ 3 ∧ slope (decode s) = s := by
  have hs : 0 < s := by linarith only [hl]
  have hpos : 0 < decode s := by unfold decode; positivity
  have he : decode s ^ 2 - 1 = s * decode s := by
    unfold decode
    nlinarith only [Real.sq_sqrt (show 0 ≤ s ^ 2 + 4 by positivity)]
  have h : slope (decode s) = s := mul_right_cancel₀ hpos.ne' ((slope_mul hpos).trans he)
  refine ⟨?_, ?_, h⟩
  · by_contra! ha
    have hb := slope_lt hpos ha
    rw [h, show slope 2 = 3 / 2 by norm_num [slope]] at hb
    exact (not_lt.mpr hl) hb
  · by_contra! ha
    have hb := slope_lt (by norm_num) ha
    rw [h, show slope 3 = 8 / 3 by norm_num [slope]] at hb
    exact (not_lt.mpr hu) hb

private lemma Model.gap (h : Model p q r i u z) : q - p = z * u := by
  rw [h.first, h.second]
  ring

private lemma Model.predict_eq (h : Model p q r i u z) : predict (slope z) p q = r := by
  have hz : 0 < z := by linarith only [h.lower]
  unfold predict
  rw [h.gap, ← mul_assoc, slope_mul hz, h.first, h.third]
  ring

/-- Every exact observation triple identifies its transformed frequency, increment and launch size. -/
theorem reconstruction (h : Model p q r i u z) :
    z = decode ((r - p) / (q - p)) ∧ u = (q - p) / z ∧ i = p - u := by
  have hz : 0 < z := by linarith only [h.lower]
  have hd : 0 < q - p := h.gap.symm ▸ mul_pos hz h.inc
  have hr : (r - p) / (q - p) = slope z := by
    apply (div_eq_iff hd.ne').mpr
    have hp := h.predict_eq
    unfold predict at hp
    linarith only [hp]
  rw [hr, decode_slope hz]
  exact ⟨rfl, (eq_div_iff hz.ne').mpr (by rw [h.gap, mul_comm]), by linarith only [h.first]⟩

/-- Joint uniqueness, including either endpoint of the frequency interval. -/
theorem unique {i' u' z' : ℝ} (h : Model p q r i u z) (h' : Model p q r i' u' z') :
    i = i' ∧ u = u' ∧ z = z' := by
  obtain ⟨hz, hu, hi⟩ := reconstruction h
  obtain ⟨hz', hu', hi'⟩ := reconstruction h'
  rw [hi, hi', hu, hu', hz, hz']
  exact ⟨rfl, rfl, rfl⟩

/-- Zero launch volume is exactly the quadratic boundary of the consistency test. -/
theorem boundary (h : Model p q r i u z) : (q - p) ^ 2 = p * r ↔ i = 0 := by
  have hp : 0 < r + u := by
    rw [h.third]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg h.init (mul_nonneg (sq_nonneg z) h.inc.le)) h.inc
  have hid : p * r - (q - p) ^ 2 = i * (r + u) := by
    rw [h.gap, h.first, h.third]
    ring
  rw [eq_comm, ← sub_eq_zero, hid, mul_eq_zero]
  exact or_iff_left hp.ne'

private theorem necessary (h : Model p q r i u z) : Consistent p q r := by
  have hz : 0 < z := by linarith only [h.lower]
  have hd : 0 < q - p := h.gap.symm ▸ mul_pos hz h.inc
  obtain ⟨hl, hu⟩ := slope_bounds h.lower h.upper
  have he := h.predict_eq
  unfold predict at he
  refine ⟨by linarith only [h.first, h.inc, h.init], sub_pos.mp hd, ?_, ?_, ?_⟩
  · linarith only [he, mul_le_mul_of_nonneg_right hl hd.le]
  · linarith only [he, mul_le_mul_of_nonneg_right hu hd.le]
  · have hr : 0 ≤ r := h.third.symm ▸ add_nonneg h.init (mul_nonneg (sq_nonneg z) h.inc.le)
    rw [← sub_nonneg]
    convert mul_nonneg h.init (add_nonneg hr h.inc.le) using 1
    rw [h.gap, h.first, h.third]
    ring

private theorem of_pair (hl : 2 ≤ z) (hu : z ≤ 3) (hd : p < q)
    (hq : q ≤ (z + 1) * p) :
    Model p q (predict (slope z) p q) (p - (q - p) / z) ((q - p) / z) z := by
  have hz : 0 < z := by linarith only [hl]
  have hdiv : z * ((q - p) / z) = q - p := mul_div_cancel₀ _ hz.ne'
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hz).mpr (by linarith only [hq])),
    div_pos (sub_pos.mpr hd) hz, hl, hu, by ring, by linarith only [hdiv], ?_⟩
  unfold predict
  have he : slope z * (q-p) = (z^2-1) * ((q-p)/z) := by
    calc
      _ = slope z * (z*((q-p)/z)) := by rw [hdiv]
      _ = _ := by rw [← mul_assoc, slope_mul hz]
  linarith only [he]

/-- A polynomial consistency test is both necessary and sufficient. -/
theorem consistent_iff :
    Consistent p q r ↔ ∃ i u z, Model p q r i u z := by
  constructor
  · rintro ⟨hp, hd, hl, hu, hpr⟩
    have hd' := sub_pos.mpr hd
    let z := decode ((r-p)/(q-p))
    obtain ⟨h2, h3, hs⟩ := slope_decode
      (s := (r-p)/(q-p)) ((le_div_iff₀ hd').mpr (by linarith only [hl]))
      ((div_le_iff₀ hd').mpr (by linarith only [hu]))
    have hz : 0 < z := by unfold z; linarith only [h2]
    have hr : predict (slope z) p q = r := by
      unfold predict z
      rw [hs, div_mul_cancel₀ _ hd'.ne']
      ring
    have hq : q ≤ (z+1)*p := by
      let u := (q-p)/z
      have hu' : 0 < u := div_pos hd' hz
      have he : z*u = q-p := mul_div_cancel₀ _ hz.ne'
      have hr' : r-p = (z^2-1)*u := by
        rw [← slope_mul hz, mul_assoc, he]
        unfold predict at hr
        linarith only [hr]
      have hp' : p ≥ u := by
        by_contra! ha
        have he' : u*(u+(r-p)) = (q-p)^2 := by rw [hr', ← he]; ring
        have ht := mul_lt_mul_of_pos_right ha (show 0 < u+(r-p) by
          linarith only [hu', hl, hd])
        nlinarith only [he', ht, hpr, mul_lt_mul_of_pos_left ha hp]
      linarith only [he, mul_le_mul_of_nonneg_left hp' hz.le]
    exact ⟨_, _, z, hr ▸ of_pair h2 h3 hd hq⟩
  · rintro ⟨i, u, z, h⟩
    exact necessary h

/-- Inverse of the frequency transform throughout the first ascent. -/
theorem angle_iff {θ : ℝ} (hl : 2 ≤ z) (hu : z ≤ 3) :
    θ = Real.arccos ((z-1)/2) ↔ 0 ≤ θ ∧ θ ≤ Real.pi/3 ∧ z = 1 + 2*Real.cos θ := by
  have hpi : Real.pi/3 ≤ Real.pi := by linarith only [Real.pi_pos]
  constructor
  · intro he
    rw [he]
    refine ⟨Real.arccos_nonneg _, ?_, ?_⟩
    · have h := Real.arccos_le_arccos
        (show Real.cos (Real.pi/3) ≤ (z-1)/2 by rw [Real.cos_pi_div_three]; linarith only [hl])
      rwa [Real.arccos_cos (by positivity) hpi] at h
    · rw [Real.cos_arccos (by linarith only [hl]) (by linarith only [hu])]
      ring
  · rintro ⟨hp, hm, hz⟩
    rw [show (z-1)/2 = Real.cos θ by linarith only [hz], Real.arccos_cos hp (hm.trans hpi)]

/-- The quadratic uniform profile or the cosine profile, sampled at equal intervals. -/
def Profile (p q r i z : ℝ) : Prop :=
  0 ≤ i ∧ ((z = 3 ∧ ∃ k : ℝ, 0 < k ∧ p = i+k ∧ q = i+4*k ∧ r = i+9*k) ∨
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ Real.pi/3 ∧ 0 < C ∧ z = 1 + 2*Real.cos θ ∧
      p = i + C*(1-Real.cos θ) ∧ q = i + C*(1-Real.cos (2*θ)) ∧ r = i + C*(1-Real.cos (3*θ)))

private lemma cosine_model {θ C : ℝ} (hi : 0 ≤ i) (ht : 0 < θ) (hm : θ ≤ Real.pi/3)
    (hc : 0 < C) (hz : z = 1 + 2*Real.cos θ) :
    Model (i+C*(1-Real.cos θ)) (i+C*(1-Real.cos (2*θ))) (i+C*(1-Real.cos (3*θ)))
      i (C*(1-Real.cos θ)) z := by
  have hpi : Real.pi/3 ≤ Real.pi := by linarith only [Real.pi_pos]
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hm.trans hpi) ht
  rw [Real.cos_zero] at hcos
  have hhalf := Real.cos_le_cos_of_nonneg_of_le_pi ht.le hpi hm
  rw [Real.cos_pi_div_three] at hhalf
  refine ⟨hi, mul_pos hc (sub_pos.mpr hcos), by linarith only [hz, hhalf],
    by linarith only [hz, hcos], rfl, ?_, ?_⟩
  · rw [Real.cos_two_mul, hz]
    ring
  · rw [Real.cos_three_mul, hz]
    ring

/-- The three algebraic observations represent exactly the two sampled forward profiles. -/
theorem profile_iff : Profile p q r i z ↔ ∃ u, Model p q r i u z := by
  constructor
  · rintro ⟨hi, h | h⟩
    · obtain ⟨hz, k, hk, hp, hq, hr⟩ := h
      refine ⟨k, hi, hk, by linarith only [hz], hz.le, hp, ?_, ?_⟩
      · rw [hz, hq]; ring
      · rw [hz, hr]; ring
    · obtain ⟨θ, C, ht, hm, hc, hz, hp, hq, hr⟩ := h
      rw [hp, hq, hr]
      exact ⟨_, cosine_model hi ht hm hc hz⟩
  · rintro ⟨u, h⟩
    refine ⟨h.init, ?_⟩
    rcases h.upper.eq_or_lt with hz | hz
    · left
      refine ⟨hz, u, h.inc, h.first, ?_, ?_⟩
      · rw [h.second, hz]; ring
      · rw [h.third, hz]; ring
    · right
      let θ := Real.arccos ((z-1)/2)
      obtain ⟨hp, hm, hcos⟩ := (angle_iff (θ := θ) h.lower h.upper).mp rfl
      have ht : 0 < θ := by
        rcases hp.eq_or_lt with he | he
        · rw [← he, Real.cos_zero] at hcos
          linarith only [hz, hcos]
        · exact he
      have hd : 0 < 1-Real.cos θ := by linarith only [hz, hcos]
      let C := u/(1-Real.cos θ)
      have hc : 0 < C := div_pos h.inc hd
      have he := cosine_model h.init ht hm hc hcos
      have hu : C*(1-Real.cos θ) = u := div_mul_cancel₀ _ hd.ne'
      refine ⟨θ, C, ht, hm, hc, hcos, ?_, ?_, ?_⟩
      · rw [hu, h.first]
      · rw [he.second, hu, h.second]
      · rw [he.third, hu, h.third]

/-- Ordered nonnegative observation intervals for the fourth powers. -/
structure Box where
  l₁ : ℝ
  h₁ : ℝ
  l₂ : ℝ
  h₂ : ℝ
  l₃ : ℝ
  h₃ : ℝ
  nonneg₁ : 0 ≤ l₁
  nonneg₂ : 0 ≤ l₂
  nonneg₃ : 0 ≤ l₃
  order₁ : l₁ ≤ h₁
  order₂ : l₂ ≤ h₂
  order₃ : l₃ ≤ h₃

namespace Box

variable {w : Box}

/-- The observations may vary independently, but must share all model parameters. -/
def Feasible (w : Box) (z : ℝ) : Prop :=
  ∃ p q r i u, Model p q r i u z ∧ w.l₁ ≤ p ∧ p ≤ w.h₁ ∧ w.l₂ ≤ q ∧
    q ≤ w.h₂ ∧ w.l₃ ≤ r ∧ r ≤ w.h₃

/-- The strict and weak inequalities obtained by projecting the observation box to z. -/
structure Cuts (w : Box) (z : ℝ) : Prop where
  lower : 2 ≤ z
  upper : z ≤ 3
  first : 0 < w.h₁
  next : w.l₁ < w.h₂
  last : max w.l₁ w.l₂ < w.h₃
  growth : w.l₂ ≤ (z+1)*w.h₁
  fromFirst : w.l₃ ≤ z^2*w.h₁
  fromSecond : (z+1)*w.l₃ ≤ z^2*w.h₂
  fromBoth : w.l₃ ≤ predict (slope z) w.l₁ w.h₂
  ceiling : w.h₁ < w.l₂ → predict (slope z) w.h₁ w.l₂ ≤ w.h₃

private lemma predict_le {s p' q' : ℝ} (hs : 1 ≤ s) (hp : p' ≤ p) (hq : q ≤ q') :
    predict s p q ≤ predict s p' q' := by
  unfold predict
  linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ s by linarith only [hs]),
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs)]

private lemma necessary_cuts (hf : w.Feasible z) : w.Cuts z := by
  obtain ⟨p, q, r, i, u, h, lp, ph, lq, qh, lr, rh⟩ := hf
  have hz : 0 < z := by linarith only [h.lower]
  have h1 : 0 ≤ z+1 := by linarith only [hz]
  have he : 0 < z^2-z-1 := by nlinarith only [h.lower]
  have hq : p < q := sub_pos.mp (h.gap.symm ▸ mul_pos hz h.inc)
  have hr : q < r := by
    rw [h.second, h.third]
    linarith only [mul_pos he h.inc]
  have hs : 1 ≤ slope z := by linarith only [(slope_bounds h.lower h.upper).1]
  refine ⟨h.lower, h.upper, by linarith only [h.first, h.init, h.inc, ph],
    lp.trans_lt (hq.trans_le qh), (max_lt (lp.trans_lt (hq.trans hr)) (lq.trans_lt hr)).trans_le rh,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply lq.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left ph h1)
    rw [h.first, h.second]
    linarith only [mul_nonneg hz.le h.init]
  · apply lr.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left ph (sq_nonneg z))
    rw [h.first, h.third]
    linarith only [mul_nonneg (show 0 ≤ z^2-1 by linarith only [hz, he]) h.init]
  · apply (mul_le_mul_of_nonneg_left lr h1).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left qh (sq_nonneg z))
    rw [h.second, h.third]
    linarith only [mul_nonneg he.le h.init]
  · apply lr.trans
    rw [← h.predict_eq]
    exact predict_le hs lp qh
  · intro _
    apply le_trans _ rh
    rw [← h.predict_eq]
    exact predict_le hs ph lq

private structure Pair (w : Box) (z p q : ℝ) : Prop where
  loFirst : w.l₁ ≤ p
  hiFirst : p ≤ w.h₁
  loSecond : w.l₂ ≤ q
  hiSecond : q ≤ w.h₂
  cap : q ≤ (z+1)*p

private lemma predict_on_cap (hz : 0 < z) (p : ℝ) :
    predict (slope z) p ((z+1)*p) = z^2*p := by
  unfold predict
  rw [show (z+1)*p-p = z*p by ring, ← mul_assoc, slope_mul hz]
  ring

private lemma high_pair (h : w.Cuts z) :
    ∃ p q, Pair w z p q ∧ p < q ∧ w.l₃ ≤ predict (slope z) p q := by
  have hz : 0 < z := by linarith only [h.lower]
  have hb : 0 < z+1 := by linarith only [hz]
  let v := w.h₂/(z+1)
  have hv : w.h₂ = (z+1)*v := (mul_div_cancel₀ w.h₂ hb.ne').symm
  rcases le_total w.h₁ v with hx | hx
  · have hcap : (z+1)*w.h₁ ≤ w.h₂ := by
      exact (mul_le_mul_of_nonneg_left hx hb.le).trans_eq hv.symm
    refine ⟨w.h₁, (z+1)*w.h₁, ⟨w.order₁, le_rfl, h.growth, hcap, le_rfl⟩, ?_, ?_⟩
    · linarith only [mul_pos hz h.first]
    · rw [predict_on_cap hz]
      exact h.fromFirst
  rcases le_total v w.l₁ with hl | hl
  · have hcap : w.h₂ ≤ (z+1)*w.l₁ :=
      hv.le.trans (mul_le_mul_of_nonneg_left hl hb.le)
    exact ⟨w.l₁, w.h₂, ⟨le_rfl, w.order₁, w.order₂, le_rfl, hcap⟩, h.next, h.fromBoth⟩
  refine ⟨v, w.h₂, ⟨hl, hx, w.order₂, le_rfl, hv.le⟩, ?_, ?_⟩
  · have hv' : 0 < v := div_pos (w.nonneg₁.trans_lt h.next) hb
    linarith only [hv, mul_pos hz hv']
  · rw [hv, predict_on_cap hz]
    apply (mul_le_mul_iff_right₀ hb).mp
    have he := h.fromSecond
    rw [hv] at he
    linarith only [he]

private lemma low_pair (h : w.Cuts z) :
    ∃ p q, Pair w z p q ∧ p ≤ q ∧ predict (slope z) p q ≤ w.h₃ ∧
      (predict (slope z) p q = w.h₃ → p < q) := by
  rcases lt_or_ge w.h₁ w.l₂ with hb | hb
  · exact ⟨w.h₁, w.l₂, ⟨w.order₁, le_rfl, le_rfl, w.order₂, h.growth⟩,
      hb.le, h.ceiling hb, fun _ => hb⟩
  let a := max w.l₁ w.l₂
  have hp : 0 ≤ a := w.nonneg₁.trans (le_max_left _ _)
  have hz : 0 ≤ z := by linarith only [h.lower]
  have ha : predict (slope z) a a < w.h₃ := by
    simpa only [predict, sub_self, mul_zero, add_zero] using h.last
  exact ⟨a, a, ⟨le_max_left _ _, max_le w.order₁ hb, le_max_right _ _,
    max_le h.next.le w.order₂, by linarith only [mul_nonneg hz hp]⟩, le_rfl, ha.le,
    fun he => (ha.ne he).elim⟩

private def mix (t x y : ℝ) : ℝ := (1-t)*x + t*y

private lemma mix_le {a b c d t : ℝ} (ht : 0 < t) (hu : t < 1) (hac : a ≤ c) (hbd : b ≤ d) :
    mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr hu.le))
    (mul_le_mul_of_nonneg_left hbd ht.le)

private lemma mix_const (t a : ℝ) : mix t a a = a := by unfold mix; ring

private lemma Pair.mix_pair {a b c d t : ℝ} (h : Pair w z a b) (h' : Pair w z c d)
    (ht : 0 < t) (hu : t < 1) : Pair w z (mix t a c) (mix t b d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (mix_const t w.l₁).symm.le.trans (mix_le ht hu h.loFirst h'.loFirst)
  · exact (mix_le ht hu h.hiFirst h'.hiFirst).trans_eq (mix_const _ _)
  · exact (mix_const t w.l₂).symm.le.trans (mix_le ht hu h.loSecond h'.loSecond)
  · exact (mix_le ht hu h.hiSecond h'.hiSecond).trans_eq (mix_const _ _)
  · apply (mix_le ht hu h.cap h'.cap).trans_eq
    unfold mix
    ring

private lemma choose_pair (h : w.Cuts z) :
    ∃ p q, Pair w z p q ∧ p < q ∧ w.l₃ ≤ predict (slope z) p q ∧
      predict (slope z) p q ≤ w.h₃ := by
  obtain ⟨c, d, high, hcd, hc⟩ := high_pair h
  rcases le_or_gt (predict (slope z) c d) w.h₃ with hhi | hhi
  · exact ⟨c, d, high, hcd, hc, hhi⟩
  obtain ⟨a, b, low, hab, ha, had⟩ := low_pair h
  rcases ha.eq_or_lt with hlo | hlo
  · exact ⟨a, b, low, had hlo, w.order₃.trans_eq hlo.symm, hlo.le⟩
  let x := predict (slope z) a b
  let y := predict (slope z) c d
  let t := (w.h₃-x)/(y-x)
  have hyx : 0 < y-x := sub_pos.mpr (hlo.trans hhi)
  have ht : 0 < t := div_pos (sub_pos.mpr hlo) hyx
  have hu : t < 1 := (div_lt_one hyx).mpr (sub_lt_sub_right hhi x)
  have he : predict (slope z) (mix t a c) (mix t b d) = w.h₃ := by
    calc
      _ = x + t*(y-x) := by unfold x y predict mix; ring
      _ = _ := by rw [show t*(y-x) = w.h₃-x from div_mul_cancel₀ _ hyx.ne']; ring
  exact ⟨_, _, low.mix_pair high ht hu,
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hu.le))
      (mul_lt_mul_of_pos_left hcd ht), w.order₃.trans_eq he.symm, he.le⟩

/-- Projection onto z is exact even with overlapping boxes and strict positivity of u. -/
theorem feasible_iff : w.Feasible z ↔ w.Cuts z := by
  refine ⟨necessary_cuts, fun h => ?_⟩
  obtain ⟨p, q, hp, hd, hr, hr'⟩ := choose_pair h
  exact ⟨p, q, predict (slope z) p q, _, _, of_pair h.lower h.upper hd hp.cap,
    hp.loFirst, hp.hiFirst, hp.loSecond, hp.hiSecond, hr, hr'⟩

/-- Larger quadratic root, used for the two terms that involve reading two. -/
def rootPlus (a b : ℝ) : ℝ := (a + Real.sqrt (a^2 + 4*b))/2

/-- The lower endpoint after imposing the first two growth caps and the third-reading bound. -/
def lowerEndpoint (w : Box) : ℝ :=
  max 2 (max (w.l₂ / w.h₁ - 1)
    (max (Real.sqrt (w.l₃ / w.h₁))
      (max (rootPlus (w.l₃ / w.h₂) (w.l₃ / w.h₂))
        (decode ((w.l₃ - w.l₁) / (w.h₂ - w.l₁))))))

/-- When the first two boxes overlap, no additional upper bound is needed. -/
def upperEndpoint (w : Box) : ℝ :=
  if w.h₁ < w.l₂ then min 3 (decode ((w.h₃ - w.h₁) / (w.l₂ - w.h₁))) else 3

private lemma root_le {a b : ℝ} (hz : 0 < z) (hb : 0 ≤ b) :
    rootPlus a b ≤ z ↔ a*z+b ≤ z^2 := by
  have hm : rootPlus a b ≤ z ↔ Real.sqrt (a^2 + 4*b) ≤ 2*z-a := by
    unfold rootPlus
    constructor <;> intro h <;> linarith only [h]
  rw [hm, Real.sqrt_le_iff]
  constructor
  · rintro ⟨_, h⟩
    linarith only [h]
  · intro h
    have ha : a ≤ z := (mul_le_mul_iff_left₀ hz).mp (by linarith only [hb, h])
    exact ⟨by linarith only [ha, hz], by linarith only [h]⟩

private lemma decode_le {s : ℝ} (hz : 0 < z) : decode s ≤ z ↔ s ≤ slope z := by
  have hh : s ≤ slope z ↔ s*z ≤ slope z*z := (mul_le_mul_iff_left₀ hz).symm
  rw [hh, slope_mul hz]
  have hm : decode s = rootPlus s 1 := by simp only [decode, rootPlus, mul_one]
  rw [hm, root_le hz (by norm_num)]
  constructor <;> intro h <;> linarith only [h]

private lemma le_decode {s : ℝ} (hz : 0 < z) : z ≤ decode s ↔ slope z ≤ s := by
  have hm : z ≤ decode s ↔ 2*z-s ≤ Real.sqrt (s^2+4) := by
    unfold decode
    constructor <;> intro h <;> linarith only [h]
  have hh : slope z ≤ s ↔ slope z*z ≤ s*z := (mul_le_mul_iff_left₀ hz).symm
  rw [hm, hh, slope_mul hz]
  rcases le_total 0 (2*z-s) with ha | ha
  · rw [Real.le_sqrt ha (by positivity)]
    constructor <;> intro h <;> linarith only [h]
  · exact iff_of_true (ha.trans (Real.sqrt_nonneg _))
      (by linarith only [mul_le_mul_of_nonneg_right ha hz.le, sq_nonneg z])

private lemma lower_terms (ha : 0 < w.h₁) (hb : w.l₁ < w.h₂) (hz : 0 < z) :
    w.lowerEndpoint ≤ z ↔ 2 ≤ z ∧ w.l₂ ≤ (z+1)*w.h₁ ∧ w.l₃ ≤ z^2*w.h₁ ∧
      (z+1)*w.l₃ ≤ z^2*w.h₂ ∧ w.l₃ ≤ predict (slope z) w.l₁ w.h₂ := by
  have hc := w.nonneg₁.trans_lt hb
  have hstep : w.l₃/w.h₂*z + w.l₃/w.h₂ = (z+1)*w.l₃/w.h₂ := by ring
  simp only [lowerEndpoint, max_le_iff, sub_le_iff_le_add, div_le_iff₀ ha,
    Real.sqrt_le_iff, and_iff_right hz.le, root_le hz (div_nonneg w.nonneg₃ hc.le),
    hstep, div_le_iff₀ hc, decode_le hz, div_le_iff₀ (sub_pos.mpr hb)]
  rw [predict, add_comm w.l₁]

private lemma upper_terms (hz : 0 < z) :
    z ≤ w.upperEndpoint ↔ z ≤ 3 ∧
      (w.h₁ < w.l₂ → predict (slope z) w.h₁ w.l₂ ≤ w.h₃) := by
  by_cases ha : w.h₁ < w.l₂
  · rw [upperEndpoint, ite_eq_left ha, le_min_iff, le_decode hz, le_div_iff₀ (sub_pos.mpr ha)]
    apply and_congr_right
    intro _
    unfold predict
    exact ⟨fun h _ => by linarith only [h], fun h => by linarith only [h ha]⟩
  · rw [upperEndpoint, ite_eq_right ha]
    exact ⟨fun h => ⟨h, fun ha' => (ha ha').elim⟩, fun h => h.1⟩

/-- Exact radical endpoints, also valid for singletons and reversed (empty) intervals. -/
theorem interval_iff :
    w.Feasible z ↔ 0 < w.h₁ ∧ w.l₁ < w.h₂ ∧ max w.l₁ w.l₂ < w.h₃ ∧
      w.lowerEndpoint ≤ z ∧ z ≤ w.upperEndpoint := by
  rw [feasible_iff]
  constructor
  · intro h
    have hz : 0 < z := by linarith only [h.lower]
    exact ⟨h.first, h.next, h.last, (lower_terms h.first h.next hz).mpr
      ⟨h.lower, h.growth, h.fromFirst, h.fromSecond, h.fromBoth⟩,
      (upper_terms hz).mpr ⟨h.upper, h.ceiling⟩⟩
  · rintro ⟨ha, hb, hc, hl, hu⟩
    have h2 : 2 ≤ z := (max_le_iff.mp hl).1
    have hz : 0 < z := by linarith only [h2]
    obtain ⟨_, hg, h₁, h₂, h₃⟩ := (lower_terms ha hb hz).mp hl
    obtain ⟨h3, h₄⟩ := (upper_terms hz).mp hu
    exact ⟨h2, h3, ha, hb, hc, hg, h₁, h₂, h₃, h₄⟩

end Box

end

end ThermalInversion

#print axioms ThermalInversion.reconstruction
#print axioms ThermalInversion.unique
#print axioms ThermalInversion.boundary
#print axioms ThermalInversion.consistent_iff
#print axioms ThermalInversion.angle_iff
#print axioms ThermalInversion.profile_iff
#print axioms ThermalInversion.Box.feasible_iff
#print axioms ThermalInversion.Box.interval_iff
