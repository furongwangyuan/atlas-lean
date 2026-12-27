import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment identification under uncertain thinning efficiency

The observed mean and variance are M and V. The source mean and variance
are m and v. The model imposes nonnegativity and the two thinning equations
only. It does not assert existence of a count distribution for arbitrary
real moment pairs.
-/

namespace CountingBounds

open Set

noncomputable section

variable {l h M V p m v f : ℝ}

/-- A known closed efficiency interval inside (0,1]. -/
structure Window (l h : ℝ) : Prop where
  pos : 0 < l
  ordered : l ≤ h
  cap : h ≤ 1

/-- The two moment equations with nonnegative source moments. -/
structure Fits (l h M V p m v : ℝ) : Prop where
  low : l ≤ p
  high : p ≤ h
  mean_nonneg : 0 ≤ m
  variance_nonneg : 0 ≤ v
  mean : M = p*m
  variance : V = p^2*v + p*(1-p)*m

/-- The constraint on source variance can raise the lower efficiency endpoint. -/
def lower (l M V : ℝ) : ℝ := max l (1-V/M)

/-- Source mean determined by one candidate efficiency. -/
def sourceMean (M p : ℝ) : ℝ := M/p

/-- Source variance determined by one candidate efficiency. -/
def sourceVariance (M V p : ℝ) : ℝ := (V-(1-p)*M)/p^2

/-- The source Fano factor as an affine function of the source mean. -/
def line (M V m : ℝ) : ℝ := 1 + (V-M)*m/M^2

/-- The source Fano factor as a function of efficiency when the mean is positive. -/
def fanoAt (M V p : ℝ) : ℝ := 1 + (V/M-1)/p

private lemma lower_pos (hw : Window l h) : 0 < lower l M V :=
  hw.pos.trans_le (le_max_left _ _)

private lemma lower_le (hM : 0 < M) :
    lower l M V ≤ p ↔ l ≤ p ∧ (1-p)*M ≤ V := by
  rw [lower, max_le_iff, sub_le_comm, le_div_iff₀ hM]

private lemma recover (hp : 0 < p) :
    M = p*m ∧ V = p^2*v + p*(1-p)*m ↔ m = sourceMean M p ∧ v = sourceVariance M V p := by
  rw [sourceMean,sourceVariance,eq_div_iff hp.ne',eq_div_iff (pow_ne_zero 2 hp.ne')]
  constructor
  · rintro ⟨hm,hv⟩
    rw [hm]
    exact ⟨mul_comm _ _, by linarith only [hv]⟩
  · rintro ⟨hm,hv⟩
    rw [← hm] at hv ⊢
    exact ⟨mul_comm _ _, by linarith only [hv]⟩

/-- Complete identification at fixed efficiency. The variance restriction is
equivalent to raising the efficiency floor to the maximum of two lower bounds. -/
theorem fixed_iff (hw : Window l h) (hM : 0 < M) :
    Fits l h M V p m v ↔ p ∈ Icc (lower l M V) h ∧
      m = sourceMean M p ∧ v = sourceVariance M V p := by
  constructor
  · intro hf
    have hp := hw.pos.trans_le hf.low
    have hV : (1-p)*M ≤ V := by
      rw [hf.mean,hf.variance]
      linarith only [mul_nonneg (sq_nonneg p) hf.variance_nonneg]
    exact ⟨⟨(lower_le hM).mpr ⟨hf.low,hV⟩,hf.high⟩,(recover hp).mp ⟨hf.mean,hf.variance⟩⟩
  · rintro ⟨⟨hl,hu⟩,hm,hv⟩
    obtain ⟨ha,hb⟩ := (lower_le hM).mp hl
    have hp := hw.pos.trans_le ha
    obtain ⟨hm',hv'⟩ := (recover hp).mpr ⟨hm,hv⟩
    exact ⟨ha,hu,by rw [hm,sourceMean]; positivity,
      by rw [hv,sourceVariance]; exact div_nonneg (sub_nonneg.mpr hb) (sq_nonneg _),hm',hv'⟩

/-- Each efficiency in the corrected interval admits a witness, including either endpoint. -/
theorem efficiency_iff (hw : Window l h) (hM : 0 < M) :
    (∃ m v, Fits l h M V p m v) ↔ p ∈ Icc (lower l M V) h := by
  constructor
  · rintro ⟨m,v,hf⟩
    exact ((fixed_iff hw hM).mp hf).1
  · intro hp
    exact ⟨_,_,(fixed_iff hw hM).mpr ⟨hp,rfl,rfl⟩⟩

/-- The data are consistent exactly when the largest efficiency allows nonnegative variance. -/
theorem consistent_iff (hw : Window l h) (hM : 0 < M) :
    (∃ p m v, Fits l h M V p m v) ↔ (1-h)*M ≤ V := by
  constructor
  · rintro ⟨p,m,v,hf⟩
    obtain ⟨hl,hu⟩ := (efficiency_iff hw hM).mp ⟨m,v,hf⟩
    exact ((lower_le hM).mp (hl.trans hu)).2
  · intro hv
    exact ⟨h,(efficiency_iff hw hM).mpr ⟨(lower_le hM).mpr ⟨hw.ordered,hv⟩,le_rfl⟩⟩

/-- The sharp source mean interval is an exact projection, even when empty or a singleton. -/
theorem mean_range_iff (hw : Window l h) (hM : 0 < M) :
    (∃ p v, Fits l h M V p m v) ↔ m ∈ Icc (M/h) (M/lower l M V) := by
  have hlo := lower_pos (M := M) (V := V) hw
  have hhi := hw.pos.trans_le hw.ordered
  constructor
  · rintro ⟨p,v,hf⟩
    obtain ⟨⟨hl,hu⟩,hm,_⟩ := (fixed_iff hw hM).mp hf
    rw [hm,sourceMean]
    exact ⟨div_le_div_of_nonneg_left hM.le (hlo.trans_le hl) hu,
      div_le_div_of_nonneg_left hM.le hlo hl⟩
  · rintro ⟨hl,hu⟩
    have hm := (div_pos hM hhi).trans_le hl
    have ha : lower l M V ≤ M/m := by
      rw [le_div_iff₀ hm,mul_comm]
      exact (le_div_iff₀ hlo).mp hu
    have hb : M/m ≤ h := by
      rw [div_le_iff₀ hm,mul_comm]
      exact (div_le_iff₀ hhi).mp hl
    have he : m = sourceMean M (M/m) := by unfold sourceMean; field_simp
    exact ⟨M/m,_,(fixed_iff hw hM).mpr ⟨⟨ha,hb⟩,he,rfl⟩⟩

/-- The two apparent unknowns are related by an exact affine equation. -/
theorem fano_line (hw : Window l h) (hM : 0 < M) (hf : Fits l h M V p m v) :
    v/m = line M V m := by
  have hp := hw.pos.trans_le hf.low
  have hm : 0 < m := by rw [((fixed_iff hw hM).mp hf).2.1,sourceMean]; positivity
  rw [line,hf.mean,hf.variance]
  field_simp
  ring

/-- Parametrizing the affine equation by efficiency gives the usual thinning formula. -/
theorem line_at (hM : 0 < M) (hp : 0 < p) : line M V (M/p) = fanoAt M V p := by
  unfold line fanoAt
  field_simp

/-- Exact joint identified set. Varying the mean and Fano factor independently
would in general include pairs that do not solve the two moment equations. -/
theorem joint_iff (hw : Window l h) (hM : 0 < M) :
    (∃ p v, Fits l h M V p m v ∧ v/m = f) ↔
    m ∈ Icc (M/h) (M/lower l M V) ∧ f = line M V m := by
  constructor
  · rintro ⟨p,v,hf,he⟩
    exact ⟨(mean_range_iff hw hM).mp ⟨p,v,hf⟩,he.symm.trans (fano_line hw hM hf)⟩
  · rintro ⟨hm,rfl⟩
    obtain ⟨p,v,hf⟩ := (mean_range_iff hw hM).mpr hm
    exact ⟨p,v,hf,fano_line hw hM hf⟩

private lemma line_mono (hv : M ≤ V) : Monotone (line M V) := by
  intro a b hab
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hv)) (sq_nonneg _))

private lemma line_anti (hv : V ≤ M) : Antitone (line M V) := by
  intro a b hab
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left hab (sub_nonpos.mpr hv)) (sq_nonneg _))

/-- The Fano interval has no gaps. Its endpoints are written in either order.
The feasibility guard is essential when the corrected efficiency interval is empty. -/
theorem fano_range_iff (hw : Window l h) (hM : 0 < M) :
    (∃ p m v, Fits l h M V p m v ∧ v/m = f) ↔
    (1-h)*M ≤ V ∧ f ∈ uIcc (fanoAt M V h) (fanoAt M V (lower l M V)) := by
  have hlo := lower_pos (M := M) (V := V) hw
  have hhi := hw.pos.trans_le hw.ordered
  rw [← line_at hM hhi, ← line_at hM hlo]
  constructor
  · rintro ⟨p,m,v,hf,he⟩
    obtain ⟨⟨hl,hu⟩,hline⟩ := (joint_iff hw hM).mp ⟨p,v,hf,he⟩
    refine ⟨(consistent_iff hw hM).mp ⟨p,m,v,hf⟩,?_⟩
    rw [hline]
    rcases le_total M V with hv | hv
    · exact mem_uIcc_of_le (line_mono hv hl) (line_mono hv hu)
    · exact mem_uIcc_of_ge (line_anti hv hu) (line_anti hv hl)
  · rintro ⟨hv,hf⟩
    have ho := div_le_div_of_nonneg_left hM.le hlo ((lower_le hM).mpr ⟨hw.ordered,hv⟩)
    have hc : Continuous (line M V) := by unfold line; fun_prop
    obtain ⟨m,hm,he⟩ := intermediate_value_uIcc hc.continuousOn hf
    rw [uIcc_of_le ho] at hm
    obtain ⟨p,v,h⟩ := (joint_iff hw hM).mpr ⟨hm,he.symm⟩
    exact ⟨p,m,v,h⟩

/-- Above equidispersion the smallest Fano factor occurs at the largest efficiency. -/
theorem fano_above (hw : Window l h) (hM : 0 < M) (hv : M ≤ V) :
    (∃ p m v, Fits l h M V p m v ∧ v/m = f) ↔
      f ∈ Icc (fanoAt M V h) (fanoAt M V l) := by
  have hp := hw.pos.trans_le hw.ordered
  have hc := (mul_le_mul_of_nonneg_right (sub_le_self 1 hp.le) hM.le).trans
    ((one_mul M).le.trans hv)
  have hl : lower l M V = l := by
    apply le_antisymm _ (le_max_left _ _)
    exact (lower_le hM).mpr ⟨le_rfl, (mul_le_mul_of_nonneg_right
      (sub_le_self 1 hw.pos.le) hM.le).trans ((one_mul M).le.trans hv)⟩
  have hline := line_mono hv (div_le_div_of_nonneg_left hM.le hw.pos hw.ordered)
  rw [line_at hM hp, line_at hM hw.pos] at hline
  rw [fano_range_iff hw hM, hl, uIcc_of_le hline, and_iff_right hc]

/-- Below equidispersion the endpoint ordering reverses, including a possible zero. -/
theorem fano_below (hw : Window l h) (hM : 0 < M) (hv : V ≤ M) (hc : (1-h)*M ≤ V) :
    (∃ p m v, Fits l h M V p m v ∧ v/m = f) ↔
      f ∈ Icc (fanoAt M V (lower l M V)) (fanoAt M V h) := by
  have hlo := lower_pos (M := M) (V := V) hw
  have ho := div_le_div_of_nonneg_left hM.le hlo ((lower_le hM).mpr ⟨hw.ordered,hc⟩)
  have hline := line_anti hv ho
  rw [line_at hM (hw.pos.trans_le hw.ordered), line_at hM hlo] at hline
  rw [fano_range_iff hw hM, uIcc_of_ge hline, and_iff_right hc]

/-- Equidispersion pins the Fano factor to one for all admissible efficiencies. -/
theorem equidispersed (hw : Window l h) (hM : 0 < M) :
    (∃ p m v, Fits l h M M p m v ∧ v/m = f) ↔ f = 1 := by
  rw [fano_above hw hM le_rfl]
  simp [fanoAt,hM.ne']

/-- The moment equations exclude any negative measured mean or variance. -/
theorem observed_nonneg (hw : Window l h) (hf : Fits l h M V p m v) :
    0 ≤ M ∧ 0 ≤ V := by
  have hp := hw.pos.trans_le hf.low
  have hu := sub_nonneg.mpr (hf.high.trans hw.cap)
  rw [hf.mean,hf.variance]
  exact ⟨mul_nonneg hp.le hf.mean_nonneg, add_nonneg (mul_nonneg (sq_nonneg _) hf.variance_nonneg)
    (mul_nonneg (mul_nonneg hp.le hu) hf.mean_nonneg)⟩

/-- A zero source variance occurs precisely when the data can be explained
entirely by the thinning contribution. -/
theorem zero_variance_iff (hw : Window l h) (hM : 0 < M) :
    (∃ p m, Fits l h M V p m 0) ↔ (1-h)*M ≤ V ∧ V ≤ (1-l)*M := by
  constructor
  · rintro ⟨p,m,hf⟩
    have he : V = (1-p)*M := by rw [hf.variance,hf.mean]; ring
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_right (sub_le_sub_left hf.high _) hM.le,
      mul_le_mul_of_nonneg_right (sub_le_sub_left hf.low _) hM.le⟩
  · rintro ⟨ha,hb⟩
    let q := 1-V/M
    have he : (1-q)*M = V := by unfold q; field_simp; ring
    have hl : l ≤ q := by
      unfold q
      rw [le_sub_comm, div_le_iff₀ hM]
      exact hb
    have hu : q ≤ h := by
      unfold q
      rw [sub_le_comm, le_div_iff₀ hM]
      exact ha
    refine ⟨q,_,(fixed_iff hw hM).mpr ⟨⟨(lower_le hM).mpr ⟨hl,he.le⟩,hu⟩,rfl,?_⟩⟩
    rw [sourceVariance,he,sub_self,zero_div]

/-- With positive measured mean and zero measured variance, only perfect
efficiency and a deterministic source solve the equations. -/
theorem measured_zero_variance (hw : Window l h) (hM : 0 < M) :
    Fits l h M 0 p m v ↔ h = 1 ∧ p = 1 ∧ m = M ∧ v = 0 := by
  have hl : lower l M 0 = 1 := by
    rw [lower,zero_div,sub_zero,max_eq_right (hw.ordered.trans hw.cap)]
  rw [fixed_iff hw hM, hl]
  constructor
  · rintro ⟨⟨ha,hb⟩,hm,hv⟩
    have he := le_antisymm (hb.trans hw.cap) ha
    refine ⟨le_antisymm hw.cap (ha.trans hb),he,?_,?_⟩
    · simpa [sourceMean,he] using hm
    · simpa [sourceVariance,he] using hv
  · rintro ⟨hh,hp,hm,hv⟩
    simp [hh,hp,hm,hv,sourceMean,sourceVariance]

/-- At zero measured mean the algebraic moment relaxation forces m = 0.
Division by m is not used. Nonnegative v is still free through V = p²v. -/
theorem zero_mean_iff (hw : Window l h) :
    Fits l h 0 V p m v ↔ p ∈ Icc l h ∧ m = 0 ∧ 0 ≤ V ∧ v = V/p^2 := by
  constructor
  · intro hf
    have hp := hw.pos.trans_le hf.low
    have he := (recover hp).mp ⟨hf.mean,hf.variance⟩
    simp only [sourceMean,sourceVariance,zero_div,mul_zero,sub_zero] at he
    exact ⟨⟨hf.low,hf.high⟩,he.1,(observed_nonneg hw hf).2,he.2⟩
  · rintro ⟨⟨hl,hu⟩,rfl,hv,rfl⟩
    have hp := hw.pos.trans_le hl
    refine ⟨hl,hu,le_rfl,div_nonneg hv (sq_nonneg _),by ring,?_⟩
    rw [mul_zero,add_zero,mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')]

/-- Adding the necessary zero-mean implication for nonnegative counts forces
zero observed variance and leaves the entire efficiency window possible. -/
theorem zero_counts_iff (hw : Window l h) :
    (∃ m v, Fits l h 0 V p m v ∧ (m = 0 → v = 0)) ↔ p ∈ Icc l h ∧ V = 0 := by
  constructor
  · rintro ⟨m,v,hf,hz⟩
    obtain ⟨hp,hm,_⟩ := (zero_mean_iff hw).mp hf
    exact ⟨hp,by rw [hf.variance,hz hm,hm]; ring⟩
  · rintro ⟨hp,rfl⟩
    exact ⟨0,0,(zero_mean_iff hw).mpr ⟨hp,rfl,le_rfl,by simp⟩,fun _ => rfl⟩

/-- A single feasibility test for the relaxed moment problem, including M = 0. -/
theorem all_data_iff (hw : Window l h) :
    (∃ p m v, Fits l h M V p m v) ↔ 0 ≤ M ∧ (1-h)*M ≤ V := by
  constructor
  · rintro ⟨p,m,v,hf⟩
    obtain ⟨hm,hv⟩ := observed_nonneg hw hf
    refine ⟨hm,?_⟩
    rcases hm.eq_or_lt with he | he
    · rw [← he,mul_zero]
      exact hv
    · exact (consistent_iff hw he).mp ⟨p,m,v,hf⟩
  · rintro ⟨hm,hv⟩
    rcases hm.eq_or_lt with he | he
    · subst M
      rw [mul_zero] at hv
      exact ⟨l,0,V/l^2,(zero_mean_iff hw).mpr ⟨⟨le_rfl,hw.ordered⟩,rfl,hv,rfl⟩⟩
    · exact (consistent_iff hw he).mpr hv

/-- Apart from a known efficiency, point identification occurs exactly when
the observed variance saturates its feasibility bound. -/
theorem unique_efficiency_iff (hw : Window l h) (hM : 0 < M) :
    (∃! p, ∃ m v, Fits l h M V p m v) ↔
      (1-h)*M ≤ V ∧ (l = h ∨ V = (1-h)*M) := by
  have he : lower l M V = h ↔ (1-h)*M ≤ V ∧ (l = h ∨ V = (1-h)*M) := by
    constructor
    · intro ht
      refine ⟨((lower_le hM).mp ht.le).2,?_⟩
      rcases le_total l (1-V/M) with h₁ | h₁
      · rw [lower,max_eq_right h₁] at ht
        right
        rw [← ht,sub_sub_cancel,div_mul_cancel₀ _ hM.ne']
      · rw [lower,max_eq_left h₁] at ht
        exact Or.inl ht
    · rintro ⟨hc,hb⟩
      refine le_antisymm ((lower_le hM).mpr ⟨hw.ordered,hc⟩) ?_
      rcases hb with hl | hv
      · exact hl.symm.trans_le (le_max_left _ _)
      · apply le_trans _ (le_max_right _ _)
        rw [le_sub_comm,div_le_iff₀ hM]
        exact hv.le
  rw [← he]
  constructor
  · intro hu
    obtain ⟨p,hp⟩ := hu.exists
    obtain ⟨hl,hh⟩ := (efficiency_iff hw hM).mp hp
    exact hu.unique ((efficiency_iff hw hM).mpr ⟨le_rfl,hl.trans hh⟩)
      ((efficiency_iff hw hM).mpr ⟨hl.trans hh,le_rfl⟩)
  · intro ht
    refine ⟨h,(efficiency_iff hw hM).mpr ⟨ht.le,le_rfl⟩,?_⟩
    intro p hp
    obtain ⟨hl,hh⟩ := (efficiency_iff hw hM).mp hp
    exact le_antisymm hh (ht.symm.trans_le hl)

/-- The Fano factor at a fitted source depends on efficiency through a single reciprocal. -/
theorem fano_at_fit (hw : Window l h) (hM : 0 < M) (hf : Fits l h M V p m v) :
    v/m = fanoAt M V p := by
  rw [fano_line hw hM hf, ((fixed_iff hw hM).mp hf).2.1, sourceMean,
    line_at hM (hw.pos.trans_le hf.low)]

/-- Two distinct fitted efficiencies can share the same Fano factor exactly
in the equidispersed case. -/
theorem equal_fano_iff {q n w : ℝ} (hw : Window l h) (hM : 0 < M)
    (ha : Fits l h M V p m v) (hb : Fits l h M V q n w) :
    v/m = w/n ↔ V = M ∨ p = q := by
  have hp := hw.pos.trans_le ha.low
  have hq := hw.pos.trans_le hb.low
  have he : V/M-1 = 0 ↔ V = M := by rw [sub_eq_zero,div_eq_iff hM.ne',one_mul]
  rw [fano_at_fit hw hM ha,fano_at_fit hw hM hb,fanoAt,fanoAt,add_right_inj,
    div_eq_div_iff hp.ne' hq.ne',← he]
  constructor
  · intro h
    by_cases hz : V/M-1 = 0
    · exact Or.inl hz
    · exact Or.inr (mul_left_cancel₀ hz h).symm
  · rintro (hz | hz)
    · rw [hz,zero_mul,zero_mul]
    · rw [hz]

end

end CountingBounds

#print axioms CountingBounds.fixed_iff
#print axioms CountingBounds.efficiency_iff
#print axioms CountingBounds.consistent_iff
#print axioms CountingBounds.mean_range_iff
#print axioms CountingBounds.fano_line
#print axioms CountingBounds.line_at
#print axioms CountingBounds.joint_iff
#print axioms CountingBounds.fano_range_iff
#print axioms CountingBounds.fano_above
#print axioms CountingBounds.fano_below
#print axioms CountingBounds.equidispersed
#print axioms CountingBounds.observed_nonneg
#print axioms CountingBounds.zero_variance_iff
#print axioms CountingBounds.measured_zero_variance
#print axioms CountingBounds.zero_mean_iff
#print axioms CountingBounds.zero_counts_iff
#print axioms CountingBounds.all_data_iff
#print axioms CountingBounds.unique_efficiency_iff
#print axioms CountingBounds.fano_at_fit
#print axioms CountingBounds.equal_fano_iff
