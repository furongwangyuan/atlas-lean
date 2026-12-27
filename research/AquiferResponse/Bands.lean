import Measurements

/-!
# Exact inverse image of two intervals of possible readings

For a candidate similarity coordinate, eliminate the unknown positive
amplitude. The resulting ratio bounds are necessary and sufficient. When the
intervals are disjoint in the right order both coordinate endpoints are
attained. When they overlap there is no positive lower endpoint.
-/

namespace TheisData

open TheisRatio Set PhyslibExt.EarthScience.Theis Filter Topology

noncomputable section

/-- A closed interval of positive readings, possibly a singleton. -/
structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  ord : lo ≤ hi

variable (g : Geometry) (A B : Band) {Q u q : ℝ}

theorem hi_pos : 0 < A.hi := A.pos.trans_le A.ord

/-- Joint feasibility with the similarity coordinate held fixed. -/
def possible (Q u : ℝ) : Prop :=
  ∃ p : ℝ × ℝ, ∃ a ∈ Icc A.lo A.hi, ∃ b ∈ Icc B.lo B.hi,
    fits g Q a b p ∧ coord g p = u

/-- A linear slice of a box of readings. A constructive witness is the
smallest first reading consistent with the lower limits. -/
theorem slice (hq : 0 < q) :
    (∃ a ∈ Icc A.lo A.hi, a * q ∈ Icc B.lo B.hi) ↔
      q ∈ Icc (B.lo / A.hi) (B.hi / A.lo) := by
  rw [mem_Icc, div_le_iff₀ (hi_pos A), le_div_iff₀ A.pos]
  constructor
  · rintro ⟨a, ⟨ha, ha'⟩, h, h'⟩
    rw [mul_comm q, mul_comm q]
    exact ⟨h.trans (mul_le_mul_of_nonneg_right ha' hq.le),
      (mul_le_mul_of_nonneg_right ha hq.le).trans h'⟩
  rintro ⟨h, h'⟩
  rw [mul_comm q] at h h'
  refine ⟨max A.lo (B.lo / q), ⟨le_max_left _ _, max_le A.ord ((div_le_iff₀ hq).mpr h)⟩,
    (div_le_iff₀ hq).mp (le_max_right _ _), ?_⟩
  exact (le_div_iff₀ hq).mp (max_le ((le_div_iff₀ hq).mpr h')
    (div_le_div_of_nonneg_right B.ord hq.le))

theorem possible_iff (hQ : 0 < Q) :
    possible g A B Q u ↔ 0 < u ∧ ratio g.k u ∈ Icc (B.lo / A.hi) (B.hi / A.lo) := by
  constructor
  · rintro ⟨p, a, ha, b, hb, h, rfl⟩
    have hu := coord_pos g h.1
    refine ⟨hu, (slice A B (ratio_mem g.hk hu).1).mp ⟨a, ha, ?_⟩⟩
    rwa [← predict g h.1, h.2]
  rintro ⟨hu, h⟩
  obtain ⟨a, ha, hb⟩ := (slice A B (ratio_mem g.hk hu).1).mpr h
  obtain ⟨hp, hc⟩ := realize g hQ (A.pos.trans_le ha.1) hu
  exact ⟨_, a, ha, _, hb, ⟨hp, (predict g hp).trans (by rw [hc])⟩, hc⟩

theorem possible_some (hQ : 0 < Q) :
    (∃ u, possible g A B Q u) ↔ B.lo < A.hi := by
  constructor
  · rintro ⟨_, _, _, ha, _, hb, h, _⟩
    exact lt_of_le_of_lt hb.1 (lt_of_lt_of_le (ordered g hQ h).2 ha.2)
  intro h
  obtain ⟨p, hp, _⟩ := (identify g hQ).mpr ⟨B.pos, h⟩
  exact ⟨_, p, _, ⟨A.ord, le_rfl⟩, _, ⟨le_rfl, B.ord⟩, hp, rfl⟩

theorem greatest (hQ : 0 < Q) (h : B.lo < A.hi) :
    ∃ v, 0 < v ∧ ratio g.k v = B.lo / A.hi ∧
      IsGreatest {u | possible g A B Q u} v := by
  obtain ⟨p, hp, _⟩ := (identify g hQ).mpr ⟨B.pos, h⟩
  have hv := coord_pos g hp.1
  have he := read_ratio g (hi_pos A) hp
  refine ⟨coord g p, hv, he, ⟨p, _, ⟨A.ord, le_rfl⟩, _, ⟨le_rfl, B.ord⟩, hp, rfl⟩, ?_⟩
  intro u hu
  obtain ⟨h₁, h₂⟩ := (possible_iff g A B hQ).mp hu
  by_contra! hc
  exact (not_lt_of_ge h₂.1) ((strict_ratio g.hk hv h₁ hc).trans_eq he)

/-- Disjoint positive ranges in this order yield a closed interval. Its
endpoints use opposite corners of the data rectangle. -/
theorem closed_case (hQ : 0 < Q) (h : B.hi < A.lo) :
    ∃ l v, 0 < l ∧ l ≤ v ∧ ratio g.k l = B.hi / A.lo ∧
      ratio g.k v = B.lo / A.hi ∧ {u | possible g A B Q u} = Icc l v := by
  obtain ⟨v, hv, ev, hmax⟩ := greatest g A B hQ
    (lt_of_le_of_lt B.ord (lt_of_lt_of_le h A.ord))
  obtain ⟨p, hp, _⟩ := (identify g hQ).mpr ⟨hi_pos B, h⟩
  have hl := coord_pos g hp.1
  have el := read_ratio g A.pos hp
  have hlp : possible g A B Q (coord g p) :=
    ⟨p, _, ⟨le_rfl, A.ord⟩, _, ⟨B.ord, le_rfl⟩, hp, rfl⟩
  refine ⟨_, v, hl, hmax.2 hlp, el, ev, ?_⟩
  ext x
  rw [mem_ofPred_eq, possible_iff g A B hQ, ← el, ← ev, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨hx, hvx, hxl⟩
    exact ⟨((strict_ratio g.hk).le_iff_ge hx hl).mp hxl,
      ((strict_ratio g.hk).le_iff_ge hv hx).mp hvx⟩
  rintro ⟨hlx, hxv⟩
  have hx := hl.trans_le hlx
  exact ⟨hx, (strict_ratio g.hk).antitoneOn hx hv hxv,
    (strict_ratio g.hk).antitoneOn hl hx hlx⟩

/-- For overlapping readings with a feasible fit, the coordinate can be
arbitrarily close to zero but can never equal it. -/
theorem overlap_case (hQ : 0 < Q) (h : B.lo < A.hi) (ho : A.lo ≤ B.hi) :
    ∃ v, 0 < v ∧ ratio g.k v = B.lo / A.hi ∧
      {u | possible g A B Q u} = Ioc 0 v := by
  obtain ⟨v, hv, ev, hmax⟩ := greatest g A B hQ h
  refine ⟨v, hv, ev, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨((possible_iff g A B hQ).mp hx).1, hmax.2 hx⟩
  rintro ⟨hx, hxv⟩
  apply (possible_iff g A B hQ).mpr
  refine ⟨hx, ?_, (ratio_mem g.hk hx).2.le.trans ((one_le_div A.pos).mpr ho)⟩
  rw [← ev]
  exact (strict_ratio g.hk).antitoneOn hx hv hxv

/-- Transmissivities compatible with the entire box of readings. -/
def values (Q : ℝ) : Set ℝ :=
  {T | ∃ S, ∃ a ∈ Icc A.lo A.hi, ∃ b ∈ Icc B.lo B.hi, fits g Q a b (S, T)}

private theorem amplitude {p : ℝ × ℝ} {a : ℝ} (hQ : 0 < Q) (h : first g Q a p) :
    p.2 = Q * wellFunction (coord g p) / (4 * Real.pi * a) :=
  congrArg Prod.snd (reconstruct g h (first_pos g hQ h))

/-- A larger first reading and smaller second reading can only decrease T. -/
theorem comparison {p w : ℝ × ℝ} {a b c d : ℝ} (hQ : 0 < Q)
    (hp : fits g Q a b p) (hw : fits g Q c d w) (ha : c ≤ a) (hb : b ≤ d) :
    p.2 ≤ w.2 := by
  have ap := first_pos g hQ hp.1
  have cp := first_pos g hQ hw.1
  have up := coord_pos g hp.1
  have uw := coord_pos g hw.1
  have hle : coord g w ≤ coord g p := by
    apply ((strict_ratio g.hk).le_iff_ge up uw).mp
    change ratio g.k (coord g p) ≤ ratio g.k (coord g w)
    rw [read_ratio g ap hp, read_ratio g cp hw]
    exact div_le_div₀ (ordered g hQ hw).1.le hb cp ha
  have hW : wellFunction (coord g p) ≤ wellFunction (coord g w) := by
    rcases hle.eq_or_lt with e | e
    · exact le_of_eq (congrArg wellFunction e.symm)
    have hk := (one_lt_div uw).mpr e
    have er := (ratio_mem hk uw).2
    unfold ratio at er
    rw [div_mul_cancel₀ _ uw.ne', div_lt_one (well_pos uw)] at er
    exact er.le
  rw [amplitude g hQ hp.1, amplitude g hQ hw.1]
  have hπ := Real.pi_pos
  have hw' := well_pos uw
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hW hQ.le)
    (by positivity) (mul_le_mul_of_nonneg_left ha (by positivity))

theorem minimum (hQ : 0 < Q) (h : B.lo < A.hi) :
    ∃ p, fits g Q A.hi B.lo p ∧ IsLeast (values g A B Q) p.2 := by
  obtain ⟨p, hp, _⟩ := (identify g hQ).mpr ⟨B.pos, h⟩
  refine ⟨p, hp, ⟨p.1, _, ⟨A.ord, le_rfl⟩, _, ⟨le_rfl, B.ord⟩, hp⟩, ?_⟩
  rintro _ ⟨_, _, ha, _, hb, hw⟩
  exact comparison g hQ hp hw ha.2 hb.1

theorem maximum (hQ : 0 < Q) (h : B.hi < A.lo) :
    ∃ p, fits g Q A.lo B.hi p ∧ IsGreatest (values g A B Q) p.2 := by
  obtain ⟨p, hp, _⟩ := (identify g hQ).mpr ⟨hi_pos B, h⟩
  refine ⟨p, hp, ⟨p.1, _, ⟨le_rfl, A.ord⟩, _, ⟨B.ord, le_rfl⟩, hp⟩, ?_⟩
  rintro _ ⟨_, _, ha, _, hb, hw⟩
  exact comparison g hQ hw hp ha.1 hb.2

/-- Even touching bands can turn a finite upper bound for T into an
unbounded inverse problem, provided that a strict ordering remains feasible. -/
theorem unbounded (hQ : 0 < Q) (h : B.lo < A.hi) (ho : A.lo ≤ B.hi) :
    ¬ BddAbove (values g A B Q) := by
  obtain ⟨v, hv, _, ev⟩ := overlap_case g A B hQ h ho
  rintro ⟨M, hM⟩
  have near : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioc 0 v :=
    Ioc_mem_nhdsGT hv
  obtain ⟨x, hx, hl⟩ := (near.and (well_at_zero.eventually
    (eventually_gt_atTop (M * (4 * Real.pi * A.hi) / Q)))).exists
  rw [← ev] at hx
  obtain ⟨p, a, ha, b, hb, hp, hu⟩ := hx
  have hT : p.2 ≤ M := hM ⟨p.1, a, ha, b, hb, hp⟩
  have hpos := hp.1.2.1.trans_le hT
  have ap := first_pos g hQ hp.1
  have hπ := Real.pi_pos
  rw [amplitude g hQ hp.1, hu, div_le_iff₀ (by positivity : 0 < 4 * Real.pi * a)] at hT
  rw [div_lt_iff₀ hQ, mul_comm _ Q] at hl
  exact (not_lt_of_ge (hT.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha.2 (by positivity)) hpos.le))) hl

end

end TheisData

#print axioms TheisData.hi_pos
#print axioms TheisData.slice
#print axioms TheisData.possible_iff
#print axioms TheisData.possible_some
#print axioms TheisData.greatest
#print axioms TheisData.closed_case
#print axioms TheisData.overlap_case
#print axioms TheisData.comparison
#print axioms TheisData.minimum
#print axioms TheisData.maximum
#print axioms TheisData.unbounded
