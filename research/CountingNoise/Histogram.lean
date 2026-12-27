import Model

/-!
# A complete histogram with a continuum of possible efficiencies

The observed law is (1/6, 2/3, 1/6) on counts zero through two. The sharp
moment bound on efficiency remains exact even if the entire observed
generating polynomial is specified and the unknown finite source law has
no imposed upper support bound.
-/

namespace CountingHistogram

open CountingLattice CountingModel

noncomputable section

abbrev Law := List (ℕ × ℝ)

def pgf (w : Law) (z : ℝ) : ℝ := expect (fun k => z^k) w

def observed : Law := [(0,1/6), (1,2/3), (2,1/6)]

def edge : ℝ := (1 + Real.sqrt (1/3))/2

def inverseLaw (p : ℝ) : Law :=
  [(0,1 - 1/p + 1/(6*p^2)), (1,1/p - 1/(3*p^2)), (2,1/(6*p^2))]

def compatible (p : ℝ) : Prop :=
  ∃ w : Law, (∀ a ∈ w, 0 ≤ a.2) ∧ expect (fun _ => 1) w = 1 ∧
    ∀ z : ℝ, pgf w (1+p*(z-1)) = pgf observed z

variable {p : ℝ}

theorem observation : Realizes observed 1 (1/3) := by
  norm_num [Realizes, observed, expect]

theorem polynomial (z : ℝ) : pgf observed z = 1/6 + 2*z/3 + z^2/6 := by
  norm_num [pgf, observed, expect]
  ring

theorem moment_edge : floorEfficiency 1 (1/3) = edge := by
  have h : ⌊(3/2 : ℝ)⌋₊ = 1 :=
    (Nat.floor_eq_iff (by norm_num : (0:ℝ) ≤ 3/2)).mpr ⟨by norm_num, by norm_num⟩
  norm_num [floorEfficiency, normalized, CountingCutoff.threshold, edge, h]

private theorem signs (w : Law) (hw : ∀ a ∈ w, 0 ≤ a.2) :
    0 ≤ pgf w 0 ∧ pgf w 0 ≤ pgf w (1/2) := by
  induction w with
  | nil => simp [pgf, expect]
  | cons a tl ih =>
    obtain ⟨k, r⟩ := a
    have hr : 0 ≤ r := hw _ (List.mem_cons_self ..)
    obtain ⟨h₁,h₂⟩ := ih fun b hb => hw _ (List.mem_cons_of_mem _ hb)
    exact ⟨add_nonneg (mul_nonneg hr (pow_nonneg (by norm_num) _)) h₁,
      add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) k) hr) h₂⟩

/-- The observed polynomial specifies the entire source polynomial for fixed p. -/
theorem inverse (hp : 0 < p) {w : Law}
    (e : ∀ z : ℝ, pgf w (1+p*(z-1)) = pgf observed z) (x : ℝ) :
    pgf w x = pgf observed (1+(x-1)/p) := by
  have he := e (1+(x-1)/p)
  rwa [show 1+p*(1+(x-1)/p-1) = x by field_simp; ring] at he

theorem necessary (hp : 0 < p) (h : compatible p) : edge ≤ p := by
  obtain ⟨w, hw, _, e⟩ := h
  obtain ⟨a, b⟩ := signs w hw
  rw [inverse hp e, polynomial] at a
  rw [inverse hp e, inverse hp e, polynomial, polynomial] at b
  field_simp at a b
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)
  have hr := Real.sqrt_nonneg (1/3)
  have h₁ : 1/4 ≤ p := by linarith only [b]
  have h₂ : 1/2 ≤ p := by
    by_contra! hf
    nlinarith only [a, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hf.le)]
  unfold edge
  have h₃ : Real.sqrt (1/3) ≤ 2*p-1 := by
    by_contra! hf
    nlinarith only [a, hs, mul_pos (sub_pos.mpr hf)
      (by linarith only [h₂, hf] : 0 < Real.sqrt (1/3)+(2*p-1))]
  linarith

theorem witness (hp : 0 < p) (he : edge ≤ p) :
    Realizes (inverseLaw p) (1/p) ((p-2/3)/p^2) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)
  have hn := Real.sqrt_nonneg (1/3)
  unfold edge at he
  have h₁ : Real.sqrt (1/3) ≤ 2*p-1 := by linarith
  have h₂ := pow_le_pow_left₀ hn h₁ 2
  have h₃ : 0 ≤ 1 - 1/p + 1/(6*p^2) := by
    field_simp
    nlinarith only [hs, h₂]
  have h₄ : 0 ≤ 1/p - 1/(3*p^2) := by field_simp; linarith
  have h₅ : 0 ≤ 1/(6*p^2) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [inverseLaw, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact h₃
    · exact h₄
    · exact h₅
  all_goals
    norm_num [inverseLaw, expect]
    field_simp
    ring

theorem substitution (hp : 0 < p) (z : ℝ) :
    pgf (inverseLaw p) (1+p*(z-1)) = pgf observed z := by
  rw [polynomial]
  norm_num [pgf, inverseLaw, expect]
  field_simp
  ring

theorem full_law (hp : 0 < p) : compatible p ↔ model 1 (1/3) p := by
  rw [under (by norm_num) hp (by norm_num) (by norm_num), moment_edge]
  refine ⟨necessary hp, fun he => ?_⟩
  have h := witness hp he
  exact ⟨_, h.1, h.2.1, substitution hp⟩

end

end CountingHistogram

#print axioms CountingHistogram.observation
#print axioms CountingHistogram.polynomial
#print axioms CountingHistogram.moment_edge
#print axioms CountingHistogram.inverse
#print axioms CountingHistogram.necessary
#print axioms CountingHistogram.witness
#print axioms CountingHistogram.substitution
#print axioms CountingHistogram.full_law
