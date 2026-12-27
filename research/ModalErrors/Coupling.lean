import Loss
import Normalization
import Best

/-!
# Exact optimal loss with or without forced mode replacement

The proof combines the finite interval integral with an explicit evaluation
of the series tail. It minimizes over the support as well as the coefficients.
The final bound still quantifies the cost of changing coefficients.
-/

namespace ModeEnergy

open Real Finset ModeProfile

noncomputable section

variable {s : Finset ℕ} {m k : ℕ}

/-- Common scale relating unnormalized odd weights and squared relative errors. -/
def factor : ℝ := 8 / π ^ 2

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem finite_loss (s : Finset ℕ) :
    loss s optimal = 1 - factor * (∑ j ∈ s, OddTail.term j) := by
  rw [optimal_loss, Finset.mul_sum]
  apply congrArg (fun z : ℝ => 1 - z)
  refine sum_congr rfl fun j _ => ?_
  unfold factor OddTail.term wave
  have hp : 0 < 2 * (j : ℝ) + 1 := by positivity
  have hpi := pi_pos
  field_simp
  ring

/-- Exact normalized loss of the first m modes including the empty selection. -/
theorem tail_loss (m : ℕ) :
    loss (range m) optimal = factor * OddTail.tail m := by
  rw [finite_loss, factor]
  linarith only [OddTail.shares_add_one m]

/-- Two different maximum errors equal one tenth of the same squared loss. -/
theorem two_maxima (m : ℕ) :
    IsGreatest ((fun x => |tent x - pluck m x|) '' Set.Icc (0 : ℝ) 2)
      (loss (range m) optimal / 10) ∧
    IsGreatest ((fun t => |(2*t-1)/10 - deriv (beam m) t|) '' Set.Icc (0 : ℝ) 1)
      (loss (range m) optimal / 10) := by
  have he : loss (range m) optimal / 10 = ModeProfile.residual m := by
    rw [cutoff_loss]
    ring
  rw [he]
  exact ⟨error_max m, beam_error_max m⟩

private theorem compare (s t : Finset ℕ) (h : (∑ j ∈ s, OddTail.term j) ≤
    ∑ j ∈ t, OddTail.term j) :
    loss t optimal ≤ loss s optimal ∧ (loss s optimal = loss t optimal ↔
      (∑ j ∈ s, OddTail.term j) = ∑ j ∈ t, OddTail.term j) := by
  rw [finite_loss, finite_loss, sub_right_inj]
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left h factor_pos.le) _,
    mul_right_inj' factor_pos.ne'⟩

/-- No m odd modes with arbitrary coefficients improve on the first m.
Equality identifies the support and all the retained coefficients. -/
theorem best_modes (hc : s.card = m) (a : ℕ → ℝ) :
    factor * OddTail.tail m ≤ loss s a ∧
    (loss s a = factor * OddTail.tail m ↔
      s = range m ∧ ∀ j ∈ s, a j = optimal j) := by
  rw [← tail_loss]
  obtain ⟨hs,hs'⟩ := OddTail.prefix_optimal hc
  obtain ⟨hr,hr'⟩ := compare s (range m) hs
  obtain ⟨hl,hl'⟩ := uniquely_optimal s a
  refine ⟨hr.trans hl, ?_⟩
  constructor
  · intro h
    exact ⟨hs'.mp (hr'.mp (le_antisymm (hl.trans_eq h) hr)),
      hl'.mp (le_antisymm (h.le.trans hr) hl)⟩
  rintro ⟨h,he⟩
  exact (hl'.mpr he).trans (hr'.mpr (hs'.mpr h))

/-- Exact lower bound for supports that replace at least k leading modes.
The coefficient penalty is independent of the extra cost of the support. -/
theorem forced_loss (hc : s.card = m) (hk : k ≤ (s \ range m).card) (a : ℕ → ℝ) :
    factor * (OddTail.tail m + OddTail.penalty m k) +
      (∑ j ∈ s, (a j - optimal j) ^ 2) / 2 ≤ loss s a ∧
    (loss s a = factor * (OddTail.tail m + OddTail.penalty m k) +
        (∑ j ∈ s, (a j - optimal j) ^ 2) / 2 ↔ s = OddTail.replacement m k) := by
  have h : loss s a = loss s optimal + (∑ j ∈ s, (a j - optimal j) ^ 2) / 2 := by
    rw [loss_formula, optimal_loss]
  have he : loss s optimal = factor * (OddTail.tail m +
      ((∑ j ∈ range m, OddTail.term j) - ∑ j ∈ s, OddTail.term j)) := by
    rw [mul_add, ← tail_loss, finite_loss, finite_loss]
    ring
  obtain ⟨hl,hk'⟩ := OddTail.at_least_shortfall hc hk
  rw [h, he, add_le_add_iff_right, add_left_inj,
    mul_right_inj' factor_pos.ne', add_right_inj]
  exact ⟨mul_le_mul_of_nonneg_left (by gcongr) factor_pos.le, hk'⟩

/-- A bound on squared error limits how many leading modes may be absent,
even if the chosen coefficients are arbitrary. -/
theorem support_certificate (hc : s.card = m) (a : ℕ → ℝ)
    (hl : loss s a < factor * (OddTail.tail m + OddTail.penalty m k)) :
    (s \ range m).card < k := by
  by_contra! hk
  have hs : 0 ≤ (∑ j ∈ s, (a j - optimal j) ^ 2) / 2 :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  exact hl.not_ge ((le_add_of_nonneg_right hs).trans (forced_loss hc hk a).1)

/-- Each additional odd mode gives exactly this reduction in loss. -/
theorem improvement (m : ℕ) :
    loss (range m) optimal - loss (range (m+1)) optimal = factor * OddTail.term m := by
  rw [tail_loss, tail_loss, ← mul_sub, OddTail.remove_one]

theorem loss_strictAnti : StrictAnti (fun m => loss (range m) optimal) := by
  intro m n h
  change loss (range n) optimal < loss (range m) optimal
  rw [tail_loss, tail_loss]
  exact mul_lt_mul_of_pos_left (OddTail.tail_strictAnti h) factor_pos

open scoped Topology in
theorem loss_limit :
    Filter.Tendsto (fun m => loss (range m) optimal) Filter.atTop (𝓝 0) := by
  simp_rw [tail_loss]
  simpa only [mul_zero] using OddTail.tail_limit.const_mul factor

end

end ModeEnergy

#print axioms ModeEnergy.factor_pos
#print axioms ModeEnergy.finite_loss
#print axioms ModeEnergy.tail_loss
#print axioms ModeEnergy.two_maxima
#print axioms ModeEnergy.best_modes
#print axioms ModeEnergy.forced_loss
#print axioms ModeEnergy.support_certificate
#print axioms ModeEnergy.improvement
#print axioms ModeEnergy.loss_strictAnti
#print axioms ModeEnergy.loss_limit
