import MathlibExt.Combinatorics.Enumerative.AnalyticMeanVarianceLocal
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local analytic binomial thinning

Affine substitution about one gives the usual binomial thinning transformation
for a real retention probability. Its analytic identities hold for any complex
parameter and use only the germ of the input at one.
-/

namespace CountingPGF

open MetaMathlibExt Complex Filter Topology MeasureTheory ProbabilityTheory

noncomputable section

variable {f : ℂ → ℂ} {p : ℂ}

/-- Affine substitution fixing one. For probabilities p the argument is 1-p+pz. -/
def thin (p : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := f (1 + p * (z - 1))

theorem thin_at_one (p : ℂ) (f : ℂ → ℂ) : thin p f 1 = f 1 := by simp [thin]

theorem thin_one (f : ℂ → ℂ) : thin 1 f = f := by
  funext z
  simp [thin]

theorem thin_zero (f : ℂ → ℂ) : thin 0 f = fun _ => f 1 := by
  funext z
  simp [thin]

/-- Repeating the operation multiplies the two retention parameters. -/
theorem thin_comp (p q : ℂ) (f : ℂ → ℂ) : thin p (thin q f) = thin (p * q) f := by
  funext z
  unfold thin
  apply congrArg f
  ring

/-- Algebraic inversion for nonzero parameters. -/
theorem thin_inverse (hp : p ≠ 0) (f : ℂ → ℂ) : thin p⁻¹ (thin p f) = f := by
  rw [thin_comp, inv_mul_cancel₀ hp, thin_one]

private theorem affine_analytic (p : ℂ) :
    AnalyticAt ℂ (fun z => 1 + p * (z - 1)) 1 :=
  analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))

private theorem affine_deriv (p z : ℂ) :
    HasDerivAt (fun y => 1 + p * (y - 1)) p z := by
  apply ((((hasDerivAt_id' z).sub_const 1).const_mul p).const_add 1).congr_deriv
  simp

theorem analytic_thin (p : ℂ) (hf : AnalyticAt ℂ f 1) : AnalyticAt ℂ (thin p f) 1 :=
  hf.comp_of_eq (affine_analytic p) (by simp)

private theorem affine_tendsto (p : ℂ) :
    Tendsto (fun z => 1 + p * (z - 1)) (𝓝 (1 : ℂ)) (𝓝 1) := by
  simpa using (affine_analytic p).continuousAt.tendsto

/-- Local agreement with a series is enough to substitute the affine argument. -/
theorem thin_series (p : ℂ) {a : ℕ → ℂ}
    (hs : ∀ᶠ z in 𝓝 (1 : ℂ), HasSum (fun n => a n * z ^ n) (f z)) :
    ∀ᶠ z in 𝓝 (1 : ℂ), HasSum (fun n => a n * (1 + p * (z - 1)) ^ n) (thin p f z) :=
  (affine_tendsto p).eventually hs

private theorem chain_at {a w z : ℂ} (hd : HasDerivAt f a w) (he : w = 1 + p * (z - 1)) :
    HasDerivAt (thin p f) (a * p) z :=
  hd.comp_of_eq z (affine_deriv p z) he

private theorem chain_near (p : ℂ) (hf : AnalyticAt ℂ f 1) :
    deriv (thin p f) =ᶠ[𝓝 1] fun z => deriv f (1 + p * (z - 1)) * p := by
  filter_upwards [(affine_tendsto p).eventually hf.eventually_analyticAt] with z hz
  exact (chain_at (p := p) (z := z) hz.differentiableAt.hasDerivAt rfl).deriv

/-- The second derivative scales by the square of the affine multiplier. -/
theorem thin_derivatives (p : ℂ) (hf : AnalyticAt ℂ f 1) :
    deriv (thin p f) 1 = deriv f 1 * p ∧
    deriv (deriv (thin p f)) 1 = deriv (deriv f) 1 * p ^ 2 := by
  have h := chain_near p hf
  constructor
  · simpa using h.eq_of_nhds
  · rw [h.deriv_eq]
    have hc := chain_at (p := p) (z := 1) hf.deriv.differentiableAt.hasDerivAt (by simp)
    change deriv (fun z => thin p (deriv f) z * p) 1 = _
    rw [(hc.mul_const p).deriv]
    ring

/-! ### First two coefficients and the normalized logarithm -/

theorem thin_mean (p : ℂ) (hf : AnalyticAt ℂ f 1) :
    analyticMean (thin p f) = p * analyticMean f := by
  unfold analyticMean
  rw [(thin_derivatives p hf).1, thin_at_one]
  ring

theorem thin_variance (p : ℂ) (hf : AnalyticAt ℂ f 1) :
    analyticVariance (thin p f) =
      p ^ 2 * analyticVariance f + p * (1 - p) * analyticMean f := by
  obtain ⟨h₁, h₂⟩ := thin_derivatives p hf
  unfold analyticVariance analyticMean
  rw [h₁, h₂, thin_at_one]
  ring

/-- The difference of variance and mean is a homogeneous quadratic under thinning. -/
theorem thin_excess (p : ℂ) (hf : AnalyticAt ℂ f 1) :
    analyticVariance (thin p f) - analyticMean (thin p f) =
      p ^ 2 * (analyticVariance f - analyticMean f) := by
  rw [thin_variance p hf, thin_mean p hf]
  ring

/-- Moment recovery uses only the output coefficients and a known nonzero multiplier. -/
theorem recover (hp : p ≠ 0) (hf : AnalyticAt ℂ f 1) :
    analyticMean f = analyticMean (thin p f) / p ∧
    analyticVariance f =
      (analyticVariance (thin p f) - (1 - p) * analyticMean (thin p f)) / p ^ 2 := by
  rw [thin_variance p hf, thin_mean p hf]
  constructor
  · field_simp
  · field_simp
    ring

/-- The principal logarithm is evaluated after normalization at one.
No branch condition is needed on f(1) beyond its being nonzero. -/
theorem normalized_log (p : ℂ) (hf : AnalyticAt ℂ f 1) (h1 : f 1 ≠ 0) :
    let L : ℂ → ℂ := fun s => log (thin p f (exp s) / f 1)
    L 0 = 0 ∧ HasDerivAt L (p * analyticMean f) 0 ∧
      HasDerivAt (deriv L) (p ^ 2 * analyticVariance f + p * (1 - p) * analyticMean f) 0 := by
  have hp : thin p f 1 ≠ 0 := by rwa [thin_at_one]
  obtain ⟨hz, hm, hv, _⟩ := analyticMean_analyticVariance_local_pgf.{0} (analytic_thin p hf) hp
  rw [thin_mean p hf] at hm
  rw [thin_variance p hf] at hv
  simp only [thin_at_one] at hz hm hv
  exact ⟨hz, hm, hv⟩

/-- Local PGF identities identify both real moments. The two variables may be
defined on different probability spaces. No independence or coupling is needed
once the two generating functions have been specified. -/
theorem pgf_moments (p : ℝ) (hf : AnalyticAt ℂ f 1) (h1 : f 1 ≠ 0)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℕ} {Y : Ω' → ℕ} (hX : Measurable X) (hY : Measurable Y)
    (hs : ∀ᶠ z in 𝓝 (1 : ℂ), HasSum (fun n => (μ.real (X ⁻¹' {n}) : ℂ) * z ^ n) (f z))
    (ht : ∀ᶠ z in 𝓝 (1 : ℂ), HasSum (fun n => (ν.real (Y ⁻¹' {n}) : ℂ) * z ^ n)
      (thin (p : ℂ) f z)) :
    (∫ ω, (Y ω : ℝ) ∂ν) = p * (∫ ω, (X ω : ℝ) ∂μ) ∧
    variance (fun ω => (Y ω : ℝ)) ν = p ^ 2 * variance (fun ω => (X ω : ℝ)) μ +
      p * (1 - p) * (∫ ω, (X ω : ℝ) ∂μ) := by
  have hp : thin (p : ℂ) f 1 ≠ 0 := by rwa [thin_at_one]
  have hx := (analyticMean_analyticVariance_local_pgf hf h1).2.2.2 μ X hX hs
  have hy := (analyticMean_analyticVariance_local_pgf (analytic_thin (p : ℂ) hf) hp).2.2.2 ν Y hY ht
  rw [integral_complex_ofReal] at hx hy
  constructor
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← hy.1, ← hx.1, thin_mean _ hf]
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      ← hy.2, ← hx.2, ← hx.1, thin_variance _ hf]

#print axioms thin_at_one
#print axioms thin_one
#print axioms thin_zero
#print axioms thin_comp
#print axioms thin_inverse
#print axioms analytic_thin
#print axioms thin_series
#print axioms thin_derivatives
#print axioms thin_mean
#print axioms thin_variance
#print axioms thin_excess
#print axioms recover
#print axioms normalized_log
#print axioms pgf_moments

end

end CountingPGF
