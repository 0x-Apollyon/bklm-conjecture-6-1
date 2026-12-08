module

public import BKLMMomentDeterminate
public import BKLMHermiteMehler
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Gaps
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.RCLike.BoundedContinuous
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecificLimits.RCLike
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Slope
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Order.Monotone.Extension
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Probability.Independence.Integration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BKLMGaussianAnnihilator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [SecondCountableTopology E] [CompleteSpace E] in
theorem exp_memLp_two (γ : Measure E) [IsGaussian γ] (L : StrongDual ℝ E) (t : ℝ) :
    MemLp (fun x => Real.exp (t * L x)) 2 γ := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  have hex : Integrable (fun z : ℝ => Real.exp ((2*t)*z)) (γ.map L) := by
    rw [IsGaussian.map_eq_gaussianReal L]
    exact integrable_exp_mul_gaussianReal _
  have hi := (integrable_map_measure
    (g := fun z : ℝ => Real.exp ((2*t)*z)) (by fun_prop) L.continuous.measurable.aemeasurable).1 hex
  convert hi using 1
  ext x
  simp only [Function.comp_apply, pow_two, ← Real.exp_add]
  congr 1
  ring

omit [SecondCountableTopology E] [CompleteSpace E] in
theorem power_memLp_two (γ : Measure E) [IsGaussian γ] (L : StrongDual ℝ E) (n : ℕ) :
    MemLp (fun x => (L x)^n) 2 γ := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  have hp : Integrable (fun z : ℝ => z^(n*2)) (γ.map L) := by
    rw [IsGaussian.map_eq_gaussianReal L]
    exact BKLMHermiteMehler.pow_integrable _ _ _
  have hi := (integrable_map_measure
    (g := fun z : ℝ => z^(n*2)) (by fun_prop) L.continuous.measurable.aemeasurable).1 hp
  convert hi using 1
  ext x
  simp only [Function.comp_apply, pow_mul]

/-- No nonzero Gaussian L² function annihilates every power of every
continuous linear observable. Includes singular Gaussian measures. -/
theorem ae_zero (γ : Measure E) [IsGaussian γ] (f : E → ℝ) (hf : Measurable f)
    (h2 : MemLp f 2 γ) (h : ∀ (L : StrongDual ℝ E) (n : ℕ),
      (∫ x, f x * (L x)^n ∂γ) = 0) : f =ᵐ[γ] 0 := by
  let p := fun x => ENNReal.ofReal (f x)
  let q := fun x => ENNReal.ofReal (-f x)
  have hp : Measurable p := hf.ennreal_ofReal
  have hq : Measurable q := hf.fun_neg.ennreal_ofReal
  have hp' : ∀ᵐ x ∂γ, p x < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hq' : ∀ᵐ x ∂γ, q x < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hp2 : MemLp (fun x => (p x).toReal) 2 γ := by
    simpa only [p, ENNReal.toReal_ofReal'] using h2.pos_part
  have hq2 : MemLp (fun x => (q x).toReal) 2 γ := by
    simpa only [q, ENNReal.toReal_ofReal'] using h2.neg_part
  let μ := γ.withDensity p
  let ν := γ.withDensity q
  have : IsFiniteMeasure μ := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).1
    apply (integrable_withDensity_iff_integrable_smul' hp hp').2
    simpa using hp2.integrable (by norm_num)
  have : IsFiniteMeasure ν := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).1
    apply (integrable_withDensity_iff_integrable_smul' hq hq').2
    simpa using hq2.integrable (by norm_num)
  have hμ (L : StrongDual ℝ E) (t : ℝ) : Integrable (fun x => Real.exp (t * L x)) μ := by
    apply (integrable_withDensity_iff_integrable_smul' hp hp').2
    exact hp2.integrable_mul (exp_memLp_two γ L t)
  have hν (L : StrongDual ℝ E) (t : ℝ) : Integrable (fun x => Real.exp (t * L x)) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hq hq').2
    exact hq2.integrable_mul (exp_memLp_two γ L t)
  have eqmom (L : StrongDual ℝ E) (n : ℕ) :
      (∫ x, (L x)^n ∂μ) = ∫ x, (L x)^n ∂ν := by
    change (∫ x, (L x)^n ∂γ.withDensity p) = ∫ x, (L x)^n ∂γ.withDensity q
    rw [integral_withDensity_eq_integral_toReal_smul hp hp',
      integral_withDensity_eq_integral_toReal_smul hq hq', ← sub_eq_zero]
    have hi (d : E → ℝ) (hd : MemLp d 2 γ) :
        Integrable (fun x => d x • (L x)^n) γ := hd.integrable_mul (power_memLp_two γ L n)
    rw [← integral_sub (hi _ hp2) (hi _ hq2)]
    rw [← h L n]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [smul_eq_mul]
    rw [← sub_mul]
    congr 1
    simp [p, q, ENNReal.toReal_ofReal']
  have eqm : μ = ν := BKLMMomentDeterminate.eq_of_directional_moments μ ν hμ hν eqmom
  have hs : μ ⟂ₘ ν := withDensity_ofReal_mutuallySingular hf
  have hzero : μ = 0 := (Measure.MutuallySingular.self_iff μ).mp (eqm.symm ▸ hs)
  have hzero' : ν = 0 := eqm.symm.trans hzero
  have hpos := (withDensity_eq_zero_iff hp.aemeasurable).mp hzero
  have hneg := (withDensity_eq_zero_iff hq.aemeasurable).mp hzero'
  filter_upwards [hpos, hneg] with x hx hy
  have h₁ : f x ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  have h₂ : -f x ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
  change f x = 0
  linarith

/-- Real directional powers span a dense subspace of Gaussian L². -/
theorem dense_powers (γ : Measure E) [IsGaussian γ] :
    Dense ((Submodule.span ℝ (Set.range (fun p : StrongDual ℝ E × ℕ =>
      (power_memLp_two γ p.1 p.2).toLp (fun x => (p.1 x)^p.2)))) :
      Set (Lp ℝ 2 γ)) := by
  let K := Submodule.span ℝ (Set.range (fun p : StrongDual ℝ E × ℕ =>
    (power_memLp_two γ p.1 p.2).toLp (fun x => (p.1 x)^p.2)))
  change Dense (K : Set (Lp ℝ 2 γ))
  have hb : K.orthogonal = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro f hf
    have ha := Lp.aestronglyMeasurable f
    let g := ha.mk f
    have hg : Measurable g := ha.measurable_mk
    have hg' : (f : E → ℝ) =ᵐ[γ] g := ha.ae_eq_mk
    have hg2 : MemLp g 2 γ := (Lp.memLp f).ae_eq hg'
    have hg0 (L : StrongDual ℝ E) (n : ℕ) :
        (∫ x, g x * (L x)^n ∂γ) = 0 := by
      let p := (power_memLp_two γ L n).toLp (fun x => (L x)^n)
      have hm : p ∈ K := Submodule.subset_span ⟨(L,n), rfl⟩
      have hz := (K.mem_orthogonal f).1 hf p hm
      rw [L2.inner_def] at hz
      rw [← hz]
      apply integral_congr_ae
      filter_upwards [hg', (power_memLp_two γ L n).coeFn_toLp] with x hx hy
      change g x * L x^n = inner ℝ (p x) (f x)
      rw [Real.inner_apply, ← hx, hy]
      exact mul_comm _ _
    exact Lp.ext ((hg'.trans (ae_zero γ g hg hg2 hg0)).trans (Lp.coeFn_zero ℝ 2 γ).symm)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← K.orthogonal_orthogonal_eq_closure, hb, Submodule.bot_orthogonal_eq_top]

#print axioms dense_powers
#print axioms exp_memLp_two
#print axioms power_memLp_two
#print axioms ae_zero
end BKLMGaussianAnnihilator
