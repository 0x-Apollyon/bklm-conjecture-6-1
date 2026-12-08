module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Tactic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Spectrum.Pi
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
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.RCLike.BoundedContinuous
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.RCLike
public import Mathlib.CategoryTheory.Adjunction.Limits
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
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Probability.Independence.Integration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory

namespace BKLMMomentDeterminate

/-- Finite real measures with all exponential moments are determined by
their ordinary moments. This is used before the finite-dimensional
Cramér–Wold step in polynomial density. -/
theorem eq_of_moments (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : integrableExpSet id μ = Set.univ) (hν : integrableExpSet id ν = Set.univ)
    (h : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) : μ = ν := by
  let f := complexMGF id μ
  let g := complexMGF id ν
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    simpa [f, hμ] using (analyticOnNhd_complexMGF (X := (id : ℝ → ℝ)) (μ := μ))
  have hg : AnalyticOnNhd ℂ g Set.univ := by
    simpa [g, hν] using (analyticOnNhd_complexMGF (X := (id : ℝ → ℝ)) (μ := ν))
  have hf0 := hf 0 (Set.mem_univ _)
  have hg0 := hg 0 (Set.mem_univ _)
  have hd (n : ℕ) : iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
    dsimp only [f, g]
    rw [iteratedDeriv_complexMGF (by simp [hμ]), iteratedDeriv_complexMGF (by simp [hν])]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one,
      ← Complex.ofReal_pow, integral_complex_ofReal]
    rw [h n]
  have ho : analyticOrderAt (fun z => f z - g z) (0 : ℂ) = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf0.fun_sub hg0)).mpr
    intro i _
    rw [iteratedDeriv_fun_sub hf0.contDiffAt hg0.contDiffAt, hd, sub_self]
  have he : f =ᶠ[nhds 0] g := by
    have hh := analyticOrderAt_eq_top.mp ho
    filter_upwards [hh] with z hz
    exact sub_eq_zero.mp hz
  exact Measure.ext_of_complexMGF_id_eq (hf.eq_of_eventuallyEq hg he)

/-- Directional moment determinacy in the ambient normed real space. -/
theorem eq_of_directional_moments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ (L : StrongDual ℝ E) (t : ℝ), Integrable (fun x => Real.exp (t*L x)) μ)
    (hν : ∀ (L : StrongDual ℝ E) (t : ℝ), Integrable (fun x => Real.exp (t*L x)) ν)
    (h : ∀ (L : StrongDual ℝ E) (n : ℕ), (∫ x, (L x)^n ∂μ) = ∫ x, (L x)^n ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  simp only [charFunDual_eq_charFun_map_one]
  congr 1
  have aux (ξ : Measure E) (hh : ∀ t : ℝ, Integrable (fun x => Real.exp (t*L x)) ξ) :
      integrableExpSet id (ξ.map L) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun x : ℝ => Real.exp (t*x)) (ξ.map L)
    apply (integrable_map_measure (by fun_prop) L.continuous.measurable.aemeasurable).2
    exact hh t
  apply eq_of_moments _ _ (aux μ (hμ L)) (aux ν (hν L))
  intro n
  rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop),
    integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
  exact h L n

#print axioms eq_of_directional_moments
#print axioms eq_of_moments
end BKLMMomentDeterminate
