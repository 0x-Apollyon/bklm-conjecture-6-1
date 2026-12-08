module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import BKLMGaussianQuadraticJet
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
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
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.RCLike.BoundedContinuous
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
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
open scoped NNReal RealInnerProductSpace

noncomputable section
namespace BKLMThreeWickJet
open BKLMGaussianQuadraticJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem integral_projection_jet (n : ℕ) (u : E) (C : ℝ) :
    (∫ x, jet n ⟪u,x⟫ C ∂stdGaussian E) = jet n 0 (C + ‖u‖^2/2) := by
  let L := InnerProductSpace.toDual ℝ E u
  have hμ : (stdGaussian E).map L = gaussianReal 0 (‖u‖^2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian, LinearIsometryEquiv.norm_map]
    have hm : ∫ x, L x ∂stdGaussian E = 0 := by
      calc
        _ = L (∫ x : E, x ∂stdGaussian E) := L.integral_comp_comm (μ := stdGaussian E) IsGaussian.integrable_id
        _ = _ := by rw [integral_id_stdGaussian, map_zero]
    rw [hm]
  have hg : Measurable (fun y : ℝ => jet n y C) := by
    simp_rw [jet_eq_sum]
    fun_prop
  change (∫ x, jet n (L x) C ∂stdGaussian E) = _
  rw [← integral_map L.continuous.measurable.aemeasurable hg.aestronglyMeasurable,
    hμ, integral_jet, Real.coe_toNNReal _ (sq_nonneg _)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cross (u v w : E) (a b c : ℝ) :
    -(a^2*‖u‖^2+b^2*‖v‖^2+c^2*‖w‖^2)/2 + ‖a • u + b • v + c • w‖^2/2 =
      a*b*⟪u,v⟫ + a*c*⟪u,w⟫ + b*c*⟪v,w⟫ := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
  ring

/-- Expected finite Taylor jet of the product of three directional Gaussian
Wick generating functions. There is one dummy Taylor variable, and the three
scalar weights are completely independent. The input directions can be
arbitrary, dependent, or zero. -/
theorem integral_three_jet (n : ℕ) (u v w : E) (a b c : ℝ) :
    (∫ x : E, iteratedDeriv n (fun t : ℝ =>
      Real.exp (a*t*⟪u,x⟫-(a*t)^2*‖u‖^2/2) *
      Real.exp (b*t*⟪v,x⟫-(b*t)^2*‖v‖^2/2) *
      Real.exp (c*t*⟪w,x⟫-(c*t)^2*‖w‖^2/2)) 0 ∂stdGaussian E) =
      jet n 0 (a*b*⟪u,v⟫ + a*c*⟪u,w⟫ + b*c*⟪v,w⟫) := by
  have h (x : E) : (fun t : ℝ =>
      Real.exp (a*t*⟪u,x⟫-(a*t)^2*‖u‖^2/2) *
      Real.exp (b*t*⟪v,x⟫-(b*t)^2*‖v‖^2/2) *
      Real.exp (c*t*⟪w,x⟫-(c*t)^2*‖w‖^2/2)) =
      fun t : ℝ => Real.exp
        (⟪a • u + b • v + c • w,x⟫ * t + (-(a^2*‖u‖^2+b^2*‖v‖^2+c^2*‖w‖^2)/2)*t^2) := by
    funext t
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [inner_add_left, real_inner_smul_left]
    ring
  simp_rw [h]
  change (∫ x, jet n ⟪a • u + b • v + c • w,x⟫
    (-(a^2*‖u‖^2+b^2*‖v‖^2+c^2*‖w‖^2)/2) ∂stdGaussian E) = _
  rw [integral_projection_jet, cross]

#print axioms integral_projection_jet
#print axioms integral_three_jet
end BKLMThreeWickJet
