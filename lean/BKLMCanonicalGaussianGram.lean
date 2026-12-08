module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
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


open MeasureTheory ProbabilityTheory Matrix Complex
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMCanonicalGaussianGram
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def gram (A : Matrix J I ℝ) : Matrix J J ℝ := A * Aᵀ

omit [DecidableEq I] [DecidableEq J] in
theorem gram_psd (A : Matrix J I ℝ) : (gram A).PosSemidef := by
  exact Matrix.posSemidef_self_mul_conjTranspose A

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem gram_entry (A : Matrix J I ℝ) (j l : J) :
    gram A j l = ∑ i, A j i * A l i := rfl

def clm (A : Matrix J I ℝ) : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J :=
  A.toEuclideanLin.toContinuousLinearMap

theorem matrix_map (A : Matrix J I ℝ) :
    (stdGaussian (EuclideanSpace ℝ I)).map (clm A) =
      multivariateGaussian 0 (gram A) := by
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map, integral_id_stdGaussian,
      integral_id_multivariateGaussian, map_zero]
    exact IsGaussian.integrable_id
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  rw [covarianceBilin_map IsGaussian.memLp_two_id (clm A) x y, covarianceBilin_stdGaussian]
  simp only [innerSL_apply_apply ℝ,
    covarianceBilin_multivariateGaussian (gram_psd A)]
  have ha (z : EuclideanSpace ℝ J) : (clm A).adjoint z = Aᵀ.toEuclideanLin z := by
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    rw [show A.conjTranspose = Aᵀ by ext; rfl] at h
    change (A.toEuclideanLin.toContinuousLinearMap).adjoint z = _
    rw [h]
    rfl
  rw [ha, ha, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  change (Aᵀ *ᵥ x.ofLp) ⬝ᵥ (Aᵀ *ᵥ y.ofLp) = x.ofLp ⬝ᵥ (A * Aᵀ) *ᵥ y.ofLp
  rw [← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose]
  rw [transpose_transpose, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec]

#print axioms matrix_map
end BKLMCanonicalGaussianGram
