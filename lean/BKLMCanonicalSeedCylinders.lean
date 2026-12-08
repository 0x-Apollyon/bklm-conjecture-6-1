module

public import BKLMCanonicalGaussianGram
public import Mathlib.Probability.ProductMeasure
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
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.Kernel.SetIntegral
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
public import Mathlib.Topology.Semicontinuity.Lindelof
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory Matrix WithLp
noncomputable section
namespace BKLMCanonicalSeedCylinders
open BKLMCanonicalGaussianGram

variable {S J : Type*} [DecidableEq S] [Fintype J] [DecidableEq J]
variable (s : Finset S)
local notation "γ" => Measure.infinitePi (fun _ : S => gaussianReal 0 1)

/-- A finite linear probe of an actual countable independent seed array.
The covariance is determined before extending the resulting law by cylinders. -/
theorem finite_cylinder_gaussian (A : Matrix J s ℝ) :
    (γ).map (fun x => clm A (toLp 2 (s.restrict x))) =
      multivariateGaussian 0 (gram A) := by
  let f : (s → ℝ) → EuclideanSpace ℝ J := fun x => clm A (toLp 2 x)
  have hf : Measurable f := (clm A).continuous.measurable.comp
    (PiLp.continuous_toLp 2 (fun _ : s => ℝ)).measurable
  have hR : Measurable (s.restrict (π := fun _ => ℝ)) := Finset.measurable_restrict _
  calc
    _ = ((γ).map (s.restrict (π := fun _ => ℝ))).map f := (Measure.map_map hf hR).symm
    _ = _ := by
      rw [Measure.infinitePi_map_restrict]
      change (Measure.pi (fun _ : s => gaussianReal 0 1)).map ((clm A) ∘ (toLp 2)) = _
      rw [← Measure.map_map (clm A).continuous.measurable
        (PiLp.continuous_toLp 2 (fun _ : s => ℝ)).measurable, map_pi_eq_stdGaussian, matrix_map]

#print axioms finite_cylinder_gaussian
end BKLMCanonicalSeedCylinders
