module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import BKLMGaussianDirectional
public import Mathlib.MeasureTheory.Function.L2Space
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
open scoped RealInnerProductSpace BigOperators
noncomputable section
namespace BKLMGaussianPositionError

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def r : ℝ := Real.sqrt (1/2)

theorem r_sq : r^2 = 1/2 := Real.sq_sqrt (by norm_num)

def pair (x : E × E) : E × E :=
  (r • (x.1 + x.2), r • (x.2 - x.1))

theorem pair_measurable : Measurable (pair (E := E)) := by
  unfold pair
  fun_prop

theorem integrate_D (D : E →L[ℝ] ℂ) : (∫ x, D x ∂stdGaussian E) = 0 := by
  exact (D.integral_comp_comm IsGaussian.integrable_id).trans (by simp)

theorem centered_sq_error (D : E →L[ℝ] ℂ) (u : ℂ) :
    (∫ x, ‖u-D x‖^2 ∂stdGaussian E) =
      ‖u‖^2 + ∫ x, ‖D x‖^2 ∂stdGaussian E := by
  let γ := stdGaussian E
  have hd : Integrable D γ := D.integrable_comp IsGaussian.integrable_id
  have hsq : Integrable (fun x => ‖D x‖^2) γ := BKLMGaussianDirectional.complex_second_integrable D
  let L : ℂ →L[ℝ] ℝ := (innerSL ℝ u)
  have hL : Integrable (fun x => L (D x)) γ := L.integrable_comp hd
  have hzero : (∫ x, L (D x) ∂γ) = 0 := by
    exact (L.integral_comp_comm hd).trans (by simp [γ, integrate_D])
  have he (x : E) : ‖u-D x‖^2 = ‖u‖^2 - 2 * L (D x) + ‖D x‖^2 :=
    norm_sub_sq_real u (D x)
  simp_rw [he]
  let C : E → ℝ := fun _ => ‖u‖^2
  let P : E → ℝ := fun x => 2 * L (D x)
  have hC : Integrable C γ := integrable_const _
  have hP : Integrable P γ := hL.const_mul _
  change (∫ x, (C - P) x + ‖D x‖^2 ∂γ) = _
  rw [integral_add (hC.sub hP) hsq]
  change (∫ x, C x - P x ∂γ) + _ = _
  rw [integral_sub hC hP]
  unfold C P
  rw [integral_const_mul, hzero]
  simp [γ]

theorem conditional_position (D : E →L[ℝ] ℂ) (u : E) :
    (∫ w, ‖D (r • (u-w))‖^2 ∂stdGaussian E) =
      (‖D u‖^2 + ∫ w, ‖D w‖^2 ∂stdGaussian E) / 2 := by
  simp_rw [map_smul, map_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    integral_const_mul, r_sq, centered_sq_error]
  ring

theorem pair_invariant : ((stdGaussian E).prod (stdGaussian E)).map (pair (E := E)) =
    (stdGaussian E).prod (stdGaussian E) := by
  let γ := stdGaussian E
  let κ := BKLMGaussianSmoothing.law E
  let fst2 : BKLMGaussianSmoothing.Seeds E → E × E := fun z => (z.1,z.2.1)
  let A : BKLMGaussianSmoothing.Seeds E →L[ℝ] E × E :=
    BKLMGaussianSmoothing.mix r r 0 0 (-r) r 0 0
  let B : BKLMGaussianSmoothing.Seeds E →L[ℝ] E × E :=
    BKLMGaussianSmoothing.mix 1 0 0 0 0 1 0 0
  have hAB : κ.map A = κ.map B :=
    BKLMGaussianSmoothing.rotated_inputs r r (by rw [r_sq]; norm_num)
  have hB : (B : BKLMGaussianSmoothing.Seeds E → E × E) = fst2 := by
    funext z
    simp [B, fst2, BKLMGaussianSmoothing.mix_apply]
  have hA : (A : BKLMGaussianSmoothing.Seeds E → E × E) = pair ∘ fst2 := by
    funext z
    simp [A, pair, fst2, BKLMGaussianSmoothing.mix_apply, smul_add,
      neg_smul, sub_eq_add_neg, add_comm]
  have hf : Measurable fst2 := by unfold fst2; fun_prop
  have hm : κ.map fst2 = γ.prod γ := by
    change (γ.prod (γ.prod (γ.prod γ))).map fst2 = γ.prod γ
    change (γ.prod (γ.prod (γ.prod γ))).map (Prod.map id Prod.fst) = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_fst_prod]
    simp
  rw [hA, hB, ← Measure.map_map pair_measurable hf, hm] at hAB
  exact hAB

#print axioms integrate_D
#print axioms conditional_position
#print axioms pair_invariant
end BKLMGaussianPositionError
