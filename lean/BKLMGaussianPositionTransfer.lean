module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import BKLMGaussianPositionError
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
namespace BKLMGaussianPositionTransfer

open BKLMGaussianPositionError
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem centered_sq_integrable (D : E →L[ℝ] ℂ) (u : ℂ) :
    Integrable (fun w => ‖u - D w‖^2) (stdGaussian E) := by
  let γ := stdGaussian E
  have hd : Integrable D γ := D.integrable_comp IsGaussian.integrable_id
  have hsq := BKLMGaussianDirectional.complex_second_integrable D
  let L : ℂ →L[ℝ] ℝ := (innerSL ℝ u)
  have hL : Integrable (fun x => L (D x)) γ := L.integrable_comp hd
  have hc : Integrable (fun _ : E => ‖u‖^2) γ := integrable_const _
  simp_rw [norm_sub_sq_real]
  exact (hc.sub (hL.const_mul _)).add hsq

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem from_rotated_pair (D : E →L[ℝ] ℂ) (p : E × E) :
    D (r • ((pair p).1 - (pair p).2)) = D p.1 := by
  congr 1
  simp only [pair, ← smul_sub, smul_smul]
  rw [← pow_two, r_sq]
  rw [show p.1 + p.2 - (p.2 - p.1) = (2 : ℝ) • p.1 by rw [two_smul]; abel]
  rw [smul_smul]
  norm_num

/-- Directional weighted error after changing to the independent midpoint
and difference. H can be any nonnegative measurable error density. -/
theorem exact_position_error (D : E →L[ℝ] ℂ) (H : E → ℝ) (hm : Measurable H)
    (hh : ∀ u, 0 ≤ H u)
    (hI : Integrable (fun u => (‖D u‖^2 + ∫ w, ‖D w‖^2 ∂stdGaussian E) / 2 * H u)
      (stdGaussian E)) :
    (∫ p : E × E, ‖D p.1‖^2 * H ((pair p).1) ∂(stdGaussian E).prod (stdGaussian E)) =
      ∫ u, (‖D u‖^2 + ∫ w, ‖D w‖^2 ∂stdGaussian E) / 2 * H u ∂stdGaussian E := by
  let γ := stdGaussian E
  let F : E × E → ℝ := fun p => ‖D (r • (p.1-p.2))‖^2 * H p.1
  have hF : Measurable F := by
    unfold F
    fun_prop
  have hs (u : E) : Integrable (fun w => F (u,w)) γ := by
    simpa only [F, map_smul, map_sub, norm_smul, mul_pow] using
      (((centered_sq_integrable D (D u)).const_mul (‖r‖^2)).mul_const (H u))
  have hs' (u : E) :
      (∫ w, F (u,w) ∂γ) = (‖D u‖^2 + ∫ w, ‖D w‖^2 ∂γ) / 2 * H u := by
    unfold F
    change (∫ w, ‖D (r • (u-w))‖^2 * H u ∂γ) = _
    rw [integral_mul_const, conditional_position]
  have hprod : Integrable F (γ.prod γ) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hs, ?_⟩
    have he (u w : E) : ‖F (u,w)‖ = F (u,w) := Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hh _))
    simp_rw [he, hs']
    exact hI
  have hmp : MeasurePreserving (pair (E := E)) (γ.prod γ) (γ.prod γ) :=
    ⟨pair_measurable, pair_invariant⟩
  calc
    _ = ∫ p, F (pair p) ∂γ.prod γ := by
      apply integral_congr_ae (Filter.Eventually.of_forall _)
      intro p
      unfold F
      rw [from_rotated_pair]
    _ = ∫ p, F p ∂γ.prod γ := by
      rw [← integral_map pair_measurable.aemeasurable hF.aestronglyMeasurable, hmp.map_eq]
    _ = _ := by rw [integral_prod F hprod]; simp_rw [hs']; rfl

/-- Bound independent of the Gaussian dimension, as needed for the
weighted-polynomial approximation step. -/
theorem position_error_le (D : E →L[ℝ] ℂ) (H : E → ℝ) (hm : Measurable H)
    (hh : ∀ u, 0 ≤ H u) (hd : ∀ u, ‖D u‖ ≤ ‖u‖)
    (hs : (∫ w, ‖D w‖^2 ∂stdGaussian E) ≤ 1)
    (hI : Integrable (fun u => (1+‖u‖^2) * H u) (stdGaussian E)) :
    (∫ p : E × E, ‖D p.1‖^2 * H ((pair p).1) ∂(stdGaussian E).prod (stdGaussian E)) ≤
      (1/2) * ∫ u, (1+‖u‖^2) * H u ∂stdGaussian E := by
  let C := ∫ w, ‖D w‖^2 ∂stdGaussian E
  let f : E → ℝ := fun u => (‖D u‖^2 + C) / 2 * H u
  let g : E → ℝ := fun u => (1/2) * ((1+‖u‖^2) * H u)
  have hg : Integrable g (stdGaussian E) := hI.const_mul _
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hfn (u : E) : 0 ≤ f u := by
    unfold f
    exact mul_nonneg (div_nonneg (add_nonneg (sq_nonneg _) hC) (by norm_num)) (hh u)
  have hfg (u : E) : f u ≤ g u := by
    unfold f g
    calc
      _ ≤ (1+‖u‖^2)/2 * H u := by
        apply mul_le_mul_of_nonneg_right _ (hh u)
        apply div_le_div_of_nonneg_right _ (by norm_num)
        have hu2 : ‖D u‖^2 ≤ ‖u‖^2 := pow_le_pow_left₀ (norm_nonneg _) (hd u) 2
        have hC' : C ≤ 1 := hs
        linarith
      _ = _ := by ring
  have hf : Integrable f (stdGaussian E) := by
    apply hg.mono' (by unfold f; fun_prop) (Filter.Eventually.of_forall _)
    intro u
    rw [Real.norm_of_nonneg (hfn u)]
    exact hfg u
  rw [exact_position_error D H hm hh hf]
  change (∫ u, f u ∂stdGaussian E) ≤ _
  rw [← integral_const_mul]
  exact integral_mono hf hg hfg

#print axioms position_error_le
#print axioms centered_sq_integrable
#print axioms exact_position_error
end BKLMGaussianPositionTransfer
