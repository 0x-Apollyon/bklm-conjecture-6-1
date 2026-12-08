module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import BKLMGaussianPath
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
namespace BKLMGaussianDirectional
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [Fintype ι]

omit [SecondCountableTopology E] in
theorem real_second_moment (L : StrongDual ℝ E) :
    (∫ v, (L v)^2 ∂stdGaussian E) = ‖L‖^2 := by
  have e := variance_dual_stdGaussian L
  rw [variance_of_integral_eq_zero L.measurable.aemeasurable (integral_strongDual_stdGaussian L)] at e
  exact e

theorem complex_second_integrable (D : E →L[ℝ] ℂ) :
    Integrable (fun v => ‖D v‖^2) (stdGaussian E) := by
  have m : MemLp (fun v => D v) 2 (stdGaussian E) := D.comp_memLp' IsGaussian.memLp_two_id
  rw [← memLp_one_iff_integrable]
  simpa using m.norm_rpow (by norm_num : (2 : ENNReal) ≠ 0)

/-- Averaging the directional energy against a standard Gaussian gives the
squared Hilbert-Schmidt norm of a real-linear, complex-valued derivative. -/
theorem directional_moment (D : E →L[ℝ] ℂ) (b : OrthonormalBasis ι ℝ E) :
    (∫ v, ‖D v‖^2 ∂stdGaussian E) = ∑ i, ‖D (b i)‖^2 := by
  let R : StrongDual ℝ E := Complex.reCLM.comp D
  let I : StrongDual ℝ E := Complex.imCLM.comp D
  have hR : MemLp (fun v => R v) 2 (stdGaussian E) := R.comp_memLp' IsGaussian.memLp_two_id
  have hI : MemLp (fun v => I v) 2 (stdGaussian E) := I.comp_memLp' IsGaussian.memLp_two_id
  have hsR : Integrable (fun v => (R v)^2) (stdGaussian E) := by
    rw [← memLp_one_iff_integrable]
    simpa [Real.norm_eq_abs, sq_abs] using hR.norm_rpow (by norm_num : (2 : ENNReal) ≠ 0)
  have hsI : Integrable (fun v => (I v)^2) (stdGaussian E) := by
    rw [← memLp_one_iff_integrable]
    simpa [Real.norm_eq_abs, sq_abs] using hI.norm_rpow (by norm_num : (2 : ENNReal) ≠ 0)
  have hEq (v : E) : ‖D v‖^2 = (R v)^2 + (I v)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold R I
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, pow_two]
  simp only [hEq]
  rw [integral_add hsR hsI, real_second_moment R, real_second_moment I, Finset.sum_add_distrib]
  rw [← b.norm_dual R, ← b.norm_dual I]

#print axioms real_second_moment
#print axioms complex_second_integrable
#print axioms directional_moment

/-- The perturbation bound in the coordinates of any real orthonormal basis.
Only L² of the observable and integrated gradient energy are needed. -/
theorem mehler_difference_of_basis (a : ℝ) (ha : 0 < a) (h : E → ℂ) (D : E → E →L[ℝ] ℂ)
    (hD : ∀ x, HasFDerivAt h (D x) x) (hc : Continuous D)
    (hh : MemLp h 2 (stdGaussian E)) (b : OrthonormalBasis ι ℝ E)
    (hi : Integrable (fun x => ∑ i, ‖D x (b i)‖^2) (stdGaussian E)) :
    (∫ x, ‖(∫ y, h (BKLMGaussianPath.path x y a) ∂stdGaussian E) - h x‖^2 ∂stdGaussian E) ≤
      a^2 * (∫ x, ∑ i, ‖D x (b i)‖^2 ∂stdGaussian E) := by
  let γ := stdGaussian E
  let F : BKLMGaussianSmoothing.Seeds E → ℝ := fun p => ‖D p.1 p.2.1‖^2
  have ifun (x : E) : Integrable (fun z : E × E × E => F (x,z)) (γ.prod (γ.prod γ)) :=
    (complex_second_integrable (D x)).comp_fst _
  have eqfun (x : E) :
      (∫ z : E × E × E, F (x,z) ∂γ.prod (γ.prod γ)) = ∑ i, ‖D x (b i)‖^2 := by
    rw [integral_prod _ (ifun x)]
    change (∫ y, (∫ _z : E × E, ‖D x y‖^2 ∂γ.prod γ) ∂γ) = _
    simp [γ, directional_moment _ b]
  have hf : Measurable F := by
    dsimp [F]
    fun_prop
  have hiF : Integrable F (BKLMGaussianSmoothing.law E) := by
    change Integrable F (γ.prod (γ.prod (γ.prod γ)))
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall ifun, ?_⟩
    have heq (w : BKLMGaussianSmoothing.Seeds E) : ‖F w‖ = F w :=
      Real.norm_of_nonneg (sq_nonneg _)
    simp only [heq, eqfun]
    exact hi
  have he : (∫ w, F w ∂BKLMGaussianSmoothing.law E) = ∫ x, ∑ i, ‖D x (b i)‖^2 ∂γ := by
    change (∫ w, F w ∂γ.prod (γ.prod (γ.prod γ))) = _
    rw [integral_prod _ hiF]
    exact integral_congr_ae (Filter.Eventually.of_forall eqfun)
  rw [← he]
  exact BKLMGaussianPath.mehler_difference_of_energy a ha h D hD hc hh hiF

#print axioms mehler_difference_of_basis
end BKLMGaussianDirectional
