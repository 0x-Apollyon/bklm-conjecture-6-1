module

public import BKLMHermiteSpan
public import BKLMHermiteCorrelation
public import BKLMGaussianAnnihilator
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
public import Mathlib.Probability.Distributions.Gaussian.Fernique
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
open scoped ENNReal ComplexConjugate
noncomputable section
namespace BKLMHermiteComplete
open BKLMHermiteTensor BKLMHermiteMehler BKLMHermiteSpan BKLMHermiteCorrelation

variable {ι : Type*} [Fintype ι]

instance isGaussian_law : IsGaussian (law ι) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  apply (isGaussian_map_equiv_iff e).mp
  change IsGaussian ((law ι).map (WithLp.toLp 2))
  rw [map_pi_eq_stdGaussian]
  infer_instance

theorem continuous_mode (a : ι → ℕ) : Continuous (mode a) := by
  unfold mode
  apply continuous_finsetProd
  intro i _
  exact (Polynomial.continuous_aeval (Polynomial.hermite (a i))).comp (continuous_apply i)

theorem memLp_mode (a : ι → ℕ) : MemLp (mode a) 2 (law ι) :=
  (memLp_two_iff_integrable_sq (continuous_mode a).aestronglyMeasurable).2
    (by simpa only [pow_two] using integrable_mode_mul a a)

theorem real_ae_zero_of_modes (f : (ι → ℝ) → ℝ) (hf : Measurable f)
    (hf2 : MemLp f 2 (law ι)) (h : ∀ a : ι → ℕ, (∫ x, f x * mode a x ∂law ι) = 0) :
    f =ᵐ[law ι] 0 := by
  apply BKLMGaussianAnnihilator.ae_zero _ f hf hf2
  intro L n
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (linear_power_mem_span L.toLinearMap n)
  have he (x : ι → ℝ) : L x ^ n = ∑ a ∈ c.support, c a * mode a x := by
    have hh := congrFun hc x
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hh.symm
  simp_rw [he, Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => ?_)]
  · apply Finset.sum_eq_zero
    intro a _
    simp_rw [mul_left_comm (f _) (c a), integral_const_mul, h, mul_zero]
  · simp_rw [mul_left_comm (f _) (c a)]
    exact (hf2.integrable_mul (memLp_mode a)).const_mul _

theorem complex_ae_zero_of_modes (f : (ι → ℝ) → ℂ) (hf : Measurable f)
    (hf2 : MemLp f 2 (law ι))
    (h : ∀ a : ι → ℕ, (∫ x, f x * (mode a x : ℂ) ∂law ι) = 0) :
    f =ᵐ[law ι] 0 := by
  have hi (a : ι → ℕ) : Integrable (fun x => f x * (mode a x : ℂ)) (law ι) :=
    hf2.integrable_mul (memLp_mode a).ofReal
  have hr : (fun x => (f x).re) =ᵐ[law ι] 0 := by
    apply real_ae_zero_of_modes _ (Complex.continuous_re.measurable.comp hf)
      (Complex.reCLM.comp_memLp' hf2)
    intro a
    have hh := integral_re (hi a)
    rw [h] at hh
    simpa [Complex.mul_re] using hh
  have him : (fun x => (f x).im) =ᵐ[law ι] 0 := by
    apply real_ae_zero_of_modes _ (Complex.continuous_im.measurable.comp hf)
      (Complex.imCLM.comp_memLp' hf2)
    intro a
    have hh := integral_im (hi a)
    rw [h] at hh
    simpa [Complex.mul_im] using hh
  filter_upwards [hr, him] with x hx hy
  exact Complex.ext hx hy

def cmode (a : ι → ℕ) : Lp ℂ 2 (law ι) :=
  (memLp_mode a).ofReal.toLp (fun x => (mode a x : ℂ))

/-- The actual Hermite tensor modes have dense complex linear span in the
Gaussian L² of any finite coordinate space. -/
theorem dense_cmodes :
    Dense ((Submodule.span ℂ (Set.range (cmode (ι := ι)))) : Set (Lp ℂ 2 (law ι))) := by
  let K := Submodule.span ℂ (Set.range (cmode (ι := ι)))
  change Dense (K : Set (Lp ℂ 2 (law ι)))
  have hb : K.orthogonal = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro f hf
    have ha := Lp.aestronglyMeasurable f
    let g := ha.mk f
    have hg : Measurable g := ha.measurable_mk
    have hg' : (f : (ι → ℝ) → ℂ) =ᵐ[law ι] g := ha.ae_eq_mk
    have hg2 : MemLp g 2 (law ι) := (Lp.memLp f).ae_eq hg'
    have hg0 (a : ι → ℕ) : (∫ x, g x * (mode a x : ℂ) ∂law ι) = 0 := by
      have hz := (K.mem_orthogonal f).1 hf (cmode a) (Submodule.subset_span ⟨a,rfl⟩)
      rw [L2.inner_def] at hz
      rw [← hz]
      apply integral_congr_ae
      have hma : MemLp (fun x => (mode a x : ℂ)) 2 (law ι) := (memLp_mode a).ofReal
      filter_upwards [hg', hma.coeFn_toLp] with x hx hy
      change g x * (mode a x : ℂ) = inner ℂ (cmode a x) (f x)
      rw [RCLike.inner_apply, ← hx]
      change f x * (mode a x : ℂ) = f x * conj (cmode a x)
      change cmode a x = _ at hy
      rw [hy, Complex.conj_ofReal]
    exact Lp.ext ((hg'.trans (complex_ae_zero_of_modes g hg hg2 hg0)).trans
      (Lp.coeFn_zero ℂ 2 (law ι)).symm)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← K.orthogonal_orthogonal_eq_closure, hb, Submodule.bot_orthogonal_eq_top]

#print axioms real_ae_zero_of_modes
#print axioms complex_ae_zero_of_modes
#print axioms dense_cmodes
end BKLMHermiteComplete
