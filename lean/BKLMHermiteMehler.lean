module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Tactic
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
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Slope
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Order.Monotone.Extension
public import Mathlib.Order.SuccPred.IntervalSucc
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
open scoped NNReal

noncomputable section
namespace BKLMHermiteMehler

def gen (x t : ℝ) : ℝ := Real.exp (x * t - t ^ 2 / 2)

def H (n : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite n)

theorem gen_deriv_zero (n : ℕ) (x : ℝ) : iteratedDeriv n (gen x) 0 = H n x := by
  let g : ℝ → ℝ := fun y => Real.exp (-(y ^ 2 / 2))
  have he : gen x = fun t => Real.exp (x ^ 2 / 2) * g (x - t) := by
    ext t
    rw [gen, show Real.exp (x ^ 2 / 2) * g (x - t) =
      Real.exp (x ^ 2 / 2 + -((x-t)^2/2)) by exact (Real.exp_add _ _).symm]
    congr 1
    ring
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_sub]
  simp only [sub_zero, smul_eq_mul, g]
  rw [iteratedDeriv_eq_iterate, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  unfold H
  have hsign : (-1 : ℝ)^n * (-1)^n = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = ((-1 : ℝ)^n * (-1)^n) * (Real.exp (x^2/2) * Real.exp (-(x^2/2))) * Polynomial.aeval x (Polynomial.hermite n) := by ring
    _ = _ := by rw [hsign, ← Real.exp_add]; simp

theorem expPart_contDiff (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) := by fun_prop

theorem linExp_deriv (n : ℕ) (x t : ℝ) :
    iteratedDeriv n (fun s : ℝ => Real.exp (x*s)) t = x^n * Real.exp (x*t) := by
  rw [iteratedDeriv_comp_const_mul (by fun_prop : ContDiff ℝ n Real.exp)]
  have h : iteratedDeriv n Real.exp = Real.exp := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      exact Real.deriv_exp
  rw [h]

theorem pow_integrable (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x^n) (gaussianReal m v) := by
  simpa using (integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (X := fun x : ℝ => x) (μ := gaussianReal m v) (v := 0) (by simp) n)

theorem gen_exp (x : ℝ) : gen x =
    fun t => Real.exp (-(t^2/2)) * Real.exp (x*t) := by
  ext t
  unfold gen
  rw [← Real.exp_add]
  congr 1
  ring

/-- Gaussian averaging of a Hermite polynomial, by taking a finite jet of the MGF.
The variance may be zero. -/
theorem integral_H_gaussian (n : ℕ) (m : ℝ) (v : ℝ≥0) :
    (∫ x, H n x ∂gaussianReal m v) =
    iteratedDeriv n (fun t : ℝ => Real.exp (m*t + ((v:ℝ)-1)*t^2/2)) 0 := by
  let f := fun t : ℝ => Real.exp (-(t^2/2))
  let μ := gaussianReal m v
  have expand (x : ℝ) :
      H n x = ∑ i ∈ Finset.range (n+1),
        ((n.choose i : ℝ) * iteratedDeriv i f 0) * x^(n-i) := by
    rw [← gen_deriv_zero, gen_exp]
    rw [iteratedDeriv_fun_mul (expPart_contDiff n).contDiffAt (by fun_prop)]
    simp only [linExp_deriv, mul_zero, Real.exp_zero, mul_one, f]
  have mg : mgf id μ = fun t => Real.exp (m*t + (v:ℝ)*t^2/2) :=
    mgf_id_gaussianReal
  have hm : (fun t : ℝ => Real.exp (m*t + ((v:ℝ)-1)*t^2/2)) =
      fun t => f t * mgf id μ t := by
    rw [mg]
    ext t
    dsimp [f]
    rw [← Real.exp_add]
    congr 1
    ring
  have hmd : ContDiff ℝ n (mgf id μ) := by rw [mg]; fun_prop
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => (pow_integrable m v (n-i)).const_mul _)]
  simp_rw [integral_const_mul]
  rw [hm, iteratedDeriv_fun_mul (expPart_contDiff n).contDiffAt hmd.contDiffAt]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_mgf_zero (by simp [μ])]
  rfl

/-- Exact one-dimensional Mehler eigenfunction identity for every Hermite degree. -/
theorem mehler_H (n : ℕ) (r x : ℝ) (v : ℝ≥0) (hv : (v:ℝ) = 1-r^2) :
    (∫ y, H n y ∂gaussianReal (r*x) v) = r^n * H n x := by
  rw [integral_H_gaussian, hv]
  have he : (fun t : ℝ => Real.exp (r*x*t + (1-r^2-1)*t^2/2)) =
      fun t => gen x (r*t) := by
    ext t
    unfold gen
    congr 1
    ring
  rw [he, iteratedDeriv_comp_const_mul (by unfold gen; fun_prop)]
  simp only [mul_zero, gen_deriv_zero]


/-- Mehler on an affine refresh of a fixed standard Gaussian, including zero noise. -/
theorem mehler_refresh (n : ℕ) (r s x : ℝ) (hs : r^2+s^2=1) :
    (∫ y, H n (r*x+s*y) ∂gaussianReal 0 1) = r^n * H n x := by
  let v : ℝ≥0 := ⟨s^2, sq_nonneg s⟩
  have hc : Measurable (fun y : ℝ => r*x+s*y) := by fun_prop
  have hm : (gaussianReal 0 1).map (fun y : ℝ => r*x+s*y) =
      gaussianReal (r*x) v := by
    have hfun : (fun y : ℝ => r*x+s*y) =
        (fun z : ℝ => r*x+z) ∘ (fun y : ℝ => s*y) := rfl
    rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one, gaussianReal_map_const_add, zero_add, v]
    rfl
  have ha : AEStronglyMeasurable (H n) ((gaussianReal 0 1).map (fun y : ℝ => r*x+s*y)) :=
    (Polynomial.continuous_aeval (Polynomial.hermite n)).aestronglyMeasurable
  rw [← integral_map hc.aemeasurable ha, hm]
  exact mehler_H n r x v (by change s^2 = 1-r^2; linarith)

/-- Every polynomial is integrable against every real Gaussian, even at zero variance. -/
theorem polynomial_integrable (p : Polynomial ℝ) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x => p.eval x) (gaussianReal m v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact (pow_integrable m v n).const_mul a

#print axioms gen_deriv_zero
#print axioms integral_H_gaussian
#print axioms mehler_H
#print axioms mehler_refresh
#print axioms polynomial_integrable

end BKLMHermiteMehler
