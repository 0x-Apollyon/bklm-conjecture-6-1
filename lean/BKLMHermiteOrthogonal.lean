module

public import BKLMHermiteMehler
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal
noncomputable section
namespace BKLMHermiteOrthogonal

open BKLMHermiteMehler

local notation "γ" => gaussianReal 0 1
def pdf : ℝ → ℝ := gaussianPDFReal 0 1

def hpoly (n : ℕ) : Polynomial ℝ := (hermite n).map (Int.castRingHom ℝ)

@[simp] theorem eval_hpoly (n : ℕ) (x : ℝ) :
    (hpoly n).eval x = H n x := by
  simp [hpoly, H, eval_map, aeval_def, eval₂_eq_sum]

theorem pdf_eq : pdf =
    fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(x^2/2)) := by
  ext x
  simp [pdf, gaussianPDFReal, div_eq_mul_inv]

theorem pdfDiff (n : ℕ) : ContDiff ℝ n pdf := by rw [pdf_eq]; fun_prop

theorem pdf_deriv (n : ℕ) (x : ℝ) :
    iteratedDeriv n pdf x = (-1 : ℝ)^n * H n x * pdf x := by
  rw [pdf_eq, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
    Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  unfold H
  ring

theorem pdf_integrable (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x * pdf x) := by
  have h := polynomial_integrable p 0 1
  rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)] at h
  have h' := (integrable_withDensity_iff_integrable_smul'
    (μ := (volume : Measure ℝ)) (measurable_gaussianPDF 0 1)
      (ae_of_all _ (fun x => gaussianPDF_lt_top (μ := 0) (v := 1) (x := x)))).mp h
  simpa [pdf, mul_comm] using h'

theorem pdf_iter_integrable (p : Polynomial ℝ) (n : ℕ) :
    Integrable (fun x => p.eval x * iteratedDeriv n pdf x) := by
  have h := (pdf_integrable (p * hpoly n)).const_mul ((-1 : ℝ)^n)
  convert h using 1
  ext x
  simp only [pdf_deriv, eval_mul, eval_hpoly]
  ring

/-- Gaussian integration by parts iterated exactly n times, against any polynomial. -/
theorem gaussian_H_parts (n : ℕ) (p : Polynomial ℝ) :
    (∫ x, p.eval x * H n x ∂γ) = ∫ x, (derivative^[n] p).eval x ∂γ := by
  have aux (q : Polynomial ℝ) (k : ℕ) :
      (∫ x, q.eval x * iteratedDeriv k pdf x) =
      (-1 : ℝ)^k * (∫ x, (derivative^[k] q).eval x * pdf x) := by
    induction k generalizing q with
    | zero => simp [iteratedDeriv_zero]
    | succ k ih =>
      have hu (x : ℝ) : HasDerivAt (fun y => q.eval y) (q.derivative.eval x) x :=
        q.hasDerivAt x
      have hv (x : ℝ) : HasDerivAt (iteratedDeriv k pdf) (iteratedDeriv (k+1) pdf x) x := by
        rw [iteratedDeriv_succ]
        apply DifferentiableAt.hasDerivAt
        exact (ContDiff.differentiable_iteratedDeriv k (pdfDiff (k+1)) (by exact_mod_cast Nat.lt_succ_self k)).differentiableAt
      rw [integral_mul_deriv_eq_deriv_mul_of_integrable
          (fun x _ => hu x) (fun x _ => hv x)
          (pdf_iter_integrable q (k+1)) (pdf_iter_integrable q.derivative k)
          (pdf_iter_integrable q k)]
      rw [ih, Function.iterate_succ_apply, pow_succ]
      ring
  have h := aux p n
  simp_rw [pdf_deriv] at h
  have hleft : (∫ x, p.eval x * ((-1 : ℝ)^n * H n x * pdf x)) =
      (-1 : ℝ)^n * (∫ x, (p.eval x * H n x) * pdf x) := by
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  rw [hleft] at h
  have hc : (-1 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  replace h := mul_left_cancel₀ hc h
  simp_rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    smul_eq_mul]
  simpa [pdf, mul_comm] using h

theorem integral_H_mul_H (n m : ℕ) :
    (∫ x, H n x * H m x ∂γ) = if n = m then (n.factorial : ℝ) else 0 := by
  have hd (k : ℕ) : (hpoly k).natDegree = k := by
    rw [hpoly, natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℝ)),
      natDegree_hermite]
  have hn (k : ℕ) : (hpoly k).coeff k = 1 := by
    simp [hpoly, coeff_map, coeff_hermite_self]
  have diag (k : ℕ) : derivative^[k] (hpoly k) = C (k.factorial : ℝ) := by
    ext j
    by_cases hj : j = 0
    · subst j
      simp [coeff_iterate_derivative, Nat.descFactorial_self, hn]
    · have hlt : (hpoly k).natDegree < j+k := by rw [hd]; omega
      rw [coeff_iterate_derivative, coeff_eq_zero_of_natDegree_lt hlt, smul_zero, coeff_C]
      simp [hj]
  have zero (k l : ℕ) (hkl : l < k) :
      (∫ x, H l x * H k x ∂γ) = 0 := by
    simp_rw [← eval_hpoly l]
    have hh : (hpoly l).natDegree < k := by rwa [hd]
    rw [gaussian_H_parts, iterate_derivative_eq_zero hh]
    simp
  rcases lt_trichotomy n m with lt | eq | gt
  · rw [zero m n lt, if_neg (ne_of_lt lt)]
  · subst m
    have hEq : (∫ x, H n x * H n x ∂γ) = ∫ x, (hpoly n).eval x * H n x ∂γ := by
      simp only [eval_hpoly]
    rw [hEq] 
    rw [gaussian_H_parts, diag]
    simp
  · simp_rw [mul_comm (H n _) (H m _)]
    rw [zero n m gt, if_neg (ne_of_gt gt)]

#print axioms gaussian_H_parts
#print axioms integral_H_mul_H
end BKLMHermiteOrthogonal
