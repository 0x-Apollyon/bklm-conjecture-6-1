module

public import BKLMWickLeading
public import Mathlib.Algebra.Polynomial.Roots
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Topology.WithTopology

@[expose] public section


open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickRayPolynomial
open Polynomial BKLMWickLeading BKLMWickPureTensor
variable {ι J : Type*} [Fintype ι] [Fintype J]
local notation "V" => EuclideanSpace ℝ ι

def lowerCoeff (n i : ℕ) (u x : V) : ℝ :=
  ((n.choose (i+1) : ℝ) * iteratedDeriv (i+1)
    (fun t : ℝ => Real.exp ((-‖u‖^2/2)*t^2)) 0) *
  ⟪u,x⟫^(n-(i+1))

def topValue (n : ℕ) (c : J → ℝ) (u : J → V) (x : V) : ℝ :=
  ∑ w : Fin n → ι, tensor n c u w * power n x w

def rayWick (n : ℕ) (c : J → ℝ) (u : J → V) (x : V) : ℝ[X] :=
  monomial n (topValue n c u x) +
    ∑ j, ∑ i ∈ Finset.range n, monomial (n-(i+1)) (c j * lowerCoeff n i (u j) x)

omit [Fintype ι] in
theorem power_smul (n : ℕ) (x : V) (t : ℝ) (w : Fin n → ι) :
    power n (t • x) w = t^n * power n x w := by
  unfold power
  simp [PiLp.smul_apply, Finset.prod_mul_distrib]

theorem topValue_smul (n : ℕ) (c : J → ℝ) (u : J → V) (x : V) (t : ℝ) :
    topValue n c u (t • x) = topValue n c u x * t^n := by
  simp only [topValue, power_smul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem lowerCoeff_smul (n i : ℕ) (u x : V) (t : ℝ) :
    lowerCoeff n i u (t • x) = lowerCoeff n i u x * t^(n-(i+1)) := by
  simp only [lowerCoeff, real_inner_smul_right, mul_pow]
  ring

theorem rayWick_eval (n : ℕ) (c : J → ℝ) (u : J → V) (x : V) (t : ℝ) :
    (rayWick n c u x).eval t = wick n c u (t • x) := by
  rw [wick_leading]
  change (rayWick n c u x).eval t = topValue n c u (t • x) +
    ∑ j, ∑ i ∈ Finset.range n, c j * lowerCoeff n i (u j) (t • x)
  simp only [rayWick, eval_add, eval_monomial, eval_finsetSum, topValue_smul, lowerCoeff_smul,
    mul_assoc]

theorem rayWick_coeff (n : ℕ) (c : J → ℝ) (u : J → V) (x : V) :
    (rayWick n c u x).coeff n = topValue n c u x := by
  simp only [rayWick, coeff_add, coeff_monomial, if_true, finsetSum_coeff]
  suffices hh : (∑ j, ∑ i ∈ Finset.range n,
      if n-(i+1)=n then c j * lowerCoeff n i (u j) x else 0) = 0 by rw [hh, add_zero]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [if_neg (by omega)]

#print axioms rayWick_eval
#print axioms rayWick_coeff
end BKLMWickRayPolynomial
