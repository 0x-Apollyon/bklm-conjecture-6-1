module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


noncomputable section
namespace BKLMWickMonomial
open MvPolynomial

def exponents (p q r : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r

@[simp] theorem at0 (p q r : ℕ) : exponents p q r 0 = p := by simp [exponents]
@[simp] theorem at1 (p q r : ℕ) : exponents p q r 1 = q := by simp [exponents]
@[simp] theorem at2 (p q r : ℕ) : exponents p q r 2 = r := by simp [exponents]

theorem exponents_eq_iff {p q r a b c : ℕ} :
    exponents p q r = exponents a b c ↔ p = a ∧ q = b ∧ r = c := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun s : Fin 3 →₀ ℕ => s 0) h,
      by simpa using congrArg (fun s : Fin 3 →₀ ℕ => s 1) h,
      by simpa using congrArg (fun s : Fin 3 →₀ ℕ => s 2) h⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem eval_three (x : Fin 3 → ℝ) (p q r : ℕ) (a : ℝ) :
    eval x (monomial (exponents p q r) a) = a * x 0^p * x 1^q * x 2^r := by
  simp [exponents, monomial_add_single, ← C_mul_X_pow_eq_monomial]

/-- The three mixed monomials in the joint Gaussian generating function
encode a unique admissible number of edges for each pair of roles. -/
theorem mixed_injective {i j k i' j' k' : ℕ}
    (h : exponents (i+j) (i+k) (j+k) = exponents (i'+j') (i'+k') (j'+k')) :
    i = i' ∧ j = j' ∧ k = k' := by
  obtain ⟨h₁,h₂,h₃⟩ := exponents_eq_iff.mp h
  omega

theorem mixed_degree {i j k : ℕ} :
    (i+j) + (i+k) + (j+k) = 2 * (i+j+k) := by omega

#print axioms eval_three
#print axioms mixed_injective
end BKLMWickMonomial
