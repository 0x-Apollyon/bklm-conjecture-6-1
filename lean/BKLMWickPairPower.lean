module

public import Mathlib.Algebra.MvPolynomial.Basic
public import BKLMWickMonomial
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


noncomputable section
namespace BKLMWickPairPower
open MvPolynomial BKLMWickMonomial

def pair (A B C : ℝ) : MvPolynomial (Fin 3) ℝ :=
  monomial (exponents 1 1 0) A + monomial (exponents 1 0 1) B +
    monomial (exponents 0 1 1) C

def term (n j i : ℕ) (A B C : ℝ) : MvPolynomial (Fin 3) ℝ :=
  monomial (exponents (i+(j-i)) (i+(n-j)) ((j-i)+(n-j)))
    ((n.choose j : ℝ) * (j.choose i : ℝ) * A^i * B^(j-i) * C^(n-j))

theorem pair_pow (A B C : ℝ) (n : ℕ) :
    pair A B C ^ n = ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (j+1), term n j i A B C := by
  apply MvPolynomial.funext
  intro x
  simp only [pair, term, map_pow, map_add, map_sum, eval_three, pow_one, pow_zero, mul_one]
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [add_pow, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_pow, pow_add]
  ring

theorem coeff_pair_pow_of_matches (A B C : ℝ) (i j k : ℕ) :
    (pair A B C ^ (i+j+k)).coeff (exponents (i+j) (i+k) (j+k)) =
      ((i+j+k).choose (i+j) : ℝ) * ((i+j).choose i : ℝ) * A^i * B^j * C^k := by
  rw [pair_pow]
  simp only [coeff_sum, term]
  rw [Finset.sum_eq_single_of_mem (i+j) (by simp)]
  · rw [Finset.sum_eq_single_of_mem i (by simp)]
    · simp
    · intro x _ hx
      rw [coeff_monomial, if_neg]
      intro hh
      exact hx (mixed_injective hh).1
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro x hx
    have hxl : x ≤ l := by simpa using hx
    rw [coeff_monomial, if_neg]
    intro hh
    obtain ⟨h₁,h₂,_⟩ := mixed_injective hh
    exact hl (by omega)

theorem coeff_pair_pow_of_none (A B C : ℝ) (n p q r : ℕ)
    (h : ¬ ∃ i j k : ℕ, p=i+j ∧ q=i+k ∧ r=j+k) :
    (pair A B C ^ n).coeff (exponents p q r) = 0 := by
  rw [pair_pow]
  simp only [coeff_sum, term]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial, if_neg]
  intro hh
  obtain ⟨h₁,h₂,h₃⟩ := exponents_eq_iff.mp hh
  exact h ⟨i,j-i,n-j,h₁.symm,h₂.symm,h₃.symm⟩

#print axioms coeff_pair_pow_of_matches
#print axioms coeff_pair_pow_of_none
end BKLMWickPairPower
