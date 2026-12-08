module

public import BKLMHermiteTensor
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Algebra.MvPolynomial.Eval
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open scoped BigOperators
open Polynomial Module
noncomputable section
namespace BKLMHermiteSpan

open BKLMHermiteOrthogonal BKLMHermiteMehler BKLMHermiteTensor

def seq : Polynomial.Sequence ℝ where
  elems' := hpoly
  degree_eq' n := by
    unfold hpoly
    rw [degree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℝ))]
    exact degree_hermite n

def basis : Basis ℕ ℝ (Polynomial ℝ) :=
  seq.basis (fun n => by
    change IsUnit (hpoly n).leadingCoeff
    have hm : (hpoly n).Monic := (hermite_monic n).map (Int.castRingHom ℝ)
    rw [hm.leadingCoeff]
    exact isUnit_one)

theorem eval_expansion (p : Polynomial ℝ) :
    ∃ c : ℕ →₀ ℝ, ∀ x : ℝ, p.eval x = ∑ n ∈ c.support, c n * H n x := by
  let c := basis.repr p
  refine ⟨c, fun x => ?_⟩
  -- `sum_repr` has a finite-index version; the Finsupp version works here.
  have hp : c.sum (fun n k => k • basis n) = p :=
    basis.linearCombination_repr p
  have hh := congrArg (Polynomial.eval x) hp
  simp only [Finsupp.sum, eval_finsetSum, eval_smul, smul_eq_mul] at hh
  have hb (n : ℕ) : (basis n).eval x = H n x := by
    simp only [basis, Polynomial.Sequence.basis_eq_self]
    exact eval_hpoly n x
  simp only [hb] at hh
  exact hh.symm

variable {ι : Type*} [Fintype ι]

def modes : Submodule ℝ ((ι → ℝ) → ℝ) := Submodule.span ℝ (Set.range (mode (ι := ι)))

/-- Products of univariate polynomials expand as finite sums of tensor Hermite modes. -/
theorem product_mem_span (p : ι → Polynomial ℝ) :
    (fun x : ι → ℝ => ∏ i, (p i).eval (x i)) ∈ (modes : Submodule ℝ ((ι → ℝ) → ℝ)) := by
  classical
  choose c hc using fun i => eval_expansion (p i)
  have he : (fun x : ι → ℝ => ∏ i, (p i).eval (x i)) =
      ∑ a ∈ Fintype.piFinset (fun i => (c i).support), (∏ i, c i (a i)) • mode a := by
    funext x
    simp_rw [hc]
    rw [Finset.prod_univ_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mode, Finset.prod_mul_distrib]
  rw [he]
  exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩))

/-- Every multivariate polynomial, evaluated on the real coordinate space,
lies in the algebraic span of the Hermite modes. -/
theorem polynomial_mem_span (p : MvPolynomial ι ℝ) :
    (fun x => MvPolynomial.eval x p) ∈ (modes : Submodule ℝ ((ι → ℝ) → ℝ)) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    convert Submodule.add_mem modes hp hq using 1
    ext x
    simp
  | monomial u a =>
    have hu := product_mem_span (fun i => (X : Polynomial ℝ)^u i)
    convert Submodule.smul_mem modes a hu using 1
    ext x
    simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, eval_pow, eval_X]
    congr 1
    change (∏ i ∈ u.support, x i ^ u i) = _
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

/-- In particular every power of every real linear form is in that span. -/
theorem linear_power_mem_span (L : (ι → ℝ) →ₗ[ℝ] ℝ) (n : ℕ) :
    (fun x => L x ^ n) ∈ (modes : Submodule ℝ ((ι → ℝ) → ℝ)) := by
  classical
  let p := ∑ i : ι, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i
  have he (x : ι → ℝ) : MvPolynomial.eval x p = L x := by
    simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hS : ∑ i : ι, x i • Pi.single i (1 : ℝ) = x := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Ne.symm hij]
      · simp
    calc
      _ = ∑ i : ι, L (x i • Pi.single i (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = L x := by rw [← map_sum, hS]
  convert polynomial_mem_span (p^n) using 1
  ext x
  rw [map_pow, he]

#print axioms eval_expansion
#print axioms product_mem_span
#print axioms polynomial_mem_span
#print axioms linear_power_mem_span
end BKLMHermiteSpan
