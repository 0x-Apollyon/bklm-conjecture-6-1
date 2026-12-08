module

public import BKLMHermiteSpan
public import BKLMHermiteCorrelation
public import Mathlib.Algebra.MvPolynomial.Degrees
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Torsion.Field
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


open scoped BigOperators
open Polynomial Module
noncomputable section
namespace BKLMHermiteDegreeSpan

open BKLMHermiteOrthogonal BKLMHermiteMehler BKLMHermiteTensor BKLMHermiteCorrelation

def seq : Polynomial.Sequence ℝ where
  elems' := hpoly
  degree_eq' n := by
    unfold hpoly
    rw [Polynomial.degree_map_eq_of_injective
      (Int.cast_injective : Function.Injective (Int.castRingHom ℝ))]
    exact degree_hermite n

theorem pow_expansion (d : ℕ) :
    ∃ c : ℕ →₀ ℝ, (∀ n ∈ c.support, n ≤ d) ∧
      ∀ x : ℝ, x^d = ∑ n ∈ c.support, c n * H n x := by
  have hmu : ∀ n ≤ d, IsUnit (seq n).leadingCoeff := by
    intro n _
    change IsUnit (hpoly n).leadingCoeff
    have hm : (hpoly n).Monic := (hermite_monic n).map (Int.castRingHom ℝ)
    rw [hm.leadingCoeff]
    exact isUnit_one
  have hp : (X : Polynomial ℝ)^d ∈ Submodule.span ℝ (seq '' Set.Iic d) := by
    rw [seq.span_degreeLE hmu, mem_degreeLE, degree_X_pow]
  obtain ⟨c, hc, he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hp
  refine ⟨c, fun n hn => (Finsupp.mem_supported ℝ c).mp hc hn, fun x => ?_⟩
  have hh := congrArg (Polynomial.eval x) he
  change ((Finsupp.linearCombination ℝ (⇑seq)) c).eval x = _ at hh
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, eval_finsetSum, eval_smul,
    smul_eq_mul, eval_pow, eval_X] at hh
  change (∑ n ∈ c.support, c n * (hpoly n).eval x) = x^d at hh
  simpa only [eval_hpoly] using hh.symm

variable {ι : Type*} [Fintype ι]

def modes (D : ℕ) : Submodule ℂ ((ι → ℝ) → ℂ) :=
  Submodule.span ℂ ((fun a (x : ι → ℝ) => (mode a x : ℂ)) ''
    {a : ι → ℕ | BKLMHermiteTensor.degree a ≤ D})

/-- Each multivariate monomial has a Hermite expansion whose total degree
does not exceed the sum of its exponents. -/
theorem monomial_mem (d : ι → ℕ) (D : ℕ) (hd : (∑ i, d i) ≤ D) :
    (fun x : ι → ℝ => ((∏ i, x i ^ d i : ℝ) : ℂ)) ∈ modes D := by
  classical
  choose c hc he using fun i => pow_expansion (d i)
  have hx : (fun x : ι → ℝ => ((∏ i, x i ^ d i : ℝ) : ℂ)) =
      ∑ a ∈ Fintype.piFinset (fun i => (c i).support),
        ((∏ i, c i (a i) : ℝ) : ℂ) • (fun x : ι → ℝ => (mode a x : ℂ)) := by
    funext x
    simp_rw [he]
    rw [Finset.prod_univ_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, mode, Finset.prod_mul_distrib]
  rw [hx]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨a,?_,rfl⟩
  exact (Finset.sum_le_sum (fun i _ => hc i (a i) (Fintype.mem_piFinset.mp ha i))).trans hd

/-- Every polynomial on real Gaussian coordinates has an exact finite complex
Hermite expansion with no increase in total degree. -/
theorem polynomial_expansion (p : MvPolynomial ι ℂ) (D : ℕ) (hp : p.totalDegree ≤ D) :
    ∃ (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ),
      (∀ a ∈ t, BKLMHermiteTensor.degree a ≤ D) ∧
      ∀ x : ι → ℝ, MvPolynomial.eval (fun i => (x i : ℂ)) p = series t c x := by
  classical
  have h : (fun x : ι → ℝ => MvPolynomial.eval (fun i => (x i : ℂ)) p) ∈ modes D := by
    have he : (fun x : ι → ℝ => MvPolynomial.eval (fun i => (x i : ℂ)) p) =
        ∑ d ∈ p.support, p.coeff d • (fun x : ι → ℝ =>
          ((∏ i, x i ^ d i : ℝ) : ℂ)) := by
      funext x
      conv_lhs => rw [p.as_sum]
      simp only [map_sum, MvPolynomial.eval_monomial, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Complex.ofReal_prod, Complex.ofReal_pow]
      apply Finset.sum_congr rfl
      intro d _
      congr 1
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      simp [Finsupp.notMem_support_iff.mp hi]
    rw [he]
    apply Submodule.sum_mem
    intro d hd
    apply Submodule.smul_mem
    apply monomial_mem
    have hh := (MvPolynomial.le_totalDegree hd).trans hp
    have hsum : d.sum (fun (_ : ι) n => n) = ∑ i, d i := by
      unfold Finsupp.sum
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact Finsupp.notMem_support_iff.mp hi
    rwa [← hsum]
  obtain ⟨c, hc, he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp h
  refine ⟨c.support,c,fun a ha => (Finsupp.mem_supported ℂ c).mp hc ha, fun x => ?_⟩
  have hval := congrFun he x
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hval
  exact hval.symm

#print axioms pow_expansion
#print axioms monomial_mem
#print axioms polynomial_expansion
end BKLMHermiteDegreeSpan
