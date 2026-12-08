module

public import BKLMHermiteOrthogonal
public import BKLMHermiteTensor
public import Mathlib.Algebra.Polynomial.Eval.Degree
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


noncomputable section
namespace BKLMHermiteRayPolynomial
open Polynomial BKLMHermiteOrthogonal BKLMHermiteTensor

variable {ι : Type*} [Fintype ι]

theorem hpoly_degree (n : ℕ) : (hpoly n).natDegree = n := by
  rw [hpoly, natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℝ)),
    natDegree_hermite]

theorem hpoly_top (n : ℕ) : (hpoly n).coeff n = 1 := by
  simp [hpoly, coeff_map, coeff_hermite_self]

theorem poly_prod_top {I : Type*} (s : Finset I) (P : I → ℝ[X]) (d : I → ℕ)
    (h : ∀ i ∈ s, (P i).natDegree ≤ d i) :
    (∏ i ∈ s, P i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, P i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (P i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hh := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hk := h i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add hk hh.1),
      (coeff_mul_add_eq_of_natDegree_le hk hh.1).trans (congrArg ((P i).coeff (d i) * ·) hh.2)⟩

def rayMode (a : ι → ℕ) (x : ι → ℝ) : ℝ[X] :=
  ∏ i, (hpoly (a i)).comp (C (x i) * X)

theorem rayMode_eval (a : ι → ℕ) (x : ι → ℝ) (t : ℝ) :
    (rayMode a x).eval t = mode a (fun i => t * x i) := by
  simp only [rayMode, mode, eval_prod, eval_comp, eval_mul, eval_C, eval_X, eval_hpoly]
  exact Finset.prod_congr rfl fun i _ => congrArg (BKLMHermiteMehler.H (a i)) (mul_comm _ _)

theorem rayMode_coeff (a : ι → ℕ) (x : ι → ℝ) :
    (rayMode a x).coeff (degree a) = ∏ i, x i ^ a i := by
  have h (i : ι) : ((hpoly (a i)).comp (C (x i) * X)).natDegree ≤ a i := by
    apply natDegree_comp_le.trans
    rw [hpoly_degree]
    exact (Nat.mul_le_mul_left _ (natDegree_mul_le.trans (by simp))).trans_eq (Nat.mul_one _)
  have ht := (poly_prod_top Finset.univ (fun i => (hpoly (a i)).comp (C (x i) * X)) a
    (fun i _ => h i)).2
  simpa [rayMode,BKLMHermiteTensor.degree,comp_C_mul_X_coeff,hpoly_top] using ht

#print axioms rayMode_eval
#print axioms rayMode_coeff
end BKLMHermiteRayPolynomial
