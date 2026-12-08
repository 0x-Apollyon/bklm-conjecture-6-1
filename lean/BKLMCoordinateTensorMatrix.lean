module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Basic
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


open scoped BigOperators Matrix
noncomputable section
namespace BKLMCoordinateTensorMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)

def tensor (A : ι → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (ι → Fin n) (ι → Fin n) ℂ := fun x y => ∏ i, A i (x i) (y i)

theorem tensor_mul (A B : ι → Matrix (Fin n) (Fin n) ℂ) :
    tensor n A * tensor n B = tensor n (fun i => A i * B i) := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  change (∑ z : ι → Fin n, (∏ i, A i (x i) (z i)) * (∏ i, B i (z i) (y i))) =
    ∏ i, (A i * B i) (x i) (y i)
  simp only [Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableEq ι] in
theorem tensor_conjTranspose (A : ι → Matrix (Fin n) (Fin n) ℂ) :
    (tensor n A)ᴴ = tensor n (fun i => (A i)ᴴ) := by
  ext x y
  change star (∏ i, A i (y i) (x i)) = ∏ i, star (A i (y i) (x i))
  rw [star_prod]


def coordinate (j : ι) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (ι → Fin n) (ι → Fin n) ℂ := tensor n (fun i => if i = j then A else 1)

theorem coordinate_mul (j : ι) (A B : Matrix (Fin n) (Fin n) ℂ) :
    coordinate n j A * coordinate n j B = coordinate n j (A*B) := by
  unfold coordinate
  rw [tensor_mul]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h]

theorem coordinate_conjTranspose (j : ι) (A : Matrix (Fin n) (Fin n) ℂ) :
    (coordinate n j A)ᴴ = coordinate n j Aᴴ := by
  unfold coordinate
  rw [tensor_conjTranspose]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h]

theorem coordinate_apply (j : ι) (A : Matrix (Fin n) (Fin n) ℂ)
    (x y : ι → Fin n) :
    coordinate n j A x y = A (x j) (y j) * ∏ i ∈ Finset.univ.erase j,
      (1 : Matrix (Fin n) (Fin n) ℂ) (x i) (y i) := by
  unfold coordinate tensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [if_true]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [if_neg (Finset.ne_of_mem_erase hi)]

theorem coordinate_add (j : ι) (A B : Matrix (Fin n) (Fin n) ℂ) :
    coordinate n j (A+B) = coordinate n j A + coordinate n j B := by
  ext x y
  simp only [coordinate_apply, Matrix.add_apply, add_mul]

theorem coordinate_sub (j : ι) (A B : Matrix (Fin n) (Fin n) ℂ) :
    coordinate n j (A-B) = coordinate n j A - coordinate n j B := by
  ext x y
  simp only [coordinate_apply, Matrix.sub_apply, sub_mul]

theorem coordinate_commute_ne (j k : ι) (h : j ≠ k) (A B : Matrix (Fin n) (Fin n) ℂ) :
    Commute (coordinate n j A) (coordinate n k B) := by
  unfold Commute SemiconjBy coordinate
  rw [tensor_mul, tensor_mul]
  congr 1
  funext i
  by_cases hj : i = j
  · subst i
    simp [h]
  · by_cases hk : i = k <;> simp [hj, hk, Ne.symm h]

theorem coordinate_commute (j k : ι) (A : Matrix (Fin n) (Fin n) ℂ) :
    Commute (coordinate n j A) (coordinate n k A) := by
  by_cases h : j = k
  · subst k
    rfl
  · exact coordinate_commute_ne n j k h A A

#print axioms tensor_mul
#print axioms coordinate_commute
end BKLMCoordinateTensorMatrix
