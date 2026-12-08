module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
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


open Matrix
noncomputable section
namespace BKLMTensorPowerIsometry
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def tensorMatrix (n : ℕ) (U : Matrix κ ι ℝ) : Matrix (Fin n → κ) (Fin n → ι) ℝ :=
  fun x y => ∏ i, U (x i) (y i)

omit [Fintype ι] in
theorem gram (n : ℕ) (U : Matrix κ ι ℝ) (y z : Fin n → ι) :
    ((tensorMatrix n U)ᵀ * tensorMatrix n U) y z = ∏ i, (Uᵀ*U) (y i) (z i) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, tensorMatrix, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => U k (y i) * U k (z i))).symm

omit [Fintype ι] in
/-- Word-coordinate tensor powers preserve rectangular column isometry,
including a zero-length split. -/
theorem isometry [DecidableEq ι] (n : ℕ) (U : Matrix κ ι ℝ) (hU : Uᵀ*U=1) :
    (tensorMatrix n U)ᵀ * tensorMatrix n U = 1 := by
  ext y z
  rw [gram,hU]
  by_cases h : y=z
  · subst z
    simp
  · rw [Matrix.one_apply_ne h]
    have hh : ∃ i, y i ≠ z i := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := hh
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.one_apply_ne hi

omit [Fintype κ] in
theorem apply_pure (n : ℕ) (U : Matrix κ ι ℝ) (u : ι → ℝ) (x : Fin n → κ) :
    (tensorMatrix n U *ᵥ (fun y => ∏ i, u (y i))) x =
      ∏ i, (U *ᵥ u) (x i) := by
  simp only [Matrix.mulVec, dotProduct, tensorMatrix, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => U (x i) j * u j)).symm

#print axioms isometry
#print axioms apply_pure
end BKLMTensorPowerIsometry
