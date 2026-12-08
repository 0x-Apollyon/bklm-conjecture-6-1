module

public import Mathlib.Data.Matrix.Mul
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
namespace BKLMFlatteningIsometricTransport
variable {a b c d : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d]

theorem dot_isometry [DecidableEq a] (U : Matrix b a ℝ) (hU : Uᵀ*U=1) (x : a → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

theorem adjoint_contract [DecidableEq a] (U : Matrix b a ℝ) (hU : Uᵀ*U=1) (y : b → ℝ) :
    (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ y) ≤ y ⬝ᵥ y := by
  let z := Uᵀ *ᵥ y
  let w := U *ᵥ z
  have hw : w ⬝ᵥ w = z ⬝ᵥ z := dot_isometry U hU z
  have hyw : y ⬝ᵥ w = z ⬝ᵥ z := (Matrix.dotProduct_transpose_mulVec U z y).symm
  have hwy : w ⬝ᵥ y = z ⬝ᵥ z := (dotProduct_comm _ _).trans hyw
  have hn : 0 ≤ (y-w) ⬝ᵥ (y-w) := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hw,hyw,hwy] at hn
  linarith

/-- Transport a flattening through independent column isometries at the
two word blocks without enlarging its actual Euclidean operator bound. -/
theorem operator_transport [DecidableEq a] [DecidableEq c]
    (U : Matrix b a ℝ) (V : Matrix d c ℝ) (A : Matrix a c ℝ)
    (hU : Uᵀ*U=1) (hV : Vᵀ*V=1) (κ : ℝ)
    (hA : ∀ x : c → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ κ^2 * (x ⬝ᵥ x))
    (y : d → ℝ) :
    ((U*A*Vᵀ)*ᵥ y) ⬝ᵥ ((U*A*Vᵀ)*ᵥ y) ≤ κ^2 * (y ⬝ᵥ y) := by
  simp only [← Matrix.mulVec_mulVec, dot_isometry U hU]
  exact (hA (Vᵀ *ᵥ y)).trans
    (mul_le_mul_of_nonneg_left (adjoint_contract V hV y) (sq_nonneg _))

#print axioms operator_transport
end BKLMFlatteningIsometricTransport
