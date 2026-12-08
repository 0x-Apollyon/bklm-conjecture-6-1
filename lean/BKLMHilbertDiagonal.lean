module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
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
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.MeanInequalitiesPow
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
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace BKLMHilbertDiagonal

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A cross pairing of two bounded maps that is diagonal on a Hilbert basis
extends to every vector, with a summable series of the actual squared coefficients. -/
theorem hasSum_diagonal [DecidableEq ι] (b : HilbertBasis ι ℂ E) (A B : E →L[ℂ] F) (d : ι → ℂ)
    (h : ∀ i j, inner ℂ (A (b i)) (B (b j)) = if i = j then d j else 0)
    (x : E) :
    HasSum (fun i => d i * (Complex.normSq (b.repr x i) : ℂ))
      (inner ℂ (A x) (B x)) := by
  classical
  have hev (j : ι) : A.adjoint (B (b j)) = d j • b j := by
    apply b.repr.injective
    ext i
    simp only [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_smul_right, h, orthonormal_iff_ite.mp b.orthonormal]
    split <;> simp_all
  let T : E →L[ℂ] ℂ := (innerSL ℂ (A x)).comp B
  have hs := (b.hasSum_repr x).mapL T
  have he (j : ι) : T (b.repr x j • b j) = d j * (Complex.normSq (b.repr x j) : ℂ) := by
    simp only [T, ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
      inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right A x, hev]
    have hconj : inner ℂ x (b j) = conj (b.repr x j) := by
      rw [HilbertBasis.repr_apply_apply, inner_conj_symm]
    rw [hconj, ← Complex.mul_conj]
    ring
  simpa only [he, T, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hs

#print axioms hasSum_diagonal
end BKLMHilbertDiagonal
