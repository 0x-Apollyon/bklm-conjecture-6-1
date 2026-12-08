module

public import BKLMTakagiIntertwining
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open Matrix WithLp
open scoped ComplexConjugate Matrix InnerProductSpace
noncomputable section
namespace BKLMTakagiUnitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_embed {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ↪ τ)
    (f : τ → ℂ) (hz : ∀ t, t ∉ Set.range e → f t = 0) :
    (∑ t, f t) = ∑ s, f (e s) := by
  classical
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ ht
  apply hz t
  rintro ⟨s,rfl⟩
  exact ht (Finset.mem_map.mpr ⟨s,Finset.mem_univ _,rfl⟩)

/-- Complete the positive Takagi columns to an actual unitary coordinate
system, assigning zero to the added singular modes. -/
theorem exists_unitary (A : Matrix ι ι ℂ) (hA : Aᵀ = A) :
    ∃ (U : Matrix ι ι ℂ) (σ : ι → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ k, 0 ≤ σ k) ∧
      A = (U * diagonal (fun k => (σ k : ℂ))) * Uᵀ := by
  classical
  obtain ⟨L,z,hz,hrebuild⟩ := BKLMPositiveTakagi.takagi A hA
  let K := {k : ι ⊕ ι // 0 < L k}
  let v (k : K) : EuclideanSpace ℂ ι := toLp 2 (z k.val)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change dotProduct (fun k => conj (z i.val k)) (z j.val) = _
    rw [hz i.val j.val i.property j.property]
    split <;> rename_i h
    · rw [if_pos (Subtype.ext h)]
    · rw [if_neg (fun h' => h (congrArg Subtype.val h'))]
  obtain ⟨F,b,hsub,hb⟩ := hv.toSubtypeRange.exists_orthonormalBasis_extension
  have hc : Fintype.card F = Fintype.card ι := by
    rw [Fintype.card_coe, ← Module.finrank_eq_card_finset_basis b.toBasis,
      finrank_euclideanSpace]
  let E : F ≃ ι := Fintype.equivOfCardEq hc
  let b' := b.reindex E
  let e₀ (k : K) : F := ⟨v k, hsub ⟨k,rfl⟩⟩
  let e : K ↪ ι := ⟨fun k => E (e₀ k),fun k l h =>
    hv.linearIndependent.injective (congrArg Subtype.val (E.injective h))⟩
  have he (k : K) : b' (e k) = v k := by
    change b.reindex E (E (e₀ k)) = _
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]
    exact congrFun hb (e₀ k)
  let U : Matrix ι ι ℂ := fun i k => (b' k).ofLp i
  let σ (i : ι) : ℝ := if h : ∃ k : K, e k = i then L h.choose.val else 0
  have hσ (k : K) : σ (e k) = L k.val := by
    have h : ∃ l : K, e l = e k := ⟨k,rfl⟩
    dsimp only [σ]
    rw [dif_pos h, e.injective h.choose_spec]
  have hU : Uᴴ * U = 1 := by
    ext i j
    change (∑ k, conj ((b' i).ofLp k) * (b' j).ofLp k) = (1 : Matrix ι ι ℂ) i j
    have hh : ⟪b' i, b' j⟫_ℂ = ∑ k, conj ((b' i).ofLp k) * (b' j).ofLp k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [← hh, orthonormal_iff_ite.mp b'.orthonormal, Matrix.one_apply]
  refine ⟨U,σ,hU,mul_eq_one_comm.mp hU,?_,?_⟩
  · intro k
    dsimp only [σ]
    split
    · rename_i hk
      exact hk.choose.property.le
    · exact le_rfl
  · ext i j
    have hs (f : (ι ⊕ ι) → ℂ) : (∑ k with 0 < L k, f k) = ∑ k : K, f k :=
      Finset.sum_subtype _ (fun _ => by simp) f
    rw [hrebuild, Matrix.mul_apply, hs]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [sum_embed e _]
    · apply Finset.sum_congr rfl
      intro k _
      simp only [hσ, U, he, v]
      ring
    · intro k hk
      have hp : ¬ ∃ l : K, e l = k := hk
      simp [σ, hp]

#print axioms exists_unitary
end BKLMTakagiUnitary
