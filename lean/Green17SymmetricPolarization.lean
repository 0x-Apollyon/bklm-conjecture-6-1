module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open Finset
open scoped BigOperators
namespace Green17SymmetricPolarization

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid E] [Module ℝ E]

/-- Signed finite polarization: on expanding over excluded inputs, exactly
surjective assignments survive inclusion-exclusion. -/
theorem signed (F : MultilinearMap ℝ (fun _ : I => E) ℝ) (v : I → E) :
    (∑ A ∈ (Finset.univ : Finset I).powerset,
      (-1:ℝ)^A.card * F (fun _ => ∑ i ∈ Finset.univ \ A, v i)) =
        ∑ p ∈ (Finset.univ : Finset (I → I)).filter Function.Surjective, F (v ∘ p) := by
  classical
  have hx (A : Finset I) :
      F (fun _ => ∑ i ∈ Finset.univ \ A, v i) =
        ∑ p : I → I, if ∀ i, p i ∉ A then F (v ∘ p) else 0 := by
    rw [F.map_sum_finset (fun _ i => v i) (fun _ => Finset.univ \ A)]
    have he : Fintype.piFinset (fun _ : I => Finset.univ \ A) =
        (Finset.univ : Finset (I → I)).filter (fun p => ∀ i, p i ∉ A) := by
      ext p
      simp [Fintype.mem_piFinset]
    rw [he,Finset.sum_filter]
    rfl
  simp_rw [hx, Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [mul_ite,mul_zero]
  rw [← Finset.sum_filter]
  let C : Finset I := Finset.univ.filter (fun j => ¬ ∃ i, p i = j)
  have hC : ((Finset.univ : Finset I).powerset.filter (fun A => ∀ i, p i ∉ A)) =
      C.powerset := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
    constructor
    · intro h j hj
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, fun ⟨i,hi⟩ => h i (hi ▸ hj)⟩
    · intro h i hi
      exact (Finset.mem_filter.mp (h hi)).2 ⟨i,rfl⟩
  rw [hC, ← Finset.sum_mul]
  have hs : (∑ A ∈ C.powerset, (-1:ℝ)^A.card) = if C = ∅ then 1 else 0 := by
    exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := C))
  have hsurj : C = ∅ ↔ Function.Surjective p := by
    constructor
    · intro h j
      by_contra h'
      have hm : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩
      simp [h] at hm
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun j hj => (Finset.mem_filter.mp hj).2 (h j)
  rw [hs]
  by_cases h : Function.Surjective p
  · simp [h, hsurj.mpr h]
  · have he : C ≠ ∅ := fun hz => h (hsurj.mp hz)
    simp [h,he]

/-- A finite symmetric real multilinear form is determined by its diagonal.
This allows the raw Gaussian pairing identity to use one-dimensional
Gaussian moments plus a pairing count, rather than coordinate independence. -/
theorem eq_of_diag (F G : MultilinearMap ℝ (fun _ : I => E) ℝ)
    (hF : ∀ (p : Equiv.Perm I) (v : I → E), F (v ∘ p) = F v)
    (hG : ∀ (p : Equiv.Perm I) (v : I → E), G (v ∘ p) = G v)
    (hdiag : ∀ x : E, F (fun _ => x) = G (fun _ => x)) :
    F = G := by
  classical
  ext v
  let S := (Finset.univ : Finset (I → I)).filter Function.Surjective
  have hsum : (∑ p ∈ S, F (v ∘ p)) = ∑ p ∈ S, G (v ∘ p) := by
    rw [← signed, ← signed]
    exact Finset.sum_congr rfl (fun _ _ => by rw [hdiag])
  have hh₁ (p : I → I) (hp : p ∈ S) : F (v ∘ p) = F v := by
    have hs : Function.Surjective p := (Finset.mem_filter.mp hp).2
    let e := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
    exact hF e v
  have hh₂ (p : I → I) (hp : p ∈ S) : G (v ∘ p) = G v := by
    have hs : Function.Surjective p := (Finset.mem_filter.mp hp).2
    let e := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
    exact hG e v
  rw [Finset.sum_congr rfl hh₁, Finset.sum_congr rfl hh₂] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  have hS : 0 < S.card := Finset.card_pos.mpr
    ⟨id,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Function.surjective_id⟩⟩
  exact mul_left_cancel₀ (by exact_mod_cast hS.ne') hsum

end Green17SymmetricPolarization

#print axioms Green17SymmetricPolarization.signed
#print axioms Green17SymmetricPolarization.eq_of_diag
