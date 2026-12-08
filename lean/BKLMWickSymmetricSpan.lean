module

public import Green17SymmetricPolarization
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Span.Basic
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
namespace BKLMWickSymmetricSpan

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

def pure (u : ι → ℝ) (w : I → ι) : ℝ := ∏ i, u (w i)

def powers : Submodule ℝ ((I → ι) → ℝ) := Submodule.span ℝ (Set.range (pure (I:=I) (ι:=ι)))

def basisWord (v w : I → ι) : ℝ :=
  ∏ i, if v i = w i then 1 else 0

def perms : Finset (I → I) := Finset.univ.filter Function.Surjective

def orbit (v w : I → ι) : ℝ := ∑ p ∈ perms (I:=I), basisWord (v ∘ p) w

def polarMap (w : I → ι) : MultilinearMap ℝ (fun _ : I => ι → ℝ) ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ I ℝ).compLinearMap (fun i => LinearMap.proj (w i))

omit [Fintype ι] in
theorem orbit_mem (v : I → ι) : orbit v ∈ powers := by
  classical
  let e (j : I) (a : ι) : ℝ := if v j = a then 1 else 0
  have he : orbit v =
    ∑ A ∈ (Finset.univ : Finset I).powerset,
      ((-1 : ℝ)^A.card) • pure (∑ i ∈ Finset.univ \ A, e i) := by
    funext w
    have h := Green17SymmetricPolarization.signed (polarMap w) e
    simpa [orbit, perms, basisWord, pure, polarMap, e, Pi.smul_apply, Pi.smul_def,
      Finset.sum_apply] using h.symm
  rw [he]
  exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_,rfl⟩)

omit [Fintype ι] [DecidableEq I] in
theorem basisWord_eq (v w : I → ι) :
    basisWord v w = if v=w then 1 else 0 := by
  classical
  by_cases h : v=w
  · subst w
    simp [basisWord]
  · have hh : ∃ i, v i ≠ w i := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := hh
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem symmetric_mem_powers (A : (I → ι) → ℝ)
    (hA : ∀ (v : I → ι) (p : Equiv.Perm I), A (v ∘ p) = A v) :
    A ∈ powers := by
  classical
  let S := perms (I:=I)
  have hS : (S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨id,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Function.surjective_id⟩⟩).ne'
  have he (w : I → ι) : ∑ v, A v * orbit v w = (S.card : ℝ)*A w := by
    unfold orbit
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hp (p : I → I) (hp : p ∈ S) : ∑ v, A v * basisWord (v ∘ p) w = A w := by
      have hs := (Finset.mem_filter.mp hp).2
      let P := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
      have heq (v : I → ι) : v ∘ p = w ↔ v = w ∘ P.symm := by
        constructor
        · intro h
          funext i
          have h' := congrFun h (P.symm i)
          change v (P (P.symm i)) = w (P.symm i) at h'
          simpa only [P.apply_symm_apply, Function.comp_apply] using h'
        · rintro rfl
          funext i
          change w (P.symm (P i)) = w i
          simp
      simp_rw [basisWord_eq, heq, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp [hA]
    change (∑ p ∈ S, ∑ v, A v * basisWord (v ∘ p) w) = _
    rw [Finset.sum_congr rfl hp]
    simp [nsmul_eq_mul]
  have hmem : (∑ v, A v • orbit v) ∈ powers :=
    Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (orbit_mem v)
  have hae : (∑ v, A v • orbit v) = (S.card : ℝ) • A := by
    funext w
    simpa [Pi.smul_apply, Finset.sum_apply] using he w
  rw [hae] at hmem
  have hi := Submodule.smul_mem _ ((S.card : ℝ)⁻¹) hmem
  simpa [smul_smul,hS] using hi

#print axioms symmetric_mem_powers
end BKLMWickSymmetricSpan
