module

public import BKLMFrequencySplit
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Countable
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
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open Filter
namespace BKLMCyclicFrequencyProjection

theorem averaged_projection {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : Submodule ℚ V) (T : V →ₗ[ℚ] V) (hT : ∀ x, T (T (T x)) = x)
    (hB : ∀ x ∈ B, T x ∈ B) :
    ∃ P : V →ₗ[ℚ] V,
      (∀ x, P x ∈ B) ∧ (∀ x ∈ B, P x = x) ∧ (∀ x, P (T x) = T (P x)) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl B
  let p : V →ₗ[ℚ] V := B.subtype.comp (B.projectionOnto C hC)
  have hp (x : V) : p x ∈ B := (B.projectionOnto C hC x).property
  have hpx (x : V) (hx : x ∈ B) : p x = x := by
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hC (⟨x,hx⟩ : B))
  let P : V →ₗ[ℚ] V :=
    (1 / 3 : ℚ) • (p + T.comp (T.comp (p.comp T)) + T.comp (p.comp (T.comp T)))
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x
    change (1 / 3 : ℚ) • (p x + T (T (p (T x))) + T (p (T (T x)))) ∈ B
    exact B.smul_mem _ (B.add_mem (B.add_mem (hp _) (hB _ (hB _ (hp _)))) (hB _ (hp _)))
  · intro x hx
    change (1 / 3 : ℚ) • (p x + T (T (p (T x))) + T (p (T (T x)))) = x
    rw [hpx x hx, hpx _ (hB x hx), hpx _ (hB _ (hB x hx)), hT]
    module
  · intro x
    change (1 / 3 : ℚ) • (p (T x) + T (T (p (T (T x)))) + T (p (T (T (T x))))) =
      T ((1 / 3 : ℚ) • (p x + T (T (p (T x))) + T (p (T (T x)))))
    rw [map_smul, map_add, map_add, hT, hT]
    congr 1
    abel

variable {I : Type*} {E : I → Type*}
variable [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℚ (E i)]

/-- Bounded pieces may be clipped independently; the high pieces are unchanged. -/
theorem clip (U : Ultrafilter I) (f : ∀ i, E i)
    (hf : f ∈ BKLMFrequencySplit.bounded (K := ℚ) (U : Filter I)) :
    ∃ g : ∀ i, E i, (∃ R ≥ (0 : ℝ), ∀ i, ‖g i‖ ≤ R) ∧
      (∀ᶠ i in (U : Filter I), g i = f i) := by
  classical
  obtain ⟨R, hR⟩ := hf
  refine ⟨fun i => if ‖f i‖ ≤ R then f i else 0, ⟨max R 0, le_max_right _ _, ?_⟩, ?_⟩
  · intro i
    change ‖if ‖f i‖ ≤ R then f i else 0‖ ≤ max R 0
    split_ifs with hi
    · exact hi.trans (le_max_left _ _)
    · simp
  · filter_upwards [hR] with i hi
    exact if_pos hi

#print axioms averaged_projection
#print axioms clip
end BKLMCyclicFrequencyProjection
