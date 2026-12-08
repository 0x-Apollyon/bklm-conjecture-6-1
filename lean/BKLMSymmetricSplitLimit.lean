module

public import BKLMSymmetricSplitProjection
public import Mathlib.Order.Filter.Ultrafilter.Basic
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
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMSymmetricSplitLimit

open BKLMSymmetricSplitWitness BKLMSymmetricSplitProjection
variable {I : Type*} {ι : I → Type*} [∀ i, Fintype (ι i)]
local notation "W" => fun (i : I) (n : ℕ) => Fin n → ι i
local notation "H" => fun (i : I) (n : ℕ) => EuclideanSpace ℝ (W i n)

/-- The concrete split witnesses can be chosen on the original ultrafilter.
A fixed coefficient κ already certifies a gain of at least κ² on its bad
set: no convergence of the individual test factors is necessary. -/
theorem eventual_bound_of_minimal {a r : ℕ} (U : Ultrafilter I)
    (A : ∀ i, H i (a+r)) (hA : ∀ i, Sym (A i).ofLp) (e m κ : ℝ)
    (hκ : 0 < κ) (hgap : e - m < κ^2)
    (hE : Tendsto (fun i => ‖A i‖^2) (U : Filter I) (𝓝 e))
    (hmin : ∀ (v : ∀ i, W i a → ℝ) (u : ∀ i, W i r → ℝ),
      (∀ i, Sym (v i) ∧ Sym (u i) ∧ normSq (v i) ≤ 1 ∧ normSq (u i) ≤ 1) →
      ∃ l, m ≤ l ∧ Tendsto (fun i => ‖A i - κ • symOuter (v i) (u i)‖^2)
        (U : Filter I) (𝓝 l)) :
    ∀ᶠ i in (U : Filter I), BKLMGradientProperFlattening.operatorBound a r (A i).ofLp κ := by
  classical
  by_contra hh
  have hb : ∀ᶠ i in (U : Filter I), ¬ BKLMGradientProperFlattening.operatorBound a r (A i).ofLp κ :=
    (Ultrafilter.eventually_not).2 hh
  have htest (i : I) : ∃ (v : W i a → ℝ) (u : W i r → ℝ),
      (Sym v ∧ Sym u ∧ normSq v ≤ 1 ∧ normSq u ≤ 1) ∧
      (¬ BKLMGradientProperFlattening.operatorBound a r (A i).ofLp κ →
        ‖symOuter v u‖ ≤ 1 ∧ κ < ⟪A i,symOuter v u⟫) := by
    by_cases hi : BKLMGradientProperFlattening.operatorBound a r (A i).ofLp κ
    · refine ⟨0,0,⟨fun _ _ => rfl,fun _ _ => rfl, ?_,?_⟩, fun hn => (hn hi).elim⟩ <;>
        simp [normSq]
    · obtain ⟨v,u,hv,hu,hvn,hun,hns,hp⟩ := exists_symOuter_over (A i) (hA i) κ hκ.le hi
      exact ⟨v,u,⟨hv,hu,hvn.le,hun.le⟩,fun _ => ⟨hns,hp⟩⟩
  choose v u huv hvu using htest
  obtain ⟨l,hl,ht⟩ := hmin v u huv
  have hin : (fun i => ‖A i - κ • symOuter (v i) (u i)‖^2) ≤ᶠ[(U : Filter I)]
      (fun i => ‖A i‖^2 - κ^2) := by
    filter_upwards [hb] with i hi
    obtain ⟨hn,hinner⟩ := hvu i hi
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hcross := mul_le_mul_of_nonneg_left hinner.le (by positivity : 0 ≤ 2*κ)
    have hprod := mul_le_mul_of_nonneg_left hsq (sq_nonneg κ)
    nlinarith
  have hlim : l ≤ e - κ^2 := le_of_tendsto_of_tendsto ht
    (hE.sub_const _) hin
  linarith

#print axioms eventual_bound_of_minimal
end BKLMSymmetricSplitLimit
