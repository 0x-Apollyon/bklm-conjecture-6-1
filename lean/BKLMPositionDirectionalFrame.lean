module

public import Mathlib.Analysis.InnerProductSpace.Basic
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


open scoped BigOperators InnerProductSpace ComplexConjugate
noncomputable section
namespace BKLMPositionDirectionalFrame

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- A dimension-free bound for every complex direction of the multiplication
family gives the adjoint frame bound needed for Gaussian Schmidt leakage. -/
theorem directional_frame (X : ι → H) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v : ι → ℂ, ‖∑ j, v j • X j‖^2 ≤ C * ∑ j, ‖v j‖^2)
    (z : H) :
    (∑ j, ‖⟪z, X j⟫_ℂ‖^2) ≤ C * ‖z‖^2 := by
  let v : ι → ℂ := fun j => conj ⟪z, X j⟫_ℂ
  let S : ℝ := ∑ j, ‖⟪z, X j⟫_ℂ‖^2
  let u : H := ∑ j, v j • X j
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hu : ‖u‖^2 ≤ C*S := by
    simpa only [u, v, Complex.norm_conj, S] using h v
  have hz : ⟪z,u⟫_ℂ = (S : ℂ) := by
    unfold u S v
    simp only [inner_sum, inner_smul_right, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  have hn : S ≤ ‖z‖ * ‖u‖ := by
    have hp := norm_inner_le_norm z u (𝕜 := ℂ)
    rwa [hz, Complex.norm_real, Real.norm_of_nonneg hS] at hp
  by_cases hz : S = 0
  · rw [show (∑ j, ‖⟪z, X j⟫_ℂ‖^2) = S from rfl, hz]
    positivity
  · have hs : 0 < S := lt_of_le_of_ne hS (Ne.symm hz)
    have hsq := pow_le_pow_left₀ hS hn 2
    rw [mul_pow] at hsq
    have hmul := mul_le_mul_of_nonneg_left hu (sq_nonneg ‖z‖)
    have he : S * S ≤ (C * ‖z‖^2) * S := by nlinarith only [hsq, hmul]
    change S ≤ _
    exact (mul_le_mul_iff_left₀ hs).mp he

#print axioms directional_frame
end BKLMPositionDirectionalFrame
