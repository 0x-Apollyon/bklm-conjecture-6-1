module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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


namespace BKLMSmoothingMass
variable {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- A unit coefficient vector cannot see more squared smoothed mass than all
the columns together. -/
theorem finite_sum_mass (S : Finset ι) (c : ι → ℂ) (w : ι → E)
    (hc : ∑ i ∈ S, ‖c i‖^2 ≤ 1) :
    ‖∑ i ∈ S, c i • w i‖^2 ≤ ∑ i ∈ S, ‖w i‖^2 := by
  have ht : ‖∑ i ∈ S, c i • w i‖ ≤ ∑ i ∈ S, ‖c i‖ * ‖w i‖ := by
    simpa only [norm_smul] using (norm_sum_le S (fun i => c i • w i))
  calc
    _ ≤ (∑ i ∈ S, ‖c i‖ * ‖w i‖)^2 := by gcongr
    _ ≤ (∑ i ∈ S, ‖c i‖^2) * (∑ i ∈ S, ‖w i‖^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq S _ _
    _ ≤ _ := by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg (fun i _ => sq_nonneg ‖w i‖)))

/-- Output mass after one-sided smoothing on a selected Schmidt head. -/
theorem lower_bound (S : Finset ι) (c : ι → ℂ) (w : ι → E) (L : ι → ℝ) (σ : ℝ)
    (hc : ∑ i ∈ S, ‖c i‖^2 ≤ 1) (hσ : 0 ≤ σ) (hL : ∀ i ∈ S, σ ≤ L i)
    (hm : (1/2:ℝ) ≤ ‖∑ i ∈ S, c i • w i‖) :
    σ^2/4 ≤ ∑ i ∈ S, (L i)^2 * ‖w i‖^2 := by
  have h2 : (1/4:ℝ) ≤ ‖∑ i ∈ S, c i • w i‖^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ ‖∑ i ∈ S, c i • w i‖ + 1/2 by positivity)]
  calc
    _ = σ^2 * (1/4) := by ring
    _ ≤ σ^2 * (∑ i ∈ S, ‖w i‖^2) :=
      mul_le_mul_of_nonneg_left (h2.trans (finite_sum_mass S c w hc)) (sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ (hL i hi) _) (sq_nonneg _)

#print axioms finite_sum_mass
#print axioms lower_bound
end BKLMSmoothingMass
