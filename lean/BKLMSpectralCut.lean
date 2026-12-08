module

public import Mathlib.Analysis.Matrix.Spectrum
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
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

@[expose] public section


namespace BKLMSpectralCut

/-- A positive quartic mass with unit quadratic mass forces a large coefficient. -/
theorem box_forces_top_coefficient {ι : Type*} (S : Finset ι) (x : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (h2 : ∑ i ∈ S, (x i)^2 ≤ 1)
    (h4 : c ≤ ∑ i ∈ S, (x i)^4) : ∃ i ∈ S, c ≤ (x i)^2 := by
  classical
  by_contra! h
  have hs : S.Nonempty := by
    by_contra h'
    rw [Finset.not_nonempty_iff_eq_empty] at h'
    simp [h', not_le.mpr hc] at h4
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S (fun i => (x i)^2) hs
  have he : (∑ j ∈ S, (x j)^4) ≤ (x i)^2 * ∑ j ∈ S, (x j)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    calc
      (x j)^4 = (x j)^2 * (x j)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmax j hj) (sq_nonneg _)
  exact not_lt_of_ge (le_trans h4 (le_trans he (by
    simpa using mul_le_mul_of_nonneg_left h2 (sq_nonneg (x i))))) (h i hi)

/-- The size of the head at a squared threshold is controlled by its quadratic mass. -/
theorem threshold_rank_bound {ι : Type*} (S : Finset ι) (x : ι → ℝ) (c : ℝ)
    (h2 : ∑ i ∈ S, (x i)^2 ≤ 1) : ((S.filter (fun i => c ≤ (x i)^2)).card : ℝ) * c ≤ 1 := by
  classical
  calc
    _ = ∑ i ∈ S.filter (fun i => c ≤ (x i)^2), c := by simp
    _ ≤ ∑ i ∈ S.filter (fun i => c ≤ (x i)^2), (x i)^2 := by
      exact Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ S, (x i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg _)
    _ ≤ 1 := h2

/-- Telescoping across a finite interval yields at least one gap as large as its average. -/
theorem exists_adjacent_gap (x : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ i < n, x 0 - x n ≤ (n : ℝ) * (x i - x (i+1)) := by
  have htel (m : ℕ) : (∑ i ∈ Finset.range m, (x i - x (i+1))) = x 0 - x m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image (Finset.range n) (fun i => x i - x (i+1)) hne
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  rw [← htel]
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_range] using Finset.sum_le_sum (s := Finset.range n) (fun j hj => hm j hj)

#print axioms box_forces_top_coefficient
#print axioms threshold_rank_bound
#print axioms exists_adjacent_gap
end BKLMSpectralCut
