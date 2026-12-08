module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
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
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Regular
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Order.Interval.Set.Union
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.WithTopology

@[expose] public section


open Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace BKLMSecondMomentTight
variable {I E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Uniform squared moments imply tightness without countable generation
of the filter along which the laws will later be used. -/
theorem moment_tight (μ : I → ProbabilityMeasure E) {B : ℝ} (hB : 0 ≤ B)
    (hInt : ∀ i, Integrable (fun x => ‖x‖^2) (μ i).toMeasure)
    (hm : ∀ i, (∫ x, ‖x‖^2 ∂(μ i).toMeasure) ≤ B) :
    IsTightMeasureSet (Set.range (fun i => (μ i).toMeasure)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hinf : ε = ∞
  · exact ⟨∅, isCompact_empty, fun ν _ => by simp [hinf]⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hinf
  let t := B/ε.toReal+1
  have ht : 0 < t := by positivity
  refine ⟨closedBall 0 (Real.sqrt t), isCompact_closedBall _ _, ?_⟩
  rintro ν ⟨i,rfl⟩
  let A : Set E := {x | t ≤ ‖x‖^2}
  have hsub : (closedBall (0 : E) (Real.sqrt t))ᶜ ⊆ A := by
    intro x hx
    have hlt : Real.sqrt t < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have hpow := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt ht.le] at hpow
    exact hpow.le
  have hMark : t * (μ i).toMeasure.real A ≤ B :=
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (hInt i) t).trans (hm i)
  have hTe : B ≤ t * ε.toReal := by
    dsimp [t]
    rw [add_mul, div_mul_cancel₀ _ he.ne']
    linarith
  have hreal : (μ i).toMeasure.real A ≤ ε.toReal := by
    exact le_of_mul_le_mul_left (hMark.trans hTe) ht
  refine (measure_mono hsub).trans ?_
  have H := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal hinf, ofReal_measureReal (measure_ne_top _ _)] at H
  exact H

theorem exists_ultrafilter_weak [SecondCountableTopology E] (U : Ultrafilter I)
    (μ : I → ProbabilityMeasure E) {B : ℝ} (hB : 0 ≤ B)
    (hInt : ∀ i, Integrable (fun x => ‖x‖^2) (μ i).toMeasure)
    (hm : ∀ i, (∫ x, ‖x‖^2 ∂(μ i).toMeasure) ≤ B) :
    ∃ ν : ProbabilityMeasure E, Tendsto μ (U : Filter I) (𝓝 ν) := by
  have hC : IsCompact (closure (Set.range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert moment_tight μ hB hInt hm using 1
    ext x
    constructor
    · rintro ⟨_, ⟨i,rfl⟩, rfl⟩; exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨μ i, ⟨i,rfl⟩, rfl⟩
  have he : ∀ᶠ z in (U.map μ : Filter (ProbabilityMeasure E)), z ∈ closure (Set.range μ) := by
    change ∀ᶠ i in (U : Filter I), μ i ∈ closure (Set.range μ)
    exact Eventually.of_forall fun i => subset_closure ⟨i,rfl⟩
  obtain ⟨ν,_,hν⟩ := hC.ultrafilter_le_nhds' (U.map μ) he
  exact ⟨ν,hν⟩

#print axioms moment_tight
#print axioms exists_ultrafilter_weak
end BKLMSecondMomentTight
