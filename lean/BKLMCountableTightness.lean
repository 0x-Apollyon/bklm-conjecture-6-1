module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Basic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Regular
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Order.Interval.Set.Union
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section
namespace BKLMCountableTightness

variable {D A I : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
  [PolishSpace D] [CompactSpace D] [Countable A]

omit [BorelSpace D] [PolishSpace D] in
/-- A compact phase space times a countable observation space is uniformly
tight as soon as each observation coordinate is uniformly tight. No joint
independence or dimension-uniform sum of moments is required. -/
theorem tight_from_coordinate_tails (ξs : I → ProbabilityMeasure (D × (A → ℂ)))
    (h : ∀ (a : A) (ε : ℝ≥0∞), 0 < ε → ∃ R : ℝ, ∀ i,
      (ξs i : Measure (D × (A → ℂ))) {p | R < ‖p.2 a‖} ≤ ε) :
    IsTightMeasureSet (Set.range (fun i => (ξs i).toMeasure)) := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' A
  choose R hR using fun a => h a (δ a) (hδ a)
  let K : Set (D × (A → ℂ)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun a : A => Metric.closedBall (0 : ℂ) (R a))
  have hK : IsCompact K :=
    isCompact_univ.prod (isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  refine ⟨K,hK,?_⟩
  rintro _ ⟨i,rfl⟩
  have hsub : Kᶜ ⊆ ⋃ a : A, {p : D × (A → ℂ) | R a < ‖p.2 a‖} := by
    intro p hp
    by_contra! hh
    apply hp
    refine ⟨Set.mem_univ _, ?_⟩
    intro a _
    have ha : ‖p.2 a‖ ≤ R a := by
      apply le_of_not_gt
      intro hlt
      exact hh (Set.mem_iUnion.mpr ⟨a,hlt⟩)
    simpa [Metric.mem_closedBall, dist_zero_right] using ha
  exact ((measure_mono hsub).trans ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum (fun a => hR a i)))).trans hs.le

omit [TopologicalSpace D] [BorelSpace D] [PolishSpace D] [CompactSpace D] [Countable A] in
theorem coordinate_tail_of_second_moment (ξs : I → ProbabilityMeasure (D × (A → ℂ)))
    (M : A → ℝ≥0∞) (hM : ∀ a, M a ≠ ∞)
    (h : ∀ i a, (∫⁻ p, ‖p.2 a‖ₑ^2 ∂(ξs i : Measure (D × (A → ℂ)))) ≤ M a)
    (a : A) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ R : ℝ, ∀ i,
      (ξs i : Measure (D × (A → ℂ))) {p | R < ‖p.2 a‖} ≤ ε := by
  by_cases ht : ε = ∞
  · exact ⟨0, fun _ => ht ▸ le_top⟩
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (hM a) hε.ne')
  let N := n+1
  have hN₀ : (N : ℝ≥0∞) ≠ 0 := by simp [N]
  have hN₁ : 1 ≤ (N : ℝ≥0∞) := by simp [N]
  have hdiv : M a ≤ (N : ℝ≥0∞)*ε := by
    rw [← ENNReal.div_le_iff hε.ne' ht]
    exact hn.le.trans (by exact_mod_cast Nat.le_succ n)
  refine ⟨N,?_⟩
  intro i
  let μ : Measure (D × (A → ℂ)) := ξs i
  have hf : Measurable (fun p : D × (A → ℂ) => ‖p.2 a‖ₑ^2) :=
    ((measurable_pi_apply a).comp measurable_snd).enorm.pow_const _
  have hsub : {p : D × (A → ℂ) | (N : ℝ) < ‖p.2 a‖} ⊆
      {p | (N : ℝ≥0∞)^2 ≤ ‖p.2 a‖ₑ^2} := by
    intro p hp
    have hnorm : (N : ℝ≥0∞) ≤ ‖p.2 a‖ₑ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hp.le
    exact pow_le_pow_left' hnorm 2
  apply (measure_mono hsub).trans
  apply (meas_ge_le_lintegral_div hf.aemeasurable (pow_ne_zero _ hN₀)
    (ENNReal.pow_ne_top (by simp))).trans
  rw [ENNReal.div_le_iff (pow_ne_zero _ hN₀) (ENNReal.pow_ne_top (by simp))]
  refine (h i a).trans (hdiv.trans ?_)
  rw [mul_comm (N : ℝ≥0∞), pow_two]
  gcongr
  exact le_mul_of_one_le_right' hN₁

omit [CompactSpace D] in
/-- Prokhorov compactness supplies a joint weak limit along the prescribed
ultrafilter, not just separate subsequences for each coordinate. -/
theorem ultrafilter_of_tight (ξs : I → ProbabilityMeasure (D × (A → ℂ))) (U : Ultrafilter I)
    (h : IsTightMeasureSet (Set.range (fun i => (ξs i).toMeasure))) :
    ∃ ξ, Tendsto ξs (U : Filter I) (𝓝 ξ) := by
  have hh : IsTightMeasureSet (ProbabilityMeasure.toMeasure '' Set.range ξs) := by
    convert h using 1
    ext m
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨ξs i,⟨i,rfl⟩,rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet hh
  obtain ⟨ξ,_,hξ⟩ := hc.ultrafilter_le_nhds (U.map ξs) (by
    rw [Filter.le_principal_iff]
    change ∀ᶠ i in (U : Filter I), ξs i ∈ closure (Set.range ξs)
    exact Filter.Eventually.of_forall fun i => subset_closure (Set.mem_range_self i))
  exact ⟨ξ,hξ⟩

#print axioms tight_from_coordinate_tails
#print axioms coordinate_tail_of_second_moment
#print axioms ultrafilter_of_tight
end BKLMCountableTightness
