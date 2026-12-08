module

public import BKLMCompat
public import Mathlib.MeasureTheory.Measure.Prokhorov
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


open MeasureTheory Filter Set
open scoped Topology

namespace BKLMCompactLaw

variable {I A B : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]

/-- Extract the ordinary weak law along an ultrafilter on a compact probability space.
No measure on the ultraproduct of the input spaces is needed. -/
theorem exists_law (U : Ultrafilter I) [CompactSpace (ProbabilityMeasure A)]
    (laws : I → ProbabilityMeasure A) :
    ∃ p : ProbabilityMeasure A, Tendsto laws (U : Filter I) (𝓝 p) := by
  obtain ⟨p, _, hp⟩ :=
    isCompact_univ.ultrafilter_le_nhds (U.map laws) (by simp)
  exact ⟨p, hp⟩

/-- Continuous readouts of the very same weak limit are compatible automatically. -/
theorem law_readout {L : Filter I} {laws : I → ProbabilityMeasure A}
    {p : ProbabilityMeasure A} (h : Tendsto laws L (𝓝 p))
    {f : A → B} (hf : Continuous f) :
    Tendsto (fun i => (laws i).map hf.measurable.fn)
      L (𝓝 (p.map hf.measurable.aemeasurable)) :=
  ((ProbabilityMeasure.continuous_map hf).tendsto p).comp h

#print axioms exists_law
#print axioms law_readout

end BKLMCompactLaw
