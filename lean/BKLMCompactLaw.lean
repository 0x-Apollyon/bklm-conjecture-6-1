module

public import BKLMCompat
public import Mathlib.MeasureTheory.Measure.Prokhorov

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
