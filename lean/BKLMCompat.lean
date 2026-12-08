module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Compatibility lemma for a Mathlib lemma removed between v4.33.1 and v4.35.0. -/

@[expose] public section

namespace MeasureTheory.Measure

/-- `Measure.map` of a probability measure is a probability measure (old Mathlib signature). -/
theorem isProbabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (_hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  inferInstance

end MeasureTheory.Measure
