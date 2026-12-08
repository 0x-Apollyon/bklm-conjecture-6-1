module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! Compatibility helpers for Mathlib API changes between v4.33.1 and v4.35.0. -/

@[expose] public section

namespace MeasureTheory.Measure

/-- `Measure.map` of a probability measure is a probability measure (old Mathlib signature). -/
theorem isProbabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (_hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  inferInstance

end MeasureTheory.Measure

/-- The function of a measurability proof. `ProbabilityMeasure.map` used to take
`hf.aemeasurable : AEMeasurable f ν` and now takes `f` itself; `ν.map hf.fn` is `ν.map f`
by definition. -/
abbrev Measurable.fn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (_hf : Measurable f) : α → β :=
  f
