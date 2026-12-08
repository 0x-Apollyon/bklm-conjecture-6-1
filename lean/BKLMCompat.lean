module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.AEMeasurable
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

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
