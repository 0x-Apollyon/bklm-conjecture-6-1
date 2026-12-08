module

public import BKLMDisagreementReadout

@[expose] public section


open Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace BKLMWeakReadout

variable {Z Y I : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
variable [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem exists_weak_readout {L : Filter I} [L.NeBot]
    {μ : I → ProbabilityMeasure Z} {ν : ProbabilityMeasure Z}
    (h : Tendsto μ L (𝓝 ν)) (obs : C(Z, Y)) (f : C(Z, ℝ))
    (P : ℕ → C(Y, ℝ)) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hdisc : ∀ n, ∀ᶠ i in L, (∫ z, min 1 |P n (obs z) - f z| ∂(μ i).toMeasure) ≤ ε n) :
    ∃ g : Y → ℝ, Measurable g ∧ (∀ᵐ z ∂ν.toMeasure, g (obs z) = f z) := by
  apply BKLMDisagreementReadout.exists_readout obs obs.continuous.measurable f f.continuous.measurable
    (fun n => P n) (fun n => (P n).continuous.measurable)
  have hb (n : ℕ) :=
    BKLMWeakDisagreement.lintegral_bound_of_eventually h ((P n).comp obs) f (hdisc n)
  have he : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    have he' := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hε
    rw [ENNReal.ofReal_zero] at he'
    exact he'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => bot_le) hb

omit [TopologicalSpace Z] [OpensMeasurableSpace Z] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The same readout works in any role with the same original/primitive
joint marginal, and does not need separate choices for individual roles. -/
theorem same_readout {W : Type*} [MeasurableSpace W] {ρ : Measure W}
    (obs : Z → Y) (f : Z → ℝ) (g : Y → ℝ)
    
    (role : W → Z) (hr : Measurable role) {ν : Measure Z}
    (hm : ρ.map role = ν) (he : ∀ᵐ z ∂ν, g (obs z) = f z) :
    ∀ᵐ w ∂ρ, g (obs (role w)) = f (role w) := by
  rw [← hm] at he
  exact ae_of_ae_map hr.aemeasurable he

#print axioms exists_weak_readout
#print axioms same_readout
end BKLMWeakReadout
