module

public import BKLMOriginalPhaseCylinderModel

@[expose] public section


open Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace BKLMWeakDisagreement

variable {Z I : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

def capped (f g : C(Z, ℝ)) : Z →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min 1 |f z - g z|, continuous_const.min (f.continuous.sub g.continuous).abs⟩ 1
    (by
      intro x y
      change dist (min (1 : ℝ) |f x-g x|) (min 1 |f y-g y|) ≤ 1
      have hx : 0 ≤ min (1 : ℝ) |f x-g x| := le_min (by norm_num) (abs_nonneg _)
      have hy : 0 ≤ min (1 : ℝ) |f y-g y| := le_min (by norm_num) (abs_nonneg _)
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [min_le_left (1 : ℝ) |f x-g x|,min_le_left (1 : ℝ) |f y-g y|])

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
@[simp] theorem capped_apply (f g : C(Z, ℝ)) (x : Z) :
    capped f g x = min 1 |f x - g x| := rfl

/-- One bounded continuous test transfers the actual disagreement, not
just a distributional surrogate for the two coordinates separately. -/
theorem tends_disagreement {L : Filter I} {μ : I → ProbabilityMeasure Z}
    {ν : ProbabilityMeasure Z} (h : Tendsto μ L (𝓝 ν)) (f g : C(Z, ℝ)) :
    Tendsto (fun i => ∫ z, min 1 |f z - g z| ∂(μ i).toMeasure) L
      (𝓝 (∫ z, min 1 |f z - g z| ∂ν.toMeasure)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) (capped f g)

theorem lintegral_bound_of_eventually {L : Filter I} [L.NeBot]
    {μ : I → ProbabilityMeasure Z} {ν : ProbabilityMeasure Z} (h : Tendsto μ L (𝓝 ν))
    (f g : C(Z, ℝ)) {ε : ℝ}
    (hε : ∀ᶠ i in L, (∫ z, min 1 |f z - g z| ∂(μ i).toMeasure) ≤ ε) :
    (∫⁻ z, ENNReal.ofReal (min 1 |f z - g z|) ∂ν.toMeasure) ≤ ENNReal.ofReal ε := by
  have hreal := le_of_tendsto (tends_disagreement h f g) hε
  have hb : Integrable (capped f g) ν.toMeasure := BoundedContinuousFunction.integrable (μ := ν.toMeasure) (capped f g)
  change (∫⁻ z, ENNReal.ofReal (capped f g z) ∂ν.toMeasure) ≤ ENNReal.ofReal ε
  rw [← ofReal_integral_eq_lintegral_ofReal hb]
  · exact ENNReal.ofReal_le_ofReal hreal
  · exact Eventually.of_forall fun z => le_min (by norm_num) (abs_nonneg _)

#print axioms tends_disagreement
#print axioms lintegral_bound_of_eventually
end BKLMWeakDisagreement
