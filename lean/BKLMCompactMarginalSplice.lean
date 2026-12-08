module

public import BKLMCompactFactorLaw

@[expose] public section


open MeasureTheory Filter
open scoped Topology

noncomputable section
namespace BKLMCompactMarginalSplice

variable {I X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace K]
  [BorelSpace X] [BorelSpace Y] [BorelSpace K]
  {U : Filter I} [NeBot U]
  {ξs : I → ProbabilityMeasure X} {νs : I → ProbabilityMeasure Y}
  {ξ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
  {project : X → K} {encode : Y → K} {decode : K → Y}

/-- Identify only the compact observation marginal, leaving the rest of the
ambient compact joint law untouched. Both limits use the same filter. -/
theorem marginal_eq [T2Space (ProbabilityMeasure K)] (hp : Continuous project) (he : Continuous encode)
    (hξ : Tendsto ξs U (𝓝 ξ)) (hν : Tendsto νs U (𝓝 ν))
    (hs : ∀ i, (ξs i).map hp.measurable.aemeasurable =
      (νs i).map he.measurable.aemeasurable) :
    ξ.map hp.measurable.aemeasurable = ν.map he.measurable.aemeasurable := by
  have h₁ := ((ProbabilityMeasure.continuous_map hp).tendsto ξ).comp hξ
  have h₂ := ((ProbabilityMeasure.continuous_map he).tendsto ν).comp hν
  exact tendsto_nhds_unique (h₁.congr hs) h₂

/-- Decode measurably only after identification; continuity of the decoder is not required. -/
theorem decoded_eq (hp : Continuous project) (he : Continuous encode)
    (hd : Measurable decode) (hi : Function.LeftInverse decode encode)
    (hm : ξ.map hp.measurable.aemeasurable = ν.map he.measurable.aemeasurable) :
    Measure.map (decode ∘ project) ξ.toMeasure = ν.toMeasure := by
  have hm' := congrArg ProbabilityMeasure.toMeasure hm
  change Measure.map project ξ.toMeasure = Measure.map encode ν.toMeasure at hm'
  rw [← Measure.map_map hd hp.measurable, hm', Measure.map_map hd he.measurable,
    hi.comp_eq_id, Measure.map_id]

theorem readout_ae (hp : Continuous project) (he : Continuous encode)
    (hd : Measurable decode) (hi : Function.LeftInverse decode encode)
    (hm : ξ.map hp.measurable.aemeasurable = ν.map he.measurable.aemeasurable)
    {S : Set Y} (hS : MeasurableSet S) (h : ∀ᵐ y ∂ν.toMeasure, y ∈ S) :
    ∀ᵐ x ∂ξ.toMeasure, decode (project x) ∈ S := by
  have hmap := decoded_eq hp he hd hi hm
  rw [← hmap] at h
  exact (ae_map_iff (hd.comp hp.measurable).aemeasurable hS).mp h

section Concrete
local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩

abbrev RealRows := Fin 3 → (ℕ → ℝ) × (ℕ → Circle)
abbrev CompactRows := Fin 3 → (ℕ → EReal) × (ℕ → Circle)
local instance compactJointMeas : MeasurableSpace (BKLMCompactFactorLaw.Joint ℕ ℕ) := borel _
local instance compactJointBorel : BorelSpace (BKLMCompactFactorLaw.Joint ℕ ℕ) := ⟨rfl⟩
local instance compactRowsBorel : BorelSpace CompactRows := by
  dsimp [CompactRows]
  infer_instance

local instance compactRowsMetric : TopologicalSpace.MetrizableSpace CompactRows := by
  dsimp [CompactRows]
  infer_instance

def dropDensity (x : BKLMCompactFactorLaw.Joint ℕ ℕ) : CompactRows :=
  fun r => (x r).2

def compactify (x : RealRows) : CompactRows :=
  fun r => (fun j => ((x r).1 j : EReal), (x r).2)

def uncompactify (x : CompactRows) : RealRows :=
  fun r => (fun j => ((x r).1 j).toReal, (x r).2)

theorem continuous_dropDensity : Continuous dropDensity :=
  continuous_pi fun r => continuous_snd.comp (continuous_apply r)

theorem continuous_compactify : Continuous compactify :=
  continuous_pi fun r =>
    (continuous_pi fun j => continuous_coe_real_ereal.comp
      ((continuous_apply j).comp (continuous_fst.comp (continuous_apply r)))).prodMk
      (continuous_snd.comp (continuous_apply r))

theorem measurable_uncompactify : Measurable uncompactify :=
  measurable_pi_lambda _ fun r =>
    (measurable_pi_lambda _ fun j => measurable_ereal_toReal.comp
      ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_pi_apply r)))).prodMk
      (measurable_snd.comp (measurable_pi_apply r))

theorem inverse_compactify : Function.LeftInverse uncompactify compactify := by
  intro x
  funext r
  exact Prod.ext (funext fun j => EReal.toReal_coe ((x r).1 j)) rfl

theorem real_rows_law {ξs : I → ProbabilityMeasure (BKLMCompactFactorLaw.Joint ℕ ℕ)}
    {νs : I → ProbabilityMeasure RealRows}
    {ξ : ProbabilityMeasure (BKLMCompactFactorLaw.Joint ℕ ℕ)} {ν : ProbabilityMeasure RealRows}
    (hξ : Tendsto ξs U (𝓝 ξ)) (hν : Tendsto νs U (𝓝 ν))
    (hs : ∀ i, (ξs i).map continuous_dropDensity.measurable.aemeasurable =
      (νs i).map continuous_compactify.measurable.aemeasurable) :
    Measure.map (uncompactify ∘ dropDensity) ξ.toMeasure = ν.toMeasure := by
  exact decoded_eq continuous_dropDensity continuous_compactify measurable_uncompactify
    inverse_compactify (marginal_eq continuous_dropDensity continuous_compactify hξ hν hs)

end Concrete

#print axioms marginal_eq
#print axioms decoded_eq
#print axioms readout_ae
#print axioms real_rows_law
end BKLMCompactMarginalSplice
