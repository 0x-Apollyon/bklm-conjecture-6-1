module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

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
