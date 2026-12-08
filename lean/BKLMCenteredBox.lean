module

public import BKLMContinuousBox

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace BKLMCenteredBox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev Quad (E : Type*) := (E × E) × (E × E)

noncomputable def center (z : Quad E) : E × E × E :=
  ( (1/2 : ℝ) • (z.2.1 + z.2.2 + z.1.1 + z.1.2),
    (1/2 : ℝ) • (z.2.1 - z.2.2 + z.1.1 - z.1.2),
    (1/2 : ℝ) • (z.2.2 - z.2.1 + z.1.1 - z.1.2))

omit [MeasurableSpace E] [BorelSpace E] in
theorem center_sums (z : Quad E) :
    (center z).1 + (center z).2.1 = z.2.1 + z.1.1 ∧
    (center z).1 - (center z).2.1 = z.2.2 + z.1.2 ∧
    (center z).1 + (center z).2.2 = z.2.2 + z.1.1 ∧
    (center z).1 - (center z).2.2 = z.2.1 + z.1.2 := by
  dsimp only [center]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

theorem measurable_center [SecondCountableTopology E] :
    Measurable (center : Quad E → E × E × E) := by
  unfold center
  fun_prop

/-- The positive centered form of the box, with independent center and displacement. -/
noncomputable def centeredBox (σ τ : Measure E) (f : E → ℂ) : ℝ :=
  ∫ m, ‖∫ w, f (m+w) * f (m-w) ∂τ‖^2 ∂σ

/-- Exact change-of-variables endpoint: no regularity beyond measurability is needed for
the tested functions. The sole geometric input is the law of the three linear readouts. -/
theorem centered_eq_of_center_preserving [SecondCountableTopology E]
    (μ σ τ : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    {f : E → ℂ} (hf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1)
    (hp : MeasurePreserving (center : Quad E → E × E × E)
      ((μ.prod μ).prod (μ.prod μ)) (σ.prod (τ.prod τ))) :
    BKLMContinuousBox.box μ μ (fun z => f (z.1+z.2)) = centeredBox σ τ f := by
  have hfm : Measurable (fun z : E × E => f (z.1+z.2)) :=
    hf.comp (measurable_fst.add measurable_snd)
  have hb : ∀ z : E × E, ‖f (z.1+z.2)‖ ≤ 1 := fun z => bf _
  have h' := BKLMContinuousBox.box_cast_eq_quad μ μ hfm hb
  let G : E × E × E → ℂ := fun p =>
    (f (p.1+p.2.1) * f (p.1-p.2.1)) * conj (f (p.1+p.2.2) * f (p.1-p.2.2))
  have hG : Measurable G := by
    unfold G
    have p : Measurable (fun p : E × E × E => p.2.1) := measurable_fst.comp measurable_snd
    have q : Measurable (fun p : E × E × E => p.2.2) := measurable_snd.comp measurable_snd
    exact ((hf.comp (measurable_fst.add p)).mul (hf.comp (measurable_fst.sub p))).mul
      (continuous_star.measurable.comp
        ((hf.comp (measurable_fst.add q)).mul (hf.comp (measurable_fst.sub q))))
  have hquad : (BKLMContinuousBox.box μ μ (fun z => f (z.1+z.2)) : ℂ) =
      ∫ z, G (center z) ∂(μ.prod μ).prod (μ.prod μ) := by
    rw [h']
    apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [G]
    obtain ⟨a,b,c,d⟩ := center_sums z
    rw [a,b,c,d, map_mul, map_mul, Complex.conj_conj]
    ring
  have hnr : ∀ p, ‖G p‖ ≤ 1 := by
    intro p
    dsimp only [G]
    simp only [norm_mul, Complex.norm_conj]
    calc
      ‖f (p.1 + p.2.1)‖ * ‖f (p.1 - p.2.1)‖ *
          (‖f (p.1 + p.2.2)‖ * ‖f (p.1 - p.2.2)‖) ≤
          (1 : ℝ) * 1 * (1 * 1) := by gcongr <;> exact bf _
      _ = 1 := by norm_num
  have hψ : Integrable G (σ.prod (τ.prod τ)) :=
    (integrable_const (1:ℝ)).mono' hG.aestronglyMeasurable (Filter.Eventually.of_forall hnr)
  have hh : (centeredBox σ τ f : ℂ) = ∫ p, G p ∂σ.prod (τ.prod τ) := by
    rw [centeredBox, ← integral_complex_ofReal, integral_prod _ hψ]
    apply integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
    dsimp only [G]
    rw [integral_prod_mul (μ := τ) (ν := τ) (fun w => f (m+w) * f (m-w))
          (fun w => conj (f (m+w) * f (m-w))), integral_conj, Complex.ofReal_pow]
    exact (Complex.mul_conj' _).symm
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hG.aestronglyMeasurable] at hh
  exact Complex.ofReal_injective (hquad.trans hh.symm)

#print axioms center_sums
#print axioms centered_eq_of_center_preserving
end BKLMCenteredBox
