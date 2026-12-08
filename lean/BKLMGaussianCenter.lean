module

public import BKLMCompat
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import BKLMCenteredBox
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ComplexConjugate
namespace BKLMGaussianCenter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Standard Gaussian rescaled by a scalar s; its covariance is s² times the identity. -/
noncomputable def scaledGaussian (s : ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] : Measure E :=
  (stdGaussian E).map ((s • ContinuousLinearMap.id ℝ E : E →L[ℝ] E))

instance (s : ℝ) : IsProbabilityMeasure (scaledGaussian s E) := by
  unfold scaledGaussian
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem charFunDual_scaled (s : ℝ) (L : StrongDual ℝ E) :
    charFunDual (scaledGaussian s E) L = Complex.exp (-((s ^ 2 * ‖L‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  unfold scaledGaussian
  rw [charFunDual_map, charFunDual_stdGaussian]
  have hl : L.comp (s • ContinuousLinearMap.id ℝ E) = s • L := by
    ext x
    simp
  rw [hl, norm_smul, Real.norm_eq_abs]
  rw [← Complex.ofReal_pow, mul_pow, sq_abs]
  push_cast
  ring_nf

noncomputable def centerCLM : BKLMCenteredBox.Quad E →L[ℝ] E × E × E :=
  let p := ContinuousLinearMap.fst ℝ (E × E) (E × E)
  let q := ContinuousLinearMap.snd ℝ (E × E) (E × E)
  let y := (ContinuousLinearMap.fst ℝ E E).comp p
  let y' := (ContinuousLinearMap.snd ℝ E E).comp p
  let x := (ContinuousLinearMap.fst ℝ E E).comp q
  let x' := (ContinuousLinearMap.snd ℝ E E).comp q
  ((1/2 : ℝ) • (x + x' + y + y')).prod
      (((1/2 : ℝ) • (x - x' + y - y')).prod ((1/2 : ℝ) • (x' - x + y - y')))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem centerCLM_apply (z : BKLMCenteredBox.Quad E) :
    centerCLM z = BKLMCenteredBox.center z := rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem quad_norm_identity (a b c : E) :
    ‖(1/2 : ℝ) • (a+b+c)‖^2 + ‖(1/2 : ℝ) • (a-b-c)‖^2 +
      ‖(1/2 : ℝ) • (a+b-c)‖^2 + ‖(1/2 : ℝ) • (a-b+c)‖^2 =
      ‖a‖^2 + ‖b‖^2 + ‖c‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

/-- The center and two orthogonal displacements of four independent identically
scaled Gaussians are measured by the three-fold Gaussian product law. -/
theorem center_preserving (s : ℝ) :
    MeasurePreserving (BKLMCenteredBox.center : BKLMCenteredBox.Quad E → E × E × E)
      (((scaledGaussian s E).prod (scaledGaussian s E)).prod
       ((scaledGaussian s E).prod (scaledGaussian s E)))
      ((scaledGaussian s E).prod ((scaledGaussian s E).prod (scaledGaussian s E))) := by
  let μ := scaledGaussian s E
  have hμ : IsProbabilityMeasure μ := inferInstance
  refine ⟨by change Measurable (centerCLM (E := E)); exact (centerCLM (E := E)).measurable, ?_⟩
  change ((μ.prod μ).prod (μ.prod μ)).map (BKLMCenteredBox.center : BKLMCenteredBox.Quad E → _) =
    μ.prod (μ.prod μ)
  have he : (BKLMCenteredBox.center : BKLMCenteredBox.Quad E → E × E × E) = centerCLM :=
    funext (fun z => (centerCLM_apply z).symm)
  rw [he]
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map]
  dsimp only [μ]
  simp_rw [charFunDual_prod, charFunDual_scaled, ← Complex.exp_add]
  congr 1
  let i₁ := ContinuousLinearMap.inl ℝ E (E × E)
  let i₂ := ContinuousLinearMap.inr ℝ E (E × E)
  let j₁ := ContinuousLinearMap.inl ℝ E E
  let j₂ := ContinuousLinearMap.inr ℝ E E
  let a := (InnerProductSpace.toDual ℝ E).symm (L.comp i₁)
  let b := (InnerProductSpace.toDual ℝ E).symm ((L.comp i₂).comp j₁)
  let c := (InnerProductSpace.toDual ℝ E).symm ((L.comp i₂).comp j₂)
  have ea : L.comp i₁ = innerSL ℝ a := by
    ext x
    exact (InnerProductSpace.toDual_symm_apply (x := x) (y := L.comp i₁)).symm
  have eb : (L.comp i₂).comp j₁ = innerSL ℝ b := by
    ext x
    exact (InnerProductSpace.toDual_symm_apply (x := x) (y := (L.comp i₂).comp j₁)).symm
  have ec : (L.comp i₂).comp j₂ = innerSL ℝ c := by
    ext x
    exact (InnerProductSpace.toDual_symm_apply (x := x) (y := (L.comp i₂).comp j₂)).symm
  have split (z : E × E × E) : L z = ⟪a,z.1⟫ + ⟪b,z.2.1⟫ + ⟪c,z.2.2⟫ := by
    have t := L.comp_inl_add_comp_inr z
    have u := (L.comp i₂).comp_inl_add_comp_inr z.2
    change (L.comp i₁) z.1 + (L.comp i₂) z.2 = L z at t
    change ((L.comp i₂).comp j₁) z.2.1 + ((L.comp i₂).comp j₂) z.2.2 = (L.comp i₂) z.2 at u
    rw [← t, ← u, ea, eb, ec]
    simp only [innerSL_apply_apply]
    ring
  let k₁ := ContinuousLinearMap.inl ℝ (E × E) (E × E)
  let k₂ := ContinuousLinearMap.inr ℝ (E × E) (E × E)
  have e₁ : ((L.comp centerCLM).comp k₁).comp j₁ = innerSL ℝ ((1/2 : ℝ) • (a+b+c)) := by
    ext x
    change L (centerCLM ((x,0),0)) = _
    rw [centerCLM_apply, split]
    simp only [BKLMCenteredBox.center, Prod.fst_zero, Prod.snd_zero, add_zero, zero_add, sub_zero,
      innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left]
    ring
  have e₂ : ((L.comp centerCLM).comp k₁).comp j₂ = innerSL ℝ ((1/2 : ℝ) • (a-b-c)) := by
    ext x
    change L (centerCLM ((0,x),0)) = _
    rw [centerCLM_apply, split]
    simp only [BKLMCenteredBox.center, Prod.fst_zero, Prod.snd_zero, add_zero, zero_add, sub_zero,
      zero_sub, innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right, inner_neg_right,
      inner_sub_left]
    ring
  have e₃ : ((L.comp centerCLM).comp k₂).comp j₁ = innerSL ℝ ((1/2 : ℝ) • (a+b-c)) := by
    ext x
    change L (centerCLM (0,(x,0))) = _
    rw [centerCLM_apply, split]
    simp only [BKLMCenteredBox.center, Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero,
      zero_sub, innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right, inner_neg_right,
      inner_add_left, inner_sub_left]
    ring
  have e₄ : ((L.comp centerCLM).comp k₂).comp j₂ = innerSL ℝ ((1/2 : ℝ) • (a-b+c)) := by
    ext x
    change L (centerCLM (0,(0,x))) = _
    rw [centerCLM_apply, split]
    simp only [BKLMCenteredBox.center, Prod.fst_zero, Prod.snd_zero, add_zero, zero_add, sub_zero,
      zero_sub, innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right, inner_neg_right,
      inner_add_left, inner_sub_left]
    ring
  change -((s ^ 2 * ‖((L.comp centerCLM).comp k₁).comp j₁‖ ^ 2 / 2 : ℝ) : ℂ) +
      -((s ^ 2 * ‖((L.comp centerCLM).comp k₁).comp j₂‖ ^ 2 / 2 : ℝ) : ℂ) +
      (-((s ^ 2 * ‖((L.comp centerCLM).comp k₂).comp j₁‖ ^ 2 / 2 : ℝ) : ℂ) +
      -((s ^ 2 * ‖((L.comp centerCLM).comp k₂).comp j₂‖ ^ 2 / 2 : ℝ) : ℂ)) =
    -((s ^ 2 * ‖L.comp i₁‖ ^ 2 / 2 : ℝ) : ℂ) +
      (-((s ^ 2 * ‖(L.comp i₂).comp j₁‖ ^ 2 / 2 : ℝ) : ℂ) +
      -((s ^ 2 * ‖(L.comp i₂).comp j₂‖ ^ 2 / 2 : ℝ) : ℂ))
  rw [e₁,e₂,e₃,e₄,ea,eb,ec]
  simp only [innerSL_apply_norm]
  norm_cast
  nlinarith [congrArg (fun x : ℝ => s^2 * x) (quad_norm_identity a b c)]

/-- In arbitrary finite real dimension, integral box for f(x+y) equals
the centered variance-matched Gaussian box. -/
theorem gaussian_box_formula [SecondCountableTopology E] (s : ℝ) {f : E → ℂ} (hf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1) :
    BKLMContinuousBox.box (scaledGaussian s E) (scaledGaussian s E) (fun z => f (z.1+z.2)) =
      BKLMCenteredBox.centeredBox (scaledGaussian s E) (scaledGaussian s E) f := by
  exact BKLMCenteredBox.centered_eq_of_center_preserving _ _ _ hf bf (center_preserving s)

#print axioms charFunDual_scaled
#print axioms center_preserving
#print axioms gaussian_box_formula
end BKLMGaussianCenter
