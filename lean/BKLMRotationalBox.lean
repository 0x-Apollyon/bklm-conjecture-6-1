module

public import BKLMGaussianCenter

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ComplexConjugate
namespace BKLMRotationalBox

open BKLMGaussianCenter BKLMCenteredBox
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def origPair (J : E ≃ₗᵢ[ℝ] E) : E × E →L[ℝ] E × E :=
  let u := ContinuousLinearMap.fst ℝ E E
  let v := ContinuousLinearMap.snd ℝ E E
  (u + J.toContinuousLinearEquiv.toContinuousLinearMap.comp v).prod
    (u + J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp v)

def rectPair (J : E ≃ₗᵢ[ℝ] E) : E × E × E →L[ℝ] E × E :=
  let a := ContinuousLinearMap.fst ℝ E (E × E)
  let s := ContinuousLinearMap.snd ℝ E (E × E)
  let x := (ContinuousLinearMap.fst ℝ E E).comp s
  let y := (ContinuousLinearMap.snd ℝ E E).comp s
  let T := J.toContinuousLinearEquiv.toContinuousLinearMap
  let S := J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  (a - S.comp x).prod (-S.comp a - T.comp y)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cycle_square (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J x + J.symm x + x = 0) (x : E) :
    J (J x) = J.symm x := by
  have h := congrArg J (hJ x)
  simp only [map_add, map_zero, LinearIsometryEquiv.apply_symm_apply] at h
  have h' : J (J x) + (x + J x) = J.symm x + (x + J x) := by
    rw [← add_assoc, h]
    rw [show J.symm x + (x + J x) = J x + J.symm x + x by abel, hJ]
  exact add_right_cancel h'

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem norm_pair (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J x + J.symm x + x = 0)
    (a b : E) :
    ‖a+b‖^2 + ‖J.symm a + J b‖^2 = ‖a-J b‖^2 + ‖-J a‖^2 + ‖-J.symm b‖^2 := by
  have h : ⟪a,J.symm b⟫ + ⟪a,J b⟫ + ⟪a,b⟫ = 0 := by
    calc
      _ = ⟪a, J b + J.symm b + b⟫ := by simp only [inner_add_right]; ring
      _ = 0 := by rw [hJ, inner_zero_right]
  have h₁ : ⟪J.symm a, J b⟫ = ⟪a,J.symm b⟫ := by
    rw [← J.inner_map_map (J.symm a) (J b), J.apply_symm_apply, cycle_square J hJ]
  have h₂ : ⟪J b, J.symm a⟫ = ⟪a,J.symm b⟫ :=
    (real_inner_comm _ _).trans h₁
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    LinearIsometryEquiv.inner_map_map, h₁, h₂]
  linarith [real_inner_comm b a, real_inner_comm (J b) a]

/-- The rotated pair and the shared-seed pair have exactly the same
Gaussian law, even though the resulting three-role law is singular. -/
theorem pair_law (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J x + J.symm x + x = 0)
    (s : ℝ) :
    ((scaledGaussian s E).prod (scaledGaussian s E)).map (origPair J) =
      ((scaledGaussian s E).prod ((scaledGaussian s E).prod (scaledGaussian s E))).map (rectPair J) := by
  apply Measure.ext_of_charFunDual
  ext L
  simp_rw [charFunDual_map, charFunDual_prod, charFunDual_scaled, ← Complex.exp_add]
  congr 1
  let i₁ := ContinuousLinearMap.inl ℝ E E
  let i₂ := ContinuousLinearMap.inr ℝ E E
  let k₁ := ContinuousLinearMap.inl ℝ E (E × E)
  let k₂ := ContinuousLinearMap.inr ℝ E (E × E)
  let a := (InnerProductSpace.toDual ℝ E).symm (L.comp i₁)
  let b := (InnerProductSpace.toDual ℝ E).symm (L.comp i₂)
  have split (z : E × E) : L z = ⟪a,z.1⟫ + ⟪b,z.2⟫ := by
    simpa only [a,b,InnerProductSpace.toDual_symm_apply] using (L.comp_inl_add_comp_inr z).symm
  have flip (x y : E) : ⟪x,J y⟫ = ⟪J.symm x,y⟫ := by
    rw [← J.inner_map_map (J.symm x) y, J.apply_symm_apply]
  have flips (x y : E) : ⟪x,J.symm y⟫ = ⟪J x,y⟫ := by
    rw [← J.symm.inner_map_map (J x) y, J.symm_apply_apply]
  have e₁ : (L.comp (origPair J)).comp i₁ = innerSL ℝ (a+b) := by
    ext x
    change L (x + J 0, x + J.symm 0) = _
    rw [split]
    simp [innerSL_apply_apply]
  have e₂ : (L.comp (origPair J)).comp i₂ = innerSL ℝ (J.symm a+J b) := by
    ext x
    change L (0 + J x, 0 + J.symm x) = _
    rw [split]
    simp [innerSL_apply_apply, flip, flips]
  have e₃ : (L.comp (rectPair J)).comp k₁ = innerSL ℝ (a-J b) := by
    ext x
    change L (x - J.symm 0, -J.symm x - J 0) = _
    rw [split]
    simp [innerSL_apply_apply, flips, sub_eq_add_neg]
  have e₄ : ((L.comp (rectPair J)).comp k₂).comp i₁ = innerSL ℝ (-J a) := by
    ext x
    change L (0 - J.symm x, -J.symm 0 - J 0) = _
    rw [split]
    simp [innerSL_apply_apply, flips]
  have e₅ : ((L.comp (rectPair J)).comp k₂).comp i₂ = innerSL ℝ (-J.symm b) := by
    ext x
    change L (0 - J.symm 0, -J.symm 0 - J x) = _
    rw [split]
    simp [innerSL_apply_apply, flip]
  change -((s ^ 2 * ‖(L.comp (origPair J)).comp i₁‖ ^ 2 / 2 : ℝ) : ℂ) +
      -((s ^ 2 * ‖(L.comp (origPair J)).comp i₂‖ ^ 2 / 2 : ℝ) : ℂ) =
    -((s ^ 2 * ‖(L.comp (rectPair J)).comp k₁‖ ^ 2 / 2 : ℝ) : ℂ) +
      (-((s ^ 2 * ‖((L.comp (rectPair J)).comp k₂).comp i₁‖ ^ 2 / 2 : ℝ) : ℂ) +
      -((s ^ 2 * ‖((L.comp (rectPair J)).comp k₂).comp i₂‖ ^ 2 / 2 : ℝ) : ℂ))
  rw [e₁,e₂,e₃,e₄,e₅]
  simp only [innerSL_apply_norm]
  norm_cast
  nlinarith [congrArg (fun x : ℝ => s^2 * x) (norm_pair J hJ a b)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem orig_recover (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J x + J.symm x + x = 0) (u v : E) :
    -J (u + J v) - J.symm (u + J.symm v) = u + v := by
  have hJs : J.symm (J.symm v) = J v := by
    simpa only [J.apply_symm_apply] using (cycle_square J hJ (J.symm v)).symm
  have hx (x : E) : -(J x + J.symm x) = x := neg_eq_of_add_eq_zero_right (hJ x)
  rw [map_add, map_add, cycle_square J hJ, hJs]
  calc
    _ = -(J u + J.symm u) + -(J v + J.symm v) := by abel
    _ = _ := by rw [hx, hx]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem rect_recover (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J x + J.symm x + x = 0) (a x y : E) :
    -J (a - J.symm x) - J.symm (-J.symm a - J y) = x + y := by
  have hJs : J.symm (J.symm a) = J a := by
    simpa only [J.apply_symm_apply] using (cycle_square J hJ (J.symm a)).symm
  rw [map_sub, map_sub, map_neg, J.apply_symm_apply, J.symm_apply_apply, hJs]
  abel

/-- Exponent-four box bound for the rotational three-role law. The two
input vectors are independent scaled Gaussians; scaling by √(1/2)
therefore gives the standard-marginal form. -/
theorem rotational_box_bound [SecondCountableTopology E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J x + J.symm x + x = 0)
    (s : ℝ) {f g h : E → ℂ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1) :
    ‖∫ z : E × E, f (z.1 + z.2) * g (z.1 + J z.2) * h (z.1 + J.symm z.2)
        ∂(scaledGaussian s E).prod (scaledGaussian s E)‖^4 ≤
      centeredBox (scaledGaussian s E) (scaledGaussian s E) f := by
  let μ := scaledGaussian s E
  let F : E × E → ℂ := fun z => f (-J z.1 - J.symm z.2) * g z.1 * h z.2
  have hF : Measurable F := by
    exact ((hf.comp ((J.continuous.measurable.comp measurable_fst).neg.sub
      (J.symm.continuous.measurable.comp measurable_snd))).mul
      (hg.comp measurable_fst)).mul (hh.comp measurable_snd)
  have he : (∫ z : E × E, f (z.1 + z.2) * g (z.1 + J z.2) * h (z.1 + J.symm z.2)
        ∂μ.prod μ) =
    ∫ z : E × E × E, f (z.2.1 + z.2.2) * g (z.1 - J.symm z.2.1) *
        h (-J.symm z.1 - J z.2.2) ∂μ.prod (μ.prod μ) := by
    calc
      _ = ∫ z, F ((origPair J) z) ∂μ.prod μ := by
        apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        change _ = f (-J (z.1 + J z.2) - J.symm (z.1 + J.symm z.2)) *
          g (z.1 + J z.2) * h (z.1 + J.symm z.2)
        rw [orig_recover J hJ]
      _ = ∫ z, F z ∂(μ.prod μ).map (origPair J) := (integral_map
        (origPair J).measurable.aemeasurable hF.aestronglyMeasurable).symm
      _ = ∫ z, F z ∂(μ.prod (μ.prod μ)).map (rectPair J) := by rw [pair_law J hJ s]
      _ = ∫ z, F ((rectPair J) z) ∂μ.prod (μ.prod μ) :=
        integral_map (rectPair J).measurable.aemeasurable hF.aestronglyMeasurable
      _ = _ := by
        apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        change f (-J (z.1 - J.symm z.2.1) - J.symm (-J.symm z.1 - J z.2.2)) *
          g (z.1 - J.symm z.2.1) * h (-J.symm z.1 - J z.2.2) = _
        rw [rect_recover J hJ]
  let Q : E × E × E → ℂ := fun z => f (z.2.1 + z.2.2) * g (z.1 - J.symm z.2.1) *
      h (-J.symm z.1 - J z.2.2)
  let G : E × E → ℂ := fun z => g (z.1 - J.symm z.2)
  let H : E × E → ℂ := fun z => h (-J.symm z.1 - J z.2)
  have hg' : Measurable G := hg.comp (measurable_fst.sub
    (J.symm.continuous.measurable.comp measurable_snd))
  have hh' : Measurable H := hh.comp ((J.symm.continuous.measurable.comp measurable_fst).neg.sub
    (J.continuous.measurable.comp measurable_snd))
  have hq : Measurable Q := by
    exact ((hf.comp ((measurable_fst.comp measurable_snd).add
      (measurable_snd.comp measurable_snd))).mul
      (hg'.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
      (hh'.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have bQ (z : E × E × E) : ‖Q z‖ ≤ 1 := by
    dsimp only [Q]
    simp only [norm_mul]
    calc
      _ ≤ (1 : ℝ) * 1 * 1 := by gcongr <;> first | apply bf | apply bg | apply bh
      _ = 1 := by norm_num
  have iQ : Integrable Q (μ.prod (μ.prod μ)) :=
    (integrable_const (1:ℝ)).mono' hq.aestronglyMeasurable (Filter.Eventually.of_forall bQ)
  have hi (a : E) : Integrable (fun z : E × E => Q (a,z)) (μ.prod μ) :=
    (integrable_const (1:ℝ)).mono' (hq.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => bQ (a,z))
  have hfinal := BKLMContinuousBox.average_rectangular_bound μ μ μ
    (hf.comp (measurable_fst.add measurable_snd)) hg' hh' (fun z => bf (z.1+z.2))
    (fun z => bg (z.1 - J.symm z.2)) (fun z => bh (-J.symm z.1 - J z.2))
  rw [he]
  change ‖∫ z, Q z ∂μ.prod (μ.prod μ)‖^4 ≤ _
  rw [integral_prod _ iQ]
  simp_rw [integral_prod (fun z : E × E => Q (_,z)) (hi _)]
  rw [← gaussian_box_formula s hf bf]
  have hiter : (∫ a, ∫ x, ∫ y, Q (a,x,y) ∂μ ∂μ ∂μ) =
      ∫ a, ∫ x, G (a,x) * (∫ y, f (x+y) * H (a,y) ∂μ) ∂μ ∂μ := by
    apply integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (∫ y, f (x+y) * g (a-J.symm x) * h (-J.symm a-J y) ∂μ) =
      g (a-J.symm x) * (∫ y, f (x+y) * h (-J.symm a-J y) ∂μ)
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [hiter]
  exact hfinal

#print axioms pair_law
#print axioms rotational_box_bound
end BKLMRotationalBox
