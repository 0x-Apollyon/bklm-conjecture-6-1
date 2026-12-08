module

public import BKLMTripleBoxReadout
public import BKLMContinuousBox
public import BKLMBoxExactCompatibility

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
namespace BKLMTripleBoxBound

open BKLMGaussianSmoothing BKLMTripleBoxReadout
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
local notation "γ" => stdGaussian E
local notation "q" => Real.sqrt (1/2 : ℝ)
local notation "Ω" => Seeds E
local notation "G" => BKLMGaussianSmoothing.law E

def negJ (J : E ≃ₗᵢ[ℝ] E) : E ≃ₗᵢ[ℝ] E := J.trans (LinearIsometryEquiv.neg ℝ)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E] in
@[simp] theorem negJ_apply (J : E ≃ₗᵢ[ℝ] E) (x : E) : negJ J x = -J x := rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E] in
theorem square_eq_inv (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x : E, x+J x+J.symm x=0) (x : E) :
    J (J x) = J.symm x := by
  have h := congrArg (fun y => J y) (hJ x)
  simp only [map_add,LinearIsometryEquiv.apply_symm_apply,map_zero] at h
  have h0 := hJ x
  calc
    _ = (J x+J (J x)+x)-(x+J x) := by abel
    _ = _ := by rw [h,← h0]; abel

def recover (J : E ≃ₗᵢ[ℝ] E) (z : E × E) : E := negJ J (z.1+z.2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E] in
theorem recover_target (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x : E, x+J x+J.symm x=0) (p : Ω) :
    recover J (targetPair J p) = q • (p.1+p.2.1) := by
  unfold recover
  rw [targetPair_apply, ← smul_add, negJ_apply, map_smul, ← smul_neg]
  congr 1
  simp only [map_add,square_eq_inv J hJ]
  have he : J p.1 + J.symm p.1 + (J p.2.1+J.symm p.2.1) =
      -(p.1+p.2.1) := by
    calc
      _ = ((p.1+J p.1+J.symm p.1)+(p.2.1+J p.2.1+J.symm p.2.1))-(p.1+p.2.1) := by abel
      _ = _ := by simp [hJ]
  rw [show J p.1 + J.symm p.2.1 + (J.symm p.1 + J p.2.1) =
      J p.1 + J.symm p.1 + (J p.2.1+J.symm p.2.1) by abel,he,neg_neg]

def targetForm (J : E ≃ₗᵢ[ℝ] E) (f g h : E → ℂ) : ℂ :=
  ∫ p : Ω, f (q • (p.1+p.2.1)) * g (q • (p.1+J p.2.1)) *
    h (q • (p.1+J.symm p.2.1)) ∂G

def rectF (f : E → ℂ) (p : E × E) : ℂ := f (q • (p.1+p.2))
def rectG (J : E ≃ₗᵢ[ℝ] E) (g : E → ℂ) (p : E × E) : ℂ := g (q • (p.1-J.symm p.2))
def rectH (J : E ≃ₗᵢ[ℝ] E) (h : E → ℂ) (p : E × E) : ℂ :=
  h (J.symm (q • (-p.1-J.symm p.2)))

theorem rotated_law (J : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (fun p : Ω => (p.1,negJ J p.2.1,negJ J p.2.2.1,p.2.2.2)) G G := by
  have hJ : MeasurePreserving (negJ J) γ γ := ⟨(negJ J).continuous.measurable,stdGaussian_map _⟩
  exact (MeasurePreserving.id γ).prod (hJ.prod (hJ.prod (MeasurePreserving.id γ)))

theorem target_rect_form (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x : E, x+J x+J.symm x=0)
    {f g h : E → ℂ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ x, ‖f x‖ ≤ 1) (bg : ∀ x, ‖g x‖ ≤ 1) (bh : ∀ x, ‖h x‖ ≤ 1) :
    targetForm J f g h =
      ∫ a, ∫ b, rectG J g (a,b) * (∫ c, rectF f (b,c) * rectH J h (a,c) ∂γ) ∂γ ∂γ := by
  let W : E × E → ℂ := fun p => f (recover J p) * g p.1 * h (J.symm p.2)
  have hW : Measurable W := by unfold W recover; fun_prop
  have he (p : Ω) : W (targetPair J p) = f (q • (p.1+p.2.1)) * g (q • (p.1+J p.2.1)) *
      h (q • (p.1+J.symm p.2.1)) := by
    dsimp [W]
    rw [recover_target J hJ,targetPair_apply]
    simp [map_smul,map_add]
  unfold targetForm
  simp_rw [← he]
  rw [← integral_map (targetPair J).measurable.aemeasurable hW.aestronglyMeasurable,
    targetPair_law J hJ, integral_map (mix q q 0 0 (-q) 0 q 0).measurable.aemeasurable hW.aestronglyMeasurable]
  let R : Ω → ℂ := fun p => rectG J g (p.1,p.2.1) *
    (rectF f (p.2.1,p.2.2.1)*rectH J h (p.1,p.2.2.1))
  have hR : Measurable R := by unfold R rectF rectG rectH; fun_prop
  have hE (p : Ω) :
      W (mix q q 0 0 (-q) 0 q 0 p) = R (p.1,negJ J p.2.1,negJ J p.2.2.1,p.2.2.2) := by
    have H0 : recover J (mix q q 0 0 (-q) 0 q 0 p) = q • (negJ J p.2.1+negJ J p.2.2.1) := by
      unfold recover
      simp only [mix_apply,zero_smul,add_zero,negJ_apply]
      rw [show q • p.1+q • p.2.1+((-q) • p.1+q • p.2.2.1) =
        q • (p.2.1+p.2.2.1) by module]
      simp [map_smul,map_add,smul_neg,add_comm]
    have H1 : (mix q q 0 0 (-q) 0 q 0 p).1 = q • (p.1-J.symm (negJ J p.2.1)) := by
      simp [mix_apply,smul_add]
    have H2 : (mix q q 0 0 (-q) 0 q 0 p).2 = q • (-p.1-J.symm (negJ J p.2.2.1)) := by
      simp [mix_apply,smul_add,smul_neg]
    unfold W R rectF rectG rectH
    rw [H0,H1,H2]
    ring
  have ht := rotated_law J
  simp_rw [hE]
  rw [← integral_map ht.measurable.aemeasurable hR.aestronglyMeasurable, ht.map_eq]
  have hRB (p : Ω) : ‖R p‖ ≤ 1 := by
    simp only [R,norm_mul,rectF,rectG,rectH]
    exact (mul_le_mul (bg _) (mul_le_mul (bf _) (bh _) (norm_nonneg _) (by norm_num))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)).trans (by norm_num)
  have hRi : Integrable R G := (integrable_const (1:ℝ)).mono' hR.aestronglyMeasurable
    (Filter.Eventually.of_forall hRB)
  change (∫ p, R p ∂Measure.prod γ (Measure.prod γ (Measure.prod γ γ))) = _
  rw [integral_prod _ hRi]
  apply integral_congr_ae
  filter_upwards [hRi.prod_right_ae] with a ha
  rw [integral_prod _ ha]
  apply integral_congr_ae
  filter_upwards [ha.prod_right_ae] with b hb
  rw [integral_prod _ hb]
  simp [R,integral_const_mul]

theorem target_bound (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x : E, x+J x+J.symm x=0)
    {f g h : E → ℂ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ x, ‖f x‖ ≤ 1) (bg : ∀ x, ‖g x‖ ≤ 1) (bh : ∀ x, ‖h x‖ ≤ 1) :
    ‖targetForm J f g h‖^4 ≤ BKLMContinuousBox.box γ γ (rectF f) := by
  rw [target_rect_form J hJ hf hg hh bf bg bh]
  exact BKLMContinuousBox.average_rectangular_bound γ γ γ
    (by unfold rectF; fun_prop) (by unfold rectG; fun_prop) (by unfold rectH; fun_prop)
    (fun _ => bf _) (fun _ => bg _) (fun _ => bh _)

#print axioms target_bound
end BKLMTripleBoxBound
