module

public import BKLMModulatedHermiteEnergy
public import BKLMFullMehlerCutoff
public import BKLMRefreshIntegral

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal
noncomputable section
namespace BKLMModulatedCorrelation
open BKLMHermiteTensor BKLMFullMehlerSpectrum BKLMModulatedHermiteDerivative

variable {ι : Type*} [Fintype ι]
local notation "X" => (ι → ℝ)
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V
local notation "L" => Lp ℂ 2 (law ι)

def modulation (ξ : ι → ℝ) (f : X → ℂ) (x : X) : ℂ :=
  phase ξ (WithLp.toLp 2 x) * f x

theorem measurable_modulation (ξ : ι → ℝ) {f : X → ℂ} (hf : Measurable f) :
    Measurable (modulation ξ f) :=
  ((continuous_phase ξ).measurable.comp (MeasurableEquiv.toLp 2 X).measurable).mul hf

theorem memLp_modulation (ξ : ι → ℝ) {f : X → ℂ} (hf : Measurable f) (hLp : MemLp f 2 (law ι)) :
    MemLp (modulation ξ f) 2 (law ι) :=
  hLp.norm.mono' (measurable_modulation ξ hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simp [modulation, phase_norm])

theorem modulation_difference (ξ : ι → ℝ) (f g : X → ℂ) :
    modulation ξ f - modulation ξ g = modulation ξ (f-g) := by
  funext x
  simp [modulation, mul_sub]

theorem modulation_norm (ξ : ι → ℝ) {f : X → ℂ} (hf : Measurable f) (hLp : MemLp f 2 (law ι)) :
    ‖(memLp_modulation ξ hf hLp).toLp (modulation ξ f)‖ = ‖hLp.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (measurable_modulation ξ hf).aestronglyMeasurable
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by simp [modulation, phase_norm])

theorem norm_sq_toLp {f : X → ℂ} (h : MemLp f 2 (law ι)) :
    ‖h.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂law ι := by
  have hc : inner ℂ (h.toLp f) (h.toLp f) = ((‖h.toLp f‖ : ℝ) : ℂ)^2 :=
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  rw [L2.inner_def] at hc
  have he : (fun x => inner ℂ (h.toLp f x) (h.toLp f x)) =ᵐ[law ι]
      fun x => ((‖f x‖^2 : ℝ) : ℂ) := by
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [integral_congr_ae he, integral_complex_ofReal, ← Complex.ofReal_pow] at hc
  exact (Complex.ofReal_injective hc).symm

def corr (r s : ℝ) (hrs : r^2+s^2=1) (f : L) : ℝ :=
  (inner ℂ (pull (gaussianMix r s) (preserving_mix r s hrs) f)
    (pull Prod.fst fst_preserving f)).re

theorem corr_lipschitz (r s : ℝ) (hrs : r^2+s^2=1) (f g : L) :
    |corr r s hrs f - corr r s hrs g| ≤ (‖f‖ + ‖g‖) * ‖f-g‖ := by
  let A := pull (gaussianMix (ι := ι) r s) (preserving_mix r s hrs)
  let B := pull Prod.fst (fst_preserving (ι := ι))
  have hA (x : L) : ‖A x‖ = ‖x‖ :=
    (Lp.compMeasurePreservingₗᵢ ℂ (gaussianMix r s) (preserving_mix r s hrs)).norm_map x
  have hB (x : L) : ‖B x‖ = ‖x‖ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ fst_preserving).norm_map x
  have he : inner ℂ (A f) (B f) - inner ℂ (A g) (B g) =
      inner ℂ (A (f-g)) (B f) + inner ℂ (A g) (B (f-g)) := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    abel
  change |(inner ℂ (A f) (B f)).re - (inner ℂ (A g) (B g)).re| ≤ _
  rw [← Complex.sub_re, he]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have h₁ := norm_inner_le_norm (𝕜 := ℂ) (A (f-g)) (B f)
  have h₂ := norm_inner_le_norm (𝕜 := ℂ) (A g) (B (f-g))
  rw [hA, hB] at h₁ h₂
  linarith [mul_comm ‖f-g‖ ‖f‖, add_mul ‖f‖ ‖g‖ ‖f-g‖]

theorem corr_formula (r s : ℝ) (hrs : r^2+s^2=1) {f : X → ℂ} (h : MemLp f 2 (law ι)) :
    corr r s hrs (h.toLp f) =
      (∫ p, f p.1 * conj (f (gaussianMix r s p)) ∂(law ι).prod (law ι)).re := by
  let A := pull (gaussianMix (ι := ι) r s) (preserving_mix r s hrs) (h.toLp f)
  let B := pull Prod.fst fst_preserving (h.toLp f)
  have he (g : X × X → X) (hg : MeasurePreserving g ((law ι).prod (law ι)) (law ι)) :
      (pull g hg (h.toLp f) : X × X → ℂ) =ᵐ[(law ι).prod (law ι)] f ∘ g :=
    (Lp.coeFn_compMeasurePreserving _ hg).trans (hg.quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp)
  have H : (fun p => inner ℂ (A p) (B p)) =ᵐ[(law ι).prod (law ι)] fun p =>
      f p.1 * conj (f (gaussianMix r s p)) := by
    filter_upwards [he (gaussianMix r s) (preserving_mix r s hrs), he Prod.fst fst_preserving] with p hA hB
    change A p = _ at hA
    change B p = _ at hB
    rw [RCLike.inner_apply, hA,hB]
    rfl
  exact congrArg Complex.re ((L2.inner_def A B).trans (integral_congr_ae H))

theorem corr_euclidean (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) {f : X → ℂ} (h : MemLp f 2 (law ι)) :
    let s := Real.sqrt (1-r^2)
    let hrs : r^2+s^2=1 := by dsimp [s]; rw [Real.sq_sqrt (by nlinarith)]; ring
    corr r s hrs (h.toLp f) =
      (∫ x, ∫ y, BKLMRefreshIntegral.twoPort r (fun z : V => f z.ofLp) x y ∂γ ∂γ).re := by
  dsimp only
  let s := Real.sqrt (1-r^2)
  let hrs : r^2+s^2=1 := by dsimp [s]; rw [Real.sq_sqrt (by nlinarith)]; ring
  let e := MeasurableEquiv.toLp 2 X
  let F : V → ℂ := fun z => f z.ofLp
  let G : V × V → ℂ := fun p => BKLMRefreshIntegral.twoPort r F p.1 p.2
  have hmp : MeasurePreserving e (law ι) γ := ⟨e.measurable,map_pi_eq_stdGaussian⟩
  have hi : MemLp F 2 γ := h.comp_measurePreserving hmp.symm
  have hMix : MeasurePreserving (BKLMJointPhaseRefresh.refresh (E := V) r s)
      (Measure.prod γ γ) γ :=
    ⟨(BKLMJointPhaseRefresh.refresh (E := V) r s).measurable, BKLMJointPhaseRefresh.refresh_law r s hrs⟩
  have hFst : MeasurePreserving (Prod.fst : V × V → V) (Measure.prod γ γ) γ := measurePreserving_fst
  have hg : Integrable G (Measure.prod γ γ) :=
    (hi.comp_measurePreserving hFst).integrable_mul
      (show MemLp (fun p => conj (F (BKLMJointPhaseRefresh.refresh r s p))) 2 (Measure.prod γ γ) from
        (hi.comp_measurePreserving hMix).of_le
          (Complex.continuous_conj.comp_aestronglyMeasurable
            (hi.comp_measurePreserving hMix).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun _ => by simp))
  let Q : X × X → ℂ := fun p => f p.1 * conj (f (gaussianMix r s p))
  have hQ : G ∘ (Prod.map e e) = Q := rfl
  have hh : (∫ p, G (Prod.map e e p) ∂(law ι).prod (law ι)) = ∫ p, G p ∂Measure.prod γ γ :=
    (hmp.prod hmp).integral_comp (e.prodCongr e).measurableEmbedding G
  rw [corr_formula r s hrs h]
  change (∫ p, Q p ∂(law ι).prod (law ι)).re = _
  rw [show (∫ p, Q p ∂(law ι).prod (law ι)) = ∫ p, G p ∂Measure.prod γ γ from hQ ▸ hh,
    integral_prod _ hg]

#print axioms modulation_norm
#print axioms norm_sq_toLp
#print axioms corr_formula
#print axioms corr_lipschitz
#print axioms corr_euclidean
end BKLMModulatedCorrelation
