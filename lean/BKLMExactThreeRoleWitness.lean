module

public import BKLMTripleBoxBound
public import BKLMPolynomialInverseWitness

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ComplexConjugate
noncomputable section
namespace BKLMExactThreeRoleWitness
open BKLMGaussianSmoothing BKLMTripleBoxBound BKLMBoxDefinitions BKLMBoxContinuityNorm
open BKLMBoxExactCompatibility BKLMHermiteTensor BKLMHermiteKernelMatrix
open BKLMPolynomialInverseWitness BKLMModulatedCorrelation BKLMModulatedHermiteDerivative

variable {ι : Type*} [Fintype ι]
local notation "X" => (ι → ℝ)
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V
local notation "Q" => Real.sqrt (1/2 : ℝ)

theorem euclidean_rect_box {f : V → ℂ} (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    BKLMContinuousBox.box γ γ (rectF f) =
      boxValue (fun x : X => f (WithLp.toLp 2 x)) := by
  let e := MeasurableEquiv.toLp 2 X
  let F := fun x : X => f (e x)
  let K := rectF f
  have hK : Measurable K := by unfold K rectF; fun_prop
  have hnK (p : V × V) : ‖K p‖ ≤ 1 := hb _
  have hfC : Measurable F := hf.comp e.measurable
  have hF : Measurable (mid F) := hfC.comp (mid_preserving (ι := ι)).measurable
  change BKLMContinuousBox.box γ γ K = boxValue F
  rw [← standard_box F hfC (fun _ => hb _)]
  apply Complex.ofReal_injective
  rw [BKLMContinuousBox.box_cast_eq_quad γ γ hK hnK,
    BKLMContinuousBox.box_cast_eq_quad (law ι) (law ι) hF (fun _ => hb _)]
  let v : (V × V) × (V × V) → ℂ := fun z =>
    (K (z.2.1,z.1.1) * conj (K (z.2.1,z.1.2))) *
      conj (K (z.2.2,z.1.1) * conj (K (z.2.2,z.1.2)))
  have mp : MeasurePreserving e (law ι) γ := ⟨e.measurable,map_pi_eq_stdGaussian⟩
  let pp := e.prodCongr e
  let p4 := pp.prodCongr pp
  have mp4 : MeasurePreserving p4 (((law ι).prod (law ι)).prod ((law ι).prod (law ι)))
      (Measure.prod (Measure.prod γ γ) (Measure.prod γ γ)) := (mp.prod mp).prod (mp.prod mp)
  have he := mp4.integral_comp p4.measurableEmbedding v
  have hq (x y : X) : K (e x,e y) = mid F (x,y) := by
    unfold K rectF mid F
    congr 1
  change (∫ p, v p ∂Measure.prod (Measure.prod γ γ) (Measure.prod γ γ)) = _
  rw [← he]
  apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change (K (e p.2.1,e p.1.1)*conj (K (e p.2.1,e p.1.2))) *
    conj (K (e p.2.2,e p.1.1)*conj (K (e p.2.2,e p.1.2))) = _
  simp only [hq]

theorem sqrt_half_eq : Q = (Real.sqrt 2)⁻¹ := by
  rw [one_div, Real.sqrt_inv]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]

local notation "Seed" => WithLp 2 (E × E)

theorem target_seed_integral (J : E ≃ₗᵢ[ℝ] E) (f g h : E → ℂ)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    targetForm J f g h = ∫ p : Seed,
      f (BKLMRolePolynomialPhase.roleMap (LinearIsometryEquiv.refl ℝ E) p) *
      g (BKLMRolePolynomialPhase.roleMap J p) * h (BKLMRolePolynomialPhase.roleMap J.symm p)
        ∂stdGaussian Seed := by
  let e := MeasurableEquiv.toLp 2 (E × E)
  let F : Seed → ℂ := fun p =>
    f (BKLMRolePolynomialPhase.roleMap (LinearIsometryEquiv.refl ℝ E) p) *
    g (BKLMRolePolynomialPhase.roleMap J p) * h (BKLMRolePolynomialPhase.roleMap J.symm p)
  have hF : Measurable F := by unfold F; fun_prop
  have mp : MeasurePreserving e ((stdGaussian E).prod (stdGaussian E)) (stdGaussian Seed) :=
    ⟨e.measurable,BKLMJointPhaseRefresh.two_seed_hilbert_law⟩
  have hp : MeasurePreserving (fun p : Seeds E => (p.1,p.2.1))
      (BKLMGaussianSmoothing.law E) ((stdGaussian E).prod (stdGaussian E)) :=
    (MeasurePreserving.id (stdGaussian E)).prod measurePreserving_fst
  have hmp := mp.comp hp
  have He (p : Seeds E) :
      f (Q • (p.1+p.2.1)) * g (Q • (p.1+J p.2.1)) * h (Q • (p.1+J.symm p.2.1)) =
        F (e (p.1,p.2.1)) := by
    unfold F
    rw [sqrt_half_eq]
    rfl
  unfold targetForm
  simp_rw [He]
  change (∫ p, F ((e ∘ (fun p : Seeds E => (p.1,p.2.1))) p) ∂BKLMGaussianSmoothing.law E) =
    ∫ p, F p ∂stdGaussian Seed
  rw [← integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable, hmp.map_eq]

end

theorem direct_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (b : ℝ), 0 < b ∧
      ∀ (ι : Type*) [Fintype ι]
        (J : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
        (_hJ : ∀ x, x+J x+J.symm x=0)
        (f g h : EuclideanSpace ℝ ι → ℂ)
        (_hf : Measurable f) (_hg : Measurable g) (_hh : Measurable h),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖targetForm J f g h‖ →
        ∃ (ξ : ι → ℝ) (p : MvPolynomial ι ℂ),
          (∃ c : (ι → ℕ) → ℂ, ∀ x, evalR p x = ∑ a ∈ BKLMFullMehlerCutoff.low D, c a * φ a x) ∧
          (∫ z : EuclideanSpace ℝ ι, ‖evalR p z.ofLp‖^2 ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ 1 ∧
          b ≤ (∫ z : EuclideanSpace ℝ ι, phase ξ z * f z * conj (evalR p z.ofLp)
                ∂stdGaussian (EuclideanSpace ℝ ι)).re := by
  obtain ⟨D,b,hb,H⟩ := measurable_witness (ε^4) (pow_pos hε _)
  refine ⟨D,b,hb,?_⟩
  intro J _ QJ hJ f g h hf hg hh bf bg bh hlarge
  let E := EuclideanSpace ℝ J
  let e := MeasurableEquiv.toLp 2 (J → ℝ)
  let F : (J → ℝ) → ℂ := fun x => f (e x)
  have hF : Measurable F := hf.comp e.measurable
  have hFp : MemLp F 2 (law J) := MemLp.of_bound hF.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => bf _)
  have hB := (pow_le_pow_left₀ hε.le hlarge 4).trans (target_bound QJ hJ hf hg hh bf bg bh)
  rw [euclidean_rect_box hf bf] at hB
  obtain ⟨ξ,p,hD,hp,hcross⟩ := H J F hF hFp (fun x => bf _) hB
  have mp : MeasurePreserving e (law J) (stdGaussian E) := ⟨e.measurable,map_pi_eq_stdGaussian⟩
  let P : E → ℝ := fun z => ‖evalR p z.ofLp‖^2
  let C : E → ℂ := fun z => phase ξ z * f z * conj (evalR p z.ofLp)
  have hP := mp.integral_comp e.measurableEmbedding P
  have hC := mp.integral_comp e.measurableEmbedding C
  refine ⟨ξ,p,hD,?_ ,?_⟩
  · exact hP.symm.le.trans hp
  · exact hcross.trans_eq (congrArg Complex.re hC)

#print axioms euclidean_rect_box
#print axioms target_seed_integral
#print axioms direct_witness
end BKLMExactThreeRoleWitness
