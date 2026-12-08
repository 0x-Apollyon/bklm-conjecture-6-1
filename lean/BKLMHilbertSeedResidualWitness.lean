module

public import BKLMTripleResidualWitness

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
noncomputable section
namespace BKLMHilbertSeedResidualWitness
open BKLMExactThreeRoleWitness BKLMTripleResidualWitness BKLMTripleBoxBound
open BKLMHermiteKernelMatrix BKLMModulatedHermiteDerivative

def triple {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
    (J : E ≃ₗᵢ[ℝ] E) (f : E → ℂ) : ℂ :=
  ∫ p : WithLp 2 (E × E),
    f (BKLMRolePolynomialPhase.roleMap (LinearIsometryEquiv.refl ℝ E) p) *
    f (BKLMRolePolynomialPhase.roleMap J p) *
    f (BKLMRolePolynomialPhase.roleMap J.symm p) ∂stdGaussian (WithLp 2 (E × E))

theorem triple_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
    (J : E ≃ₗᵢ[ℝ] E) (f : E → ℂ) (hf : Measurable f) :
    triple J f = targetForm J f f f := (target_seed_integral J f f f hf hf hf).symm

theorem seed_residual_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (b : ℝ), 0 < b ∧
    ∀ (ι : Type*) [Fintype ι]
      (J : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
      (_hJ : ∀ x, x+J x+J.symm x=0)
      (f g : EuclideanSpace ℝ ι → ℝ) (_hf : Measurable f) (_hg : Measurable g),
      (∀ x, f x ∈ Set.Icc 0 1) → (∀ x, g x ∈ Set.Icc 0 1) →
      ε ≤ ‖triple J (fun x => (f x : ℂ))-triple J (fun x => (g x : ℂ))‖ →
      ∃ (ξ : ι → ℝ) (p : MvPolynomial ι ℂ),
        (∃ c : (ι → ℕ) → ℂ, ∀ x, evalR p x = ∑ a ∈ BKLMFullMehlerCutoff.low D, c a * φ a x) ∧
        (∫ z : EuclideanSpace ℝ ι, ‖evalR p z.ofLp‖^2 ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ 1 ∧
        b ≤ ∫ z : EuclideanSpace ℝ ι, (f z-g z) * (phase ξ z * conj (evalR p z.ofLp)).re
              ∂stdGaussian (EuclideanSpace ℝ ι) := by
  obtain ⟨D,b,hb,H⟩ := residual_witness ε hε
  refine ⟨D,b,hb,?_⟩
  intro ι _ J hJ f g hf hg hF hG hlarge
  let E := EuclideanSpace ℝ ι
  let F : E → ℂ := fun x => f x
  let G : E → ℂ := fun x => g x
  have hFm : Measurable F := hf.complex_ofReal
  have hGm : Measurable G := hg.complex_ofReal
  change ε ≤ ‖triple J F-triple J G‖ at hlarge
  rw [triple_eq J F hFm, triple_eq J G hGm] at hlarge
  have hFb (x : E) : ‖F x‖ ≤ 1 := by
    rw [show ‖F x‖ = f x from by simp [F,abs_of_nonneg (hF x).1]]
    exact (hF x).2
  have hGb (x : E) : ‖G x‖ ≤ 1 := by
    rw [show ‖G x‖ = g x from by simp [G,abs_of_nonneg (hG x).1]]
    exact (hG x).2
  have hDb (x : E) : ‖F x-G x‖ ≤ 1 := by
    change ‖(f x : ℂ) - (g x : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(hF x).1,(hF x).2,(hG x).1,(hG x).2]
  obtain ⟨ξ,p,hD,hP,hcorr⟩ := H ι J hJ F G hFm hGm hFb hGb hDb hlarge
  refine ⟨ξ,p,hD,hP,?_⟩
  let w : E → ℂ := fun z => phase ξ z * (F z-G z) * conj (evalR p z.ofLp)
  have hwm : Measurable w := ((continuous_phase ξ).measurable.mul (hFm.sub hGm)).mul
    (Complex.continuous_conj.measurable.comp ((BKLMWeightedMidpointApprox.measurable_eval p).comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable))
  have hw2 : Integrable (fun z => ‖evalR p z.ofLp‖^2) (stdGaussian E) := by
    obtain ⟨c,hc⟩ := hD
    have hh : MemLp (evalR p) 2 (BKLMHermiteTensor.law ι) := by
      rw [funext hc]
      exact memLp_finsetSum _ fun a _ => (BKLMHermiteKernelGram.memLp_φ a).const_mul _
    let e := MeasurableEquiv.toLp 2 (ι → ℝ)
    have mp : MeasurePreserving e (BKLMHermiteTensor.law ι) (stdGaussian E) :=
      ⟨e.measurable,map_pi_eq_stdGaussian⟩
    have hq : MemLp (fun z : E => evalR p z.ofLp) 2 (stdGaussian E) := hh.comp_measurePreserving mp.symm
    exact (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).1 hq
  have hwi : Integrable w (stdGaussian E) := by
    have hmb : MemLp (fun z : E => evalR p z.ofLp) 2 (stdGaussian E) :=
      (memLp_two_iff_integrable_sq_norm ((BKLMWeightedMidpointApprox.measurable_eval p).comp
        (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable).aestronglyMeasurable).2 hw2
    apply (hmb.integrable (by norm_num)).norm.mono' hwm.aestronglyMeasurable
    filter_upwards with z
    simp only [w,norm_mul,phase_norm,one_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (hDb z)
  have he (z : E) : (w z).re = (f z-g z) * (phase ξ z * conj (evalR p z.ofLp)).re := by
    simp only [w,F,G,← Complex.ofReal_sub]
    rw [show phase ξ z * ((↑(f z-g z)):ℂ) * conj (evalR p z.ofLp) =
        ((↑(f z-g z)):ℂ) * (phase ξ z * conj (evalR p z.ofLp)) by ring,Complex.re_ofReal_mul]
  change b ≤ (∫ z, w z ∂stdGaussian E).re at hcorr
  have hc : (∫ z, (w z).re ∂stdGaussian E) = (∫ z, w z ∂stdGaussian E).re :=
    Complex.reCLM.integral_comp_comm hwi
  simp_rw [he] at hc
  exact hcorr.trans_eq hc.symm

#print axioms seed_residual_witness
end BKLMHilbertSeedResidualWitness
