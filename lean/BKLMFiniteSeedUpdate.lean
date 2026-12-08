module

public import BKLMClippedLoss
public import BKLMCharacteristicScore

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMFiniteSeedUpdate
open BKLMHermiteKernelMatrix BKLMModulatedHermiteDerivative BKLMClippedLoss
open BKLMHilbertSeedResidualWitness

def degreeWitness {ι : Type*} [Fintype ι] (D : ℕ) (p : MvPolynomial ι ℂ) : Prop :=
  ∃ c : (ι → ℕ) → ℂ, ∀ x, evalR p x = ∑ a ∈ BKLMFullMehlerCutoff.low D, c a * φ a x

def polynomialValue {ι : Type*} (p : MvPolynomial ι ℂ) (z : EuclideanSpace ℝ ι) : ℂ :=
  evalR p z.ofLp

def energy {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ) : ℝ :=
  ∫ z, ‖polynomialValue p z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)

def loss {ι : Type*} [Fintype ι] (f a : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  ∫ z, (f z - a z) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)

def update {ι : Type*} [Fintype ι] (R b : ℝ) (ξ : ι → ℝ)
    (p : MvPolynomial ι ℂ) (a : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  BKLMVariationalApprox.clip01 (a z + (b/2) *
    read R (phase ξ z) ((polynomialValue p z).re : EReal) ((polynomialValue p z).im : EReal))

theorem degreeWitness_zero {ι : Type*} [Fintype ι] (D : ℕ) :
    degreeWitness (ι := ι) D 0 := by
  refine ⟨fun _ => 0, ?_⟩
  intro x
  simp [evalR]

theorem energy_zero {ι : Type*} [Fintype ι] : energy (ι := ι) 0 = 0 := by
  simp [energy,polynomialValue,evalR]

set_option maxHeartbeats 1200000 in
theorem finite_seed_update (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (b R : ℝ), 0 < b ∧ 0 < R ∧
    ∀ (ι : Type*) [Fintype ι]
      (J : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
      (_hJ : ∀ x, x+J x+J.symm x=0)
      (f a : EuclideanSpace ℝ ι → ℝ) (_hf : Measurable f) (_ha : Measurable a),
      (∀ x, f x ∈ Set.Icc 0 1) → (∀ x, a x ∈ Set.Icc 0 1) →
      ε ≤ ‖triple J (fun x => (f x : ℂ))-triple J (fun x => (a x : ℂ))‖ →
      ∃ (ξ : ι → ℝ) (p : MvPolynomial ι ℂ),
        degreeWitness D p ∧ energy p ≤ 1 ∧
        loss f (update R b ξ p a) ≤ loss f a - b^2/4 := by
  obtain ⟨D,b,hb,H⟩ := seed_residual_witness ε hε
  let R := 2 / b
  have hR : 0 < R := div_pos (by norm_num) hb
  have hRb : 1 / R ≤ b / 2 := by
    dsimp [R]
    rw [div_div_eq_mul_div,one_mul]
  refine ⟨D,b,R,hb,hR,?_⟩
  intro ι _ J hJ f a hf ha hF hA hlarge
  obtain ⟨ξ,p,hD,hP,hcorr⟩ := H ι J hJ f a hf ha hF hA hlarge
  refine ⟨ξ,p,hD,hP,?_⟩
  let E := EuclideanSpace ℝ ι
  have hPm : Measurable (polynomialValue p) := (BKLMWeightedMidpointApprox.measurable_eval p).comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable
  have hPi : Integrable (fun z : E => ‖polynomialValue p z‖^2) (stdGaussian E) := by
    obtain ⟨c,hc⟩ := hD
    have hh : MemLp (evalR p) 2 (BKLMHermiteTensor.law ι) := by
      rw [funext hc]
      exact memLp_finsetSum _ fun a _ => (BKLMHermiteKernelGram.memLp_φ a).const_mul _
    let e := MeasurableEquiv.toLp 2 (ι → ℝ)
    have mp : MeasurePreserving e (BKLMHermiteTensor.law ι) (stdGaussian E) :=
      ⟨e.measurable,map_pi_eq_stdGaussian⟩
    have hq : MemLp (polynomialValue p) 2 (stdGaussian E) := hh.comp_measurePreserving mp.symm
    exact (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).1 hq
  obtain ⟨hwm,hw2,hw2',hbc⟩ := clipped_alignment hf ha hF hA (phase ξ)
    (polynomialValue p) (continuous_phase ξ).measurable hPm (phase_norm ξ) hPi
    hP hb hR hRb hcorr
  exact perturb hf ha hwm hF hA hw2 hw2' hb hbc

#print axioms finite_seed_update
end BKLMFiniteSeedUpdate
