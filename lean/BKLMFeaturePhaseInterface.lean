module

public import BKLMCharacteristicObservable
public import BKLMOriginalPhaseCylinderModel

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMFeaturePhaseInterface
open BKLMActualFeatureClass BKLMFiniteSeedUpdate BKLMSelectedCompactLaw
open BKLMModulatedHermiteDerivative BKLMHermiteKernelMatrix BKLMRolePolynomialPhase BKLMTwoPhase

variable {ι : Type*} [Fintype ι]

def negativeFrequency (ξ : ι → ℝ) : Euc ι := WithLp.toLp 2 (fun k => -ξ k)

theorem phase_as_exp (ξ : ι → ℝ) (x : Euc ι) :
    phasePoint ξ x = Circle.exp ⟪negativeFrequency ξ, x⟫ := by
  apply Subtype.ext
  change phase ξ x = ↑(Circle.exp _)
  rw [phase,BKLMModulatedHermiteDerivative.moment,linear_apply]
  change _ = Complex.exp _
  congr 1
  simp [negativeFrequency,PiLp.inner_apply,Complex.ofReal_sum,Finset.mul_sum,
    mul_comm,mul_assoc]

theorem actual_role_phase (ξ : ι → ℝ) (Q : Euc ι ≃ₗᵢ[ℝ] Euc ι)
    (p : WithLp 2 (Euc ι × Euc ι)) :
    phasePoint ξ (roleMap Q p) = rolePhase Q p (negativeFrequency ξ) := by
  rw [phase_as_exp]
  rfl

theorem inverse_square (J : Euc ι ≃ₗᵢ[ℝ] Euc ι) (h : ∀ x, x+J x+J.symm x=0)
    (x : Euc ι) : J.symm (J.symm x) = J x := by
  have e := h (J.symm x)
  rw [J.apply_symm_apply] at e
  have q := h x
  apply add_left_cancel (a := x + J.symm x)
  calc
    _ = J.symm x + x + J.symm (J.symm x) := by abel
    _ = 0 := e
    _ = x + J x + J.symm x := q.symm
    _ = _ := by abel

theorem feature_energy_eq (p : MvPolynomial ι ℂ) :
    energy p = ∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) p‖^2
      ∂BKLMHermiteTensor.law ι := by
  let e := MeasurableEquiv.toLp 2 (ι → ℝ)
  have mp : MeasurePreserving e (BKLMHermiteTensor.law ι) (stdGaussian (Euc ι)) :=
    ⟨e.measurable,map_pi_eq_stdGaussian⟩
  have h := mp.integral_comp' (fun z : Euc ι => ‖polynomialValue p z‖^2)
  exact h.symm

#print axioms actual_role_phase
#print axioms inverse_square
#print axioms feature_energy_eq
end BKLMFeaturePhaseInterface
