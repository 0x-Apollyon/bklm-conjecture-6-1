module

public import BKLMModulatedHermiteEnergy
public import BKLMPaddedHeadMomentum

@[expose] public section


open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix
noncomputable section
namespace BKLMActualHeadObservable

open BKLMModulatedHermiteDerivative BKLMModulatedHermiteEnergy BKLMHermitianCommonVector
open BKLMHermitianRecurse BKLMTakagiHeadCompression BKLMHeadDerivativeBudget

variable {ι a b : Type*} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] {n : ℕ}
local notation "K" => (ι → Fin n)
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

def coefficients (U : Matrix K K ℂ) (e : a ⊕ b ≃ K) (v : a → ℂ) : K → ℂ :=
  U *ᵥ (onHead v ∘ e.symm)

theorem vecSq_reindex {s t : Type*} [Fintype s] [Fintype t] (e : s ≃ t) (v : s → ℂ) :
    vecSq (v ∘ e.symm) = vecSq v := by
  exact e.symm.sum_comp (fun i => Complex.normSq (v i))

theorem vecSq_coefficients (U : unitary (Matrix K K ℂ)) (e : a ⊕ b ≃ K) (v : a → ℂ) :
    vecSq (coefficients (↑U) e v) = vecSq v := by
  rw [coefficients, vecSq_unitary U, vecSq_reindex, vecSq_head]

theorem changed_mulVec (U D : Matrix K K ℂ) (e : a ⊕ b ≃ K) (w : a ⊕ b → ℂ) :
    (changed U D e *ᵥ w) ∘ e.symm = (Uᴴ * D * U) *ᵥ (w ∘ e.symm) := by
  ext x
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, changed, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  simpa only [Equiv.apply_symm_apply] using
    (e.symm.sum_comp (fun i => (Uᴴ * D * U) x (e i) * w i)).symm

theorem shifted_coefficients (U : unitary (Matrix K K ℂ)) (e : a ⊕ b ≃ K) (v : a → ℂ)
    (ξ : ι → ℝ) (j : ι) :
    BKLMModulatedHermiteDerivative.shifted ξ (coefficients (↑U) e v) j =
      (↑U : Matrix K K ℂ) *ᵥ
        (BKLMHeadDerivativeBudget.shifted (changed (↑U) (BKLMHermiteBoxMomentum.deriv n j) e) (ξ j) v ∘ e.symm) := by
  let T : Matrix K K ℂ := ↑U
  let D := BKLMHermiteBoxMomentum.deriv n j
  let w := onHead (b := b) v
  have hU : T * Tᴴ = 1 := Unitary.coe_mul_star_self U
  have hcompose : ((changed T D e *ᵥ w - ((ξ j : ℂ) * Complex.I) • w) ∘ e.symm) =
      ((changed T D e *ᵥ w) ∘ e.symm) - ((ξ j : ℂ) * Complex.I) • (w ∘ e.symm) := rfl
  change D *ᵥ (T *ᵥ (w ∘ e.symm)) - ((ξ j : ℂ) * Complex.I) • (T *ᵥ (w ∘ e.symm)) =
      T *ᵥ ((changed T D e *ᵥ w - ((ξ j : ℂ) * Complex.I) • w) ∘ e.symm)
  rw [hcompose, changed_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hmat : T * (Tᴴ * D * T) = D * T := by
    rw [← mul_assoc, ← mul_assoc, hU, one_mul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]

theorem actual_head_mehler (U : unitary (Matrix K K ℂ)) (e : a ⊕ b ≃ K) (v : a → ℂ)
    (ξ : ι → ℝ) (θ : ℝ) (hθ : 0 < θ) :
    let h := observable ξ (coefficients (↑U) e v)
    (∫ x, ‖h x‖^2 ∂γ) = vecSq v ∧
    (∫ x, ‖(∫ y, h (BKLMGaussianPath.path x y θ) ∂γ) - h x‖^2 ∂γ) ≤
      θ^2 * (∑ j, vecSq (BKLMHeadDerivativeBudget.shifted
        (changed (↑U) (BKLMHermiteBoxMomentum.deriv n j) e) (ξ j) v)) := by
  dsimp only
  constructor
  · rw [observable_mass, vecSq_coefficients]
  · have h := actual_mehler_difference θ hθ ξ (coefficients (↑U) e v)
    simpa only [shifted_coefficients, vecSq_unitary U, vecSq_reindex] using h

#print axioms shifted_coefficients
#print axioms actual_head_mehler
end BKLMActualHeadObservable
