module

public import BKLMFeatureTensorBudget
public import BKLMFeaturePhaseSplit
public import BKLMActualCountablePrimitives

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMFeatureWickSequence
open BKLMFeatureTensorBudget BKLMFiniteSeedUpdate BKLMActualTensorRead
open BKLMActualCountablePrimitives BKLMApproximantParts

variable {ι : ℕ → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

theorem tensor_sequences (D : ℕ) (p : ∀ i, MvPolynomial (ι i) ℂ)
    (hp : ∀ i, degreeWitness D (p i)) (B : ℝ) (hB : ∀ i, energy (p i) ≤ B)
    (R : ℂ →ₗ[ℝ] ℝ) (hR : ∀ z, |R z| ≤ ‖z‖) :
    ∃ A : Fin D → Label ι,
      (∀ k, (A k).1 = k.val) ∧
      ∀ i, ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (ι i)),
        R (polynomialValue (p i) x) = ∑ k, (((A k).2.val i).eval x) := by
  have h (i : ℕ) := role_energy_bound D (p i) (hp i) R hR
  choose A hA hNorm using h
  have hU (k : Fin D) : Uniform (fun i => A i k) := by
    refine ⟨Real.sqrt (max B 0),Real.sqrt_nonneg _,fun i => ?_⟩
    have h := (hNorm i k).trans (hB i)
    have hf : (1 : ℝ) ≤ ((k : ℕ).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k : ℕ)
    have h' : ‖(A i k).val‖ ^ 2 ≤ max B 0 := by
      refine (le_trans ?_ h).trans (le_max_left _ _)
      simpa using mul_le_mul_of_nonneg_right hf (sq_nonneg ‖(A i k).val‖)
    exact Real.le_sqrt_of_sq_le h'
  exact ⟨fun k => ⟨k.val,⟨fun i => A i k,hU k⟩⟩,fun _ => rfl,hA⟩

#print axioms tensor_sequences
end BKLMFeatureWickSequence
