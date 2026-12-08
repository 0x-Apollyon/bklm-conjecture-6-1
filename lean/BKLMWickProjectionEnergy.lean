module

public import BKLMWickProjectionBound

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickProjectionEnergy
open BKLMWickPureTensor BKLMWickPureContraction BKLMWickContractionLinearity
open BKLMWickTensorProjection BKLMWickProjectionBound

theorem energy_of_pairing (E T P M F S : ℝ)
    (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hE : E = F*T) (hP : E = S*P) (hC : P^2 ≤ M*T) :
    F*E ≤ S^2*M := by
  by_cases h0 : T = 0
  · simp [hE,h0,mul_nonneg (sq_nonneg _) hM]
  · have ht : 0 < T := lt_of_le_of_ne hT (Ne.symm h0)
    apply (mul_le_mul_iff_right₀ ht).mp
    calc
      T * (F * E) = E^2 := by rw [hE]; ring
      _ = S^2 * P^2 := by rw [hP, mul_pow]
      _ ≤ S^2 * (M*T) := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
      _ = T * (S^2*M) := by ring

variable {ι J K L : Type*} [Fintype ι] [Fintype J] [Fintype K] [Fintype L]
local notation "V" => EuclideanSpace ℝ ι
local notation "Word" => fun p => Fin p → ι
local notation "γ" => stdGaussian V

def gradeFactor (i a b : ℕ) : ℝ :=
  (((i+a+1).factorial : ℝ) * ((i+b+1).factorial : ℝ) * ((a+b).factorial : ℝ)) /
    ((i.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ))

/-- The finite error estimate once the selected grade has been identified
by orthogonal projection. All Gaussian quantities here are actual
integrals; the only dimension parameter is in the tensors supplied. -/
theorem projection_energy (i a b : ℕ)
    (c : J → ℝ) (d : K → ℝ) (e : L → ℝ)
    (u : J → V) (v : K → V) (w : L → V) (M : ℝ) (hM : 0 ≤ M)
    (hproj :
      (∫ x, (wick (a+b) e w x)^2 ∂γ) =
      ∫ x, ⟪wickGradient (i+a) c u x,wickGradient (i+b) d v x⟫ *
        wick (a+b) e w x ∂γ)
    (hbound :
      (∑ x : Word a, ∑ y : Word b,
        contraction (tensor (a+(i+1)) c u) (tensor (b+(i+1)) d v) x y ^ 2) ≤ M) :
    ((a+b).factorial : ℝ)*(∫ x, (wick (a+b) e w x)^2 ∂γ) ≤
      (gradeFactor i a b)^2*M := by
  let C := tensor (a+b) e w
  let T : ℝ := ∑ z, (C z)^2
  let P := pairing (contraction (tensor (a+(i+1)) c u) (tensor (b+(i+1)) d v)) C
  apply energy_of_pairing _ T P M _ _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM
  · simp only [pow_two, wick_gram, T, C]
  · rw [hproj, integral_gradient_contraction, gradeFactor]
  · exact (pairing_sq _ C).trans (mul_le_mul_of_nonneg_right hbound (Finset.sum_nonneg fun _ _ => sq_nonneg _))

#print axioms energy_of_pairing
#print axioms projection_energy
end BKLMWickProjectionEnergy
