module

public import BKLMWickPureTensor

@[expose] public section


open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickLeading
open BKLMGaussianQuadraticJet BKLMWickJetLeibniz BKLMWickPureTensor

theorem jet_leading (n : ℕ) (x C : ℝ) :
    jet n x C = x^n + ∑ i ∈ Finset.range n,
      ((n.choose (i+1) : ℝ) * iteratedDeriv (i+1) (fun t : ℝ => Real.exp (C*t^2)) 0) *
      x^(n-(i+1)) := by
  rw [jet_eq_sum, Finset.sum_range_succ']
  simp [add_comm]

variable {ι J : Type*} [Fintype ι] [Fintype J]
local notation "V" => EuclideanSpace ℝ ι

/-- The top homogeneous term of a realized Wick tensor is its pairing
with the pure power of the input coordinate vector. -/
theorem wick_leading (n : ℕ) (c : J → ℝ) (u : J → V) (x : V) :
    wick n c u x =
      (∑ w : Fin n → ι, tensor n c u w * power n x w) +
      ∑ j, ∑ i ∈ Finset.range n,
        c j * (((n.choose (i+1) : ℝ) *
          iteratedDeriv (i+1) (fun t : ℝ => Real.exp ((-‖u j‖^2/2)*t^2)) 0) *
          ⟪u j,x⟫^(n-(i+1))) := by
  have he : (∑ w : Fin n → ι, tensor n c u w * power n x w) =
      ∑ j, c j * ⟪u j,x⟫^n := by
    unfold tensor
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [mul_assoc, ← Finset.mul_sum, power_gram]
  unfold wick direction
  simp_rw [jet_leading, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [he]

#print axioms jet_leading
#print axioms wick_leading
end BKLMWickLeading
