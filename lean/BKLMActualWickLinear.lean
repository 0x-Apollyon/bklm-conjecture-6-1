module

public import BKLMActualTensorRead

@[expose] public section


open MeasureTheory ProbabilityTheory
noncomputable section
namespace BKLMActualWickLinear
open BKLMActualTensorRead BKLMWickPureTensor BKLMWickTensorRealization BKLMSymmetricSplitWitness
variable {ι J : Type*} [Fintype ι] [Fintype J]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

theorem eval_ae_sum {k : ℕ} (A : ST (ι := ι) k) (B : J → ST (ι := ι) k) (t : J → ℝ)
    (hA : A.val = ∑ j, t j • (B j).val) :
    ∀ᵐ x ∂γ, A.eval x = ∑ j, t j * (B j).eval x := by
  let c : (Σ j : J, (B j).support) → ℝ := fun x => t x.1 * (B x.1).coeff x.2
  let u : (Σ j : J, (B j).support) → V := fun x => (B x.1).basis x.2
  have he : tensor k c u = A.val.ofLp := by
    rw [hA]
    funext w
    simp only [tensor, Fintype.sum_sigma, c, u, mul_assoc, ← Finset.mul_sum,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change t j * tensor k (B j).coeff (B j).basis w = _
    rw [(B j).tensor_eq]
  have h := wick_ae_eq_of_tensor_eq k A.coeff c A.basis u (by rw [A.tensor_eq, he])
  filter_upwards [h] with x hx
  dsimp [ST.eval] at *
  rw [hx]
  simp only [wick, Fintype.sum_sigma, c, u, mul_assoc, ← Finset.mul_sum]

#print axioms eval_ae_sum
end BKLMActualWickLinear
