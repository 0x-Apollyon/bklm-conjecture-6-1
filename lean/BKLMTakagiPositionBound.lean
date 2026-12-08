module

public import BKLMTakagiKernelVector
public import BKLMPositionSchmidtBound

@[expose] public section


open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace BKLMTakagiPositionBound
open BKLMHermiteTensor BKLMHermiteKernelMatrix BKLMHermiteKernelTrace BKLMTakagiKernelVector
variable {ι σ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype κ] [DecidableEq κ]

/-- Every positive Takagi column of the actual polynomial midpoint kernel
inherits the directional bound on the two-port Gaussian kernel. -/
theorem weighted_vector (a : σ → Multi ι) (ha : Function.Injective a)
    (A : Matrix σ σ ℂ) (U : Matrix σ κ ℂ) (L : κ → ℝ) (hu : Uᴴ * U = 1)
    (hA : A = (U * Matrix.diagonal (fun k => (L k : ℂ))) * Uᵀ)
    (k : κ) (hk : 0 < L k) (m : (ι → ℝ) → ℂ) (hm : AEStronglyMeasurable m (law ι))
    (hi : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => ‖m p.1‖^2 * ‖kernel a A p.1 p.2‖^2)
      ((law ι).prod (law ι))) :
    Integrable (fun x => ‖m x * vector a U k x‖^2) (law ι) ∧
      (L k)^2 * (∫ x, ‖m x * vector a U k x‖^2 ∂law ι) ≤
      ∫ p : (ι → ℝ) × (ι → ℝ), ‖m p.1‖^2 * ‖kernel a A p.1 p.2‖^2 ∂(law ι).prod (law ι) :=
  BKLMPositionSchmidtBound.schmidt_position_bound (law ι)
    (fun p => kernel a A p.1 p.2) (vector a U k) m (L k) hk
    (vector_memLp a U k) hm (vector_normalized a ha U hu k)
    (kernel_section_memLp a A) (fun x => (takagi_vector a ha A U L hu hA k x).symm) hi

#print axioms weighted_vector
end BKLMTakagiPositionBound
