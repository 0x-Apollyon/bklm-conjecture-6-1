module

public import BKLMGradientProperFlattening

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMGradientProperLimit
open BKLMWickPureTensor BKLMWickTensorProjection BKLMGradientProperFlattening
open BKLMGradientCenteredEnergy

variable {I : Type*} (δ : I → Type*) [∀ j, Fintype (δ j)] [∀ j, DecidableEq (δ j)]
variable (S T : I → Type*) [∀ j, Fintype (S j)] [∀ j, Fintype (T j)]
local notation "V" => fun j => EuclideanSpace ℝ (δ j)

/-- For a sequence of actual Wick pairs on shared Gaussian seeds whose
dimension can vary, uniformly bounded squared tensor norm and vanishing
proper flattening budgets force the centered gradient dot products to
converge in squared L². -/
theorem proper_gradient_limit
    (p q : ℕ) (c : ∀ j, S j → ℝ) (d : ∀ j, T j → ℝ)
    (u : ∀ j, S j → V j) (v : ∀ j, T j → V j)
    (κ : I → ℝ) {F : Filter I} (hκ : Tendsto κ F (𝓝 0))
    (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ j i a b, p=i+a → q=i+b → 0 < a →
      operatorBound a (i+1) (tensor (a+(i+1)) (c j) (u j)) (κ j))
    (hD : ∀ j i a b, p=i+a → q=i+b → 0 < b →
      operatorBound b (i+1) (tensor (b+(i+1)) (d j) (v j)) (κ j))
    (hnA : ∀ j i a, p=i+a → ∑ z, (tensor (a+(i+1)) (c j) (u j) z)^2 ≤ B)
    (hnD : ∀ j i b, q=i+b → ∑ z, (tensor (b+(i+1)) (d j) (v j) z)^2 ≤ B) :
    let g := fun j (x : V j) => ⟪wickGradient p (c j) (u j) x,wickGradient q (d j) (v j) x⟫
    Tendsto (fun j => ∫ x, (g j x - (∫ y, g j y ∂stdGaussian (V j)))^2 ∂stdGaussian (V j))
      F (𝓝 0) := by
  dsimp only
  have htop : Tendsto (fun j => ((p+q+1 : ℕ) : ℝ) * (boundConstant p q * ((κ j)^2*B))) F (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.mul ((hκ.pow 2).mul tendsto_const_nhds))
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun j => centered_of_proper p q (c j) (d j) (u j) (v j) (κ j) B hB
      (hA j) (hD j) (hnA j) (hnD j)) htop

#print axioms proper_gradient_limit
end BKLMGradientProperLimit
