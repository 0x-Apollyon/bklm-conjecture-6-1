module

public import BKLMWickProbeMean
public import BKLMFiniteSteinError

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMWickJointCenteredError
open BKLMWickProbeMean BKLMWickTensorProjection BKLMGradientProperL1
variable {I K : Type*} [Fintype K] (δ : I → Type*) [∀ i, Fintype (δ i)]
variable [∀ i, DecidableEq (δ i)] (A : I → K → Type*) [∀ i j, Fintype (A i j)]
local notation "V" => fun i => EuclideanSpace ℝ (δ i)
local notation "γ" => fun i => stdGaussian (V i)

theorem joint_error (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i)
    (θ : K → ℝ) {F : Filter I}
    (h : ∀ j k,
      let g := fun i (x : V i) => ⟪wickGradient (p j) (c i j) (u i j) x,
        wickGradient (p k) (c i k) (u i k) x⟫
      Tendsto (fun i => ∫ x, ‖g i x - (∫ y, g i y ∂γ i)‖ ∂γ i) F (𝓝 0)) :
    Tendsto
      (fun i => ∫ x, ‖steinFactor p (c i) (u i) θ x -
        (∫ y, (probe p (c i) (u i) θ y)^2 ∂γ i)‖ ∂γ i) F (𝓝 0) := by
  let weight (p₀ : K × K) := θ p₀.1 * θ p₀.2 / ((p p₀.1+1 : ℕ) : ℝ)
  let g := fun i (j : K × K) (x : V i) =>
    ⟪wickGradient (p j.1) (c i j.1) (u i j.1) x,wickGradient (p j.2) (c i j.2) (u i j.2) x⟫
  have hg (i : I) (j : K × K) : Integrable (g i j) (γ i) :=
    (gradient_memLp _ _ _ _ _ _).integrable (by norm_num)
  have he (i : I) (x : V i) : (∑ j, weight j * g i j x) = steinFactor p (c i) (u i) θ x := by
    rw [Fintype.sum_prod_type]
    rfl
  have ht := BKLMFiniteSteinError.sum_limit γ weight g hg (fun i => inferInstance)
    (fun j => h j.1 j.2)
  simp_rw [he, mean_eq_second] at ht
  exact ht

#print axioms joint_error
end BKLMWickJointCenteredError
