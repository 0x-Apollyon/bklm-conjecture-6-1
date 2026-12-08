module

public import BKLMGradientCenteredEnergy

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMGradientProperFlattening
open BKLMWickPureTensor BKLMWickPureContraction BKLMWickTensorProjection
open BKLMGradientCenteredEnergy BKLMWickProjectionBound
variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype K]
local notation "V" => EuclideanSpace ℝ ι
local notation "Word" => fun p => Fin p → ι

def operatorBound (a r : ℕ) (A : Word (a+r) → ℝ) (κ : ℝ) : Prop :=
  ∀ u : Word r → ℝ,
    ∑ x : Word a, (∑ z : Word r, A (Fin.append x z)*u z)^2 ≤ κ^2 * ∑ z, (u z)^2

omit [DecidableEq ι] in
theorem left_contraction (a b r : ℕ) (A : Word (a+r) → ℝ) (B : Word (b+r) → ℝ)
    (κ : ℝ) (hA : operatorBound a r A κ) :
    (∑ x : Word a, ∑ y : Word b, contraction A B x y ^ 2) ≤ κ^2 * ∑ z, (B z)^2 := by
  rw [Finset.sum_comm, ← append_sum b r (fun z => (B z)^2)]
  exact BKLMFlattening.contraction_sq_le (fun x z => A (Fin.append x z)) (fun z y => B (Fin.append y z)) κ hA

omit [DecidableEq ι] in
theorem right_contraction (a b r : ℕ) (A : Word (a+r) → ℝ) (B : Word (b+r) → ℝ)
    (κ : ℝ) (hB : operatorBound b r B κ) :
    (∑ x : Word a, ∑ y : Word b, contraction A B x y ^ 2) ≤ κ^2 * ∑ z, (A z)^2 := by
  rw [Finset.sum_comm, ← append_sum a r (fun z => (A z)^2)]
  exact BKLMFlattening.contraction_sq_le_right (fun x z => A (Fin.append x z))
    (fun z y => B (Fin.append y z)) κ hB

/-- Bounds the centered gradient dot product in terms of the proper
flattenings, at fixed degrees with no dimension factor. The tensor
norm and flattening hypotheses use exact sizes for each positive band,
so no coercion across different word lengths is hidden. -/
theorem centered_of_proper (p q : ℕ) (c : J → ℝ) (d : K → ℝ) (u : J → V) (v : K → V)
    (κ B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ i a b : ℕ, p=i+a → q=i+b → 0 < a →
      operatorBound a (i+1) (tensor (a+(i+1)) c u) κ)
    (hD : ∀ i a b : ℕ, p=i+a → q=i+b → 0 < b →
      operatorBound b (i+1) (tensor (b+(i+1)) d v) κ)
    (hnA : ∀ i a : ℕ, p=i+a → ∑ z, (tensor (a+(i+1)) c u z)^2 ≤ B)
    (hnD : ∀ i b : ℕ, q=i+b → ∑ z, (tensor (b+(i+1)) d v z)^2 ≤ B) :
    let g := fun x : V => ⟪wickGradient p c u x,wickGradient q d v x⟫
    (∫ x, (g x - (∫ y, g y ∂stdGaussian V))^2 ∂stdGaussian V) ≤
      ((p+q+1 : ℕ) : ℝ) * (boundConstant p q * (κ^2*B)) := by
  apply centered_gradient_energy p q c d u v _ (mul_nonneg (sq_nonneg _) hB)
  intro i a b hp hq hab
  by_cases ha : 0 < a
  · apply (left_contraction a b (i+1) _ _ κ (hA i a b hp hq ha)).trans
    exact mul_le_mul_of_nonneg_left (hnD i b hq) (sq_nonneg _)
  · have hb : 0 < b := by omega
    apply (right_contraction a b (i+1) _ _ κ (hD i a b hp hq hb)).trans
    exact mul_le_mul_of_nonneg_left (hnA i a hp) (sq_nonneg _)

#print axioms centered_of_proper
end BKLMGradientProperFlattening
