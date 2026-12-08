module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open scoped BigOperators

namespace BKLMFlattening
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Regard the contracted slots as column coordinates. A flattening
operator bound on the first tensor controls the Frobenius norm of the
contraction against the second tensor, without a dimension factor. -/
theorem contraction_sq_le (A : α → β → ℝ) (B : β → γ → ℝ) (K : ℝ)
    (hA : ∀ u : β → ℝ, ∑ a : α, (∑ b : β, A a b * u b)^2 ≤ K^2 * ∑ b : β, (u b)^2) :
    ∑ c : γ, ∑ a : α, (∑ b : β, A a b * B b c)^2 ≤
      K^2 * ∑ c : γ, ∑ b : β, (B b c)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => hA (fun b => B b c)

theorem contraction_sq_le_right (A : α → β → ℝ) (B : β → γ → ℝ) (K : ℝ)
    (hB : ∀ u : β → ℝ, ∑ c : γ, (∑ b : β, B b c * u b)^2 ≤ K^2 * ∑ b : β, (u b)^2) :
    ∑ c : γ, ∑ a : α, (∑ b : β, A a b * B b c)^2 ≤
      K^2 * ∑ a : α, ∑ b : β, (A a b)^2 := by
  rw [Finset.sum_comm]
  simpa only [mul_comm (A _ _)] using
    contraction_sq_le (fun c b => B b c) (fun b a => A a b) K hB

#print axioms contraction_sq_le
#print axioms contraction_sq_le_right
end BKLMFlattening
