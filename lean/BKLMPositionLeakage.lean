module

public import BKLMTakagiIntertwining

@[expose] public section


open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace BKLMPositionLeakage

variable {J a b : Type*} [Fintype J] [Fintype a] [Fintype b]

def spillSq (D : J → Matrix (a ⊕ b) (a ⊕ b) ℂ) : ℝ :=
  ∑ i : a, ∑ l : b, ∑ j : J, Complex.normSq (D j (Sum.inr l) (Sum.inl i))

/-- Quantitative derivative spill from the exact Takagi intertwining. The
important order of summation places the directional position bound inside
the sum over low Schmidt values, so that only their squared mass, not the
dimension of their span, is charged. -/
theorem leakage (D : J → Matrix (a ⊕ b) (a ⊕ b) ℂ) (L : a ⊕ b → ℝ)
    (δ M : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hL : ∀ l : b, 0 ≤ L (Sum.inr l))
    (hgap : ∀ (i : a) (l : b), δ ≤ L (Sum.inl i) - L (Sum.inr l))
    (hD : ∀ (i : a) (l : b) (j : J),
      (L (Sum.inl i) : ℂ) * D j (Sum.inr l) (Sum.inl i) =
      (L (Sum.inr l) : ℂ) * D j (Sum.inl i) (Sum.inr l))
    (hframe : ∀ (i : a) (l : b),
      (∑ j : J, Complex.normSq (D j (Sum.inr l) (Sum.inl i) +
        star (D j (Sum.inl i) (Sum.inr l)))) ≤ M)
    (hmass : ∑ l : b, (L (Sum.inr l))^2 ≤ 1) :
    δ^2 * spillSq D ≤ (Fintype.card a : ℝ) * M := by
  have hpoint (i : a) (l : b) (j : J) :
      δ^2 * Complex.normSq (D j (Sum.inr l) (Sum.inl i)) ≤
        (L (Sum.inr l))^2 * Complex.normSq
          (D j (Sum.inr l) (Sum.inl i) + star (D j (Sum.inl i) (Sum.inr l))) := by
    have hpos : L (Sum.inr l) < L (Sum.inl i) := by linarith [hgap i l]
    have hi := BKLMTakagiIntertwining.squared_spill hpos (hL l) (hD i l j)
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hδ.le (hgap i l) 2) (Complex.normSq_nonneg _)).trans hi
  have hb (i : a) (l : b) :
      δ^2 * (∑ j : J, Complex.normSq (D j (Sum.inr l) (Sum.inl i))) ≤
        (L (Sum.inr l))^2 * M := by
    calc
      _ ≤ (L (Sum.inr l))^2 * (∑ j : J, Complex.normSq
          (D j (Sum.inr l) (Sum.inl i) + star (D j (Sum.inl i) (Sum.inr l)))) := by
            simp only [Finset.mul_sum]
            exact Finset.sum_le_sum fun j _ => hpoint i l j
      _ ≤ _ := mul_le_mul_of_nonneg_left (hframe i l) (sq_nonneg _)
  have hi (i : a) :
      δ^2 * (∑ l : b, ∑ j : J, Complex.normSq (D j (Sum.inr l) (Sum.inl i))) ≤ M := by
    calc
      _ ≤ ∑ l : b, (L (Sum.inr l))^2 * M := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun l _ => hb i l
      _ ≤ _ := by rw [← Finset.sum_mul]; simpa only [one_mul] using
                  mul_le_mul_of_nonneg_right hmass hM
  unfold spillSq
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : a, M := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp [nsmul_eq_mul]

#print axioms leakage
end BKLMPositionLeakage
