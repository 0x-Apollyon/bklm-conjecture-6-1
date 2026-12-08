module

public import BKLMHermiteBoxPadding
public import BKLMTakagiKernelVector

@[expose] public section


open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace BKLMHermiteBoxHead
open BKLMHermiteBoxMomentum BKLMHermiteBoxIntertwining BKLMHermiteBoxPadding
open BKLMHermiteKernelMatrix BKLMTakagiKernelVector

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem head_interior {n : ℕ}
    (A : Matrix (ι → Fin n) (ι → Fin n) ℂ) (U : Matrix (ι → Fin n) κ ℂ)
    (L : κ → ℝ) (hu : Uᴴ * U = 1)
    (hA : A = (U * Matrix.diagonal (fun k => (L k : ℂ))) * Uᵀ)
    (hrow : ∀ a b, (∃ i, n ≤ (a i).val + 1) → A a b = 0)
    (k : κ) (hk : L k ≠ 0) (a : ι → Fin n) (ha : ∃ i, n ≤ (a i).val+1) :
    U a k = 0 := by
  have hUT : Uᵀ * U.map conj = 1 := by
    change Uᵀ * U.map star = 1
    have h := congrArg Matrix.transpose hu
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.conjTranspose_transpose] using h
  have hM : A * U.map conj = U * Matrix.diagonal (fun k => (L k : ℂ)) := by
    rw [hA, Matrix.mul_assoc, hUT, Matrix.mul_one]
  have h0 : U a k * (L k : ℂ) = 0 := by
    have hz : (A * U.map conj) a k = 0 := by
      simp [Matrix.mul_apply, hrow a _ ha]
    rw [hM, Matrix.mul_diagonal] at hz
    exact hz
  exact (mul_eq_zero.mp h0).resolve_right (by exact_mod_cast hk)

omit [Fintype κ] [DecidableEq κ] in
theorem head_position {n : ℕ} (U : Matrix (ι → Fin n) κ ℂ)
    (k : κ) (hU : ∀ a, (∃ j, n ≤ (a j).val + 1) → U a k = 0)
    (i : ι) (x : ι → ℝ) :
    vector (modes n) (pos n i * U) k x =
      (x i : ℂ) * vector (modes n) U k x := by
  unfold vector
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : (a i).val + 1 < n
  · have h := position_action n a i x ha
    simp_rw [evalBox_eq] at h
    change (∑ b, pos n i b a * φ (modes n b) x) = (x i : ℂ) * φ (modes n a) x at h
    calc
      _ = U a k * (∑ b, pos n i b a * φ (modes n b) x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by rw [h]; ring
  · simp [hU a ⟨i, Nat.le_of_not_gt ha⟩]

#print axioms head_interior
#print axioms head_position
end BKLMHermiteBoxHead
