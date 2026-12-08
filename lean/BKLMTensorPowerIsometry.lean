module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section


open Matrix
noncomputable section
namespace BKLMTensorPowerIsometry
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def tensorMatrix (n : ℕ) (U : Matrix κ ι ℝ) : Matrix (Fin n → κ) (Fin n → ι) ℝ :=
  fun x y => ∏ i, U (x i) (y i)

omit [Fintype ι] in
theorem gram (n : ℕ) (U : Matrix κ ι ℝ) (y z : Fin n → ι) :
    ((tensorMatrix n U)ᵀ * tensorMatrix n U) y z = ∏ i, (Uᵀ*U) (y i) (z i) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, tensorMatrix, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => U k (y i) * U k (z i))).symm

omit [Fintype ι] in
/-- Word-coordinate tensor powers preserve rectangular column isometry,
including a zero-length split. -/
theorem isometry [DecidableEq ι] (n : ℕ) (U : Matrix κ ι ℝ) (hU : Uᵀ*U=1) :
    (tensorMatrix n U)ᵀ * tensorMatrix n U = 1 := by
  ext y z
  rw [gram,hU]
  by_cases h : y=z
  · subst z
    simp
  · rw [Matrix.one_apply_ne h]
    have hh : ∃ i, y i ≠ z i := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := hh
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.one_apply_ne hi

omit [Fintype κ] in
theorem apply_pure (n : ℕ) (U : Matrix κ ι ℝ) (u : ι → ℝ) (x : Fin n → κ) :
    (tensorMatrix n U *ᵥ (fun y => ∏ i, u (y i))) x =
      ∏ i, (U *ᵥ u) (x i) := by
  simp only [Matrix.mulVec, dotProduct, tensorMatrix, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => U (x i) j * u j)).symm

#print axioms isometry
#print axioms apply_pure
end BKLMTensorPowerIsometry
