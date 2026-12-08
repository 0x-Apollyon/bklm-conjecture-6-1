module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

@[expose] public section


open Matrix
noncomputable section
namespace BKLMFlatteningIsometricTransport
variable {a b c d : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d]

theorem dot_isometry [DecidableEq a] (U : Matrix b a ℝ) (hU : Uᵀ*U=1) (x : a → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

theorem adjoint_contract [DecidableEq a] (U : Matrix b a ℝ) (hU : Uᵀ*U=1) (y : b → ℝ) :
    (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ y) ≤ y ⬝ᵥ y := by
  let z := Uᵀ *ᵥ y
  let w := U *ᵥ z
  have hw : w ⬝ᵥ w = z ⬝ᵥ z := dot_isometry U hU z
  have hyw : y ⬝ᵥ w = z ⬝ᵥ z := (Matrix.dotProduct_transpose_mulVec U z y).symm
  have hwy : w ⬝ᵥ y = z ⬝ᵥ z := (dotProduct_comm _ _).trans hyw
  have hn : 0 ≤ (y-w) ⬝ᵥ (y-w) := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hw,hyw,hwy] at hn
  linarith

/-- Transport a flattening through independent column isometries at the
two word blocks without enlarging its actual Euclidean operator bound. -/
theorem operator_transport [DecidableEq a] [DecidableEq c]
    (U : Matrix b a ℝ) (V : Matrix d c ℝ) (A : Matrix a c ℝ)
    (hU : Uᵀ*U=1) (hV : Vᵀ*V=1) (κ : ℝ)
    (hA : ∀ x : c → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ κ^2 * (x ⬝ᵥ x))
    (y : d → ℝ) :
    ((U*A*Vᵀ)*ᵥ y) ⬝ᵥ ((U*A*Vᵀ)*ᵥ y) ≤ κ^2 * (y ⬝ᵥ y) := by
  simp only [← Matrix.mulVec_mulVec, dot_isometry U hU]
  exact (hA (Vᵀ *ᵥ y)).trans
    (mul_le_mul_of_nonneg_left (adjoint_contract V hV y) (sq_nonneg _))

#print axioms operator_transport
end BKLMFlatteningIsometricTransport
