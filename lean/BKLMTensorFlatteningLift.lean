module

public import BKLMTensorPowerIsometry
public import BKLMFlatteningIsometricTransport
public import BKLMGradientProperFlattening

@[expose] public section


open Matrix
noncomputable section
namespace BKLMTensorFlatteningLift
open BKLMTensorPowerIsometry BKLMFlatteningIsometricTransport
open BKLMWickPureTensor BKLMWickPureContraction BKLMGradientProperFlattening
variable {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]
local notation "W" => fun n ι => Fin n → ι

def pure (n : ℕ) (u : ι → ℝ) (x : W n ι) : ℝ := ∏ i, u (x i)

def flat (a r : ℕ) (c : J → ℝ) (u : J → ι → ℝ) : Matrix (W a ι) (W r ι) ℝ :=
  ∑ j, c j • vecMulVec (pure a (u j)) (pure r (u j))

omit [Fintype ι] in
theorem flat_apply (a r : ℕ) (c : J → ℝ) (u : J → ι → ℝ) (x : W a ι) (y : W r ι) :
    flat a r c u x y = tensor (a+r) c (fun j => WithLp.toLp 2 (u j)) (Fin.append x y) := by
  simp only [flat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, tensor,
    pure, power]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

omit [Fintype κ] in
theorem flat_lift (a r : ℕ) (U : Matrix κ ι ℝ) (c : J → ℝ) (u : J → ι → ℝ) :
    flat a r c (fun j => U *ᵥ u j) =
      tensorMatrix a U * flat a r c u * (tensorMatrix r U)ᵀ := by
  have hp (m : ℕ) (v : ι → ℝ) :
      tensorMatrix m U *ᵥ pure m v = pure m (U *ᵥ v) :=
    funext (apply_pure m U v)
  simp_rw [flat, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, hp]

/-- Concrete proper-flattening bound is unchanged by a rectangular
column-isometric change of ambient Gaussian coordinates. -/
theorem flatten_preserved [DecidableEq ι] (a r : ℕ) (U : Matrix κ ι ℝ) (hU : Uᵀ*U=1)
    (c : J → ℝ) (u : J → ι → ℝ) (s : ℝ)
    (h : operatorBound a r (tensor (a+r) c (fun j => WithLp.toLp 2 (u j))) s) :
    operatorBound a r (tensor (a+r) c (fun j => WithLp.toLp 2 (U *ᵥ u j))) s := by
  have hL : ∀ x : (W r ι) → ℝ, (flat a r c u *ᵥ x) ⬝ᵥ (flat a r c u *ᵥ x) ≤ s^2*(x ⬝ᵥ x) := by
    intro x
    simpa only [dotProduct, Matrix.mulVec, flat_apply, pow_two] using h x
  intro y
  have hR := operator_transport (tensorMatrix a U) (tensorMatrix r U) (flat a r c u)
    (isometry a U hU) (isometry r U hU) s hL y
  rw [← flat_lift] at hR
  simpa only [dotProduct, Matrix.mulVec, flat_apply, pow_two] using hR

#print axioms flat_lift
#print axioms flatten_preserved
end BKLMTensorFlatteningLift
