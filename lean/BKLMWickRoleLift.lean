module

public import BKLMRolePolynomialPhase
public import BKLMWickJetLeibniz

@[expose] public section


open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickRoleLift
open BKLMRolePolynomialPhase BKLMWickJetLeibniz
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "W" => WithLp 2 (E × E)

def liftPlain (Q : E ≃ₗᵢ[ℝ] E) (u : E) : W :=
  WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • u, (Real.sqrt 2)⁻¹ • Q.symm u)

theorem scale_sq : ((Real.sqrt 2)⁻¹)^2 = (1/2 : ℝ) := by
  rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem inner_lifts (Q R : E ≃ₗᵢ[ℝ] E) (u v : E) :
    ⟪liftPlain Q u,liftPlain R v⟫ = (⟪u,v⟫+⟪Q.symm u,R.symm v⟫)/2 := by
  rw [WithLp.prod_inner_apply]
  simp only [liftPlain,WithLp.ofLp_toLp,real_inner_smul_left,real_inner_smul_right]
  set s := (Real.sqrt 2)⁻¹
  calc
    _ = s^2*(⟪u,v⟫+⟪Q.symm u,R.symm v⟫) := by ring
    _ = _ := by rw [scale_sq]; ring

theorem inner_readout (Q : E ≃ₗᵢ[ℝ] E) (u : E) (x : W) :
    ⟪liftPlain Q u,x⟫ = ⟪u,roleMap Q x⟫ := by
  rw [WithLp.prod_inner_apply,roleMap_apply]
  simp only [liftPlain,WithLp.ofLp_toLp,real_inner_smul_left,real_inner_smul_right,inner_add_right]
  rw [show ⟪Q.symm u,x.ofLp.2⟫ = ⟪u,Q x.ofLp.2⟫ by rw [← Q.inner_map_map,Q.apply_symm_apply]]
  change _ = (Real.sqrt 2)⁻¹ * (⟪u, x.ofLp.1⟫ + ⟪u, Q x.ofLp.2⟫)
  ring

theorem norm_lift (Q : E ≃ₗᵢ[ℝ] E) (u : E) : ‖liftPlain Q u‖ = ‖u‖ := by
  have h : ‖liftPlain Q u‖^2 = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_lifts,Q.symm.inner_map_map]
    simp
  nlinarith [norm_nonneg u,norm_nonneg (liftPlain Q u)]

def roleLift (Q : E ≃ₗᵢ[ℝ] E) : E →ₗᵢ[ℝ] W where
  toLinearMap :=
    { toFun := liftPlain Q
      map_add' := by
        intro x y
        apply WithLp.ofLp_injective 2
        simp [liftPlain, smul_add, WithLp.ofLp_add]
      map_smul' := by
        intro c x
        apply WithLp.ofLp_injective 2
        simp [liftPlain,smul_smul, mul_comm] }
  norm_map' := norm_lift Q

/-- The genuine Wick observation of a role is the same function of the
common two-seed vector, using a norm-preserving lift of its direction. -/
theorem direction_role (Q : E ≃ₗᵢ[ℝ] E) (n : ℕ) (u : E) (x : W) :
    direction n (roleLift Q u) x = direction n u (roleMap Q x) := by
  unfold direction
  change BKLMGaussianQuadraticJet.jet n ⟪liftPlain Q u,x⟫ (-‖liftPlain Q u‖^2/2) = _
  rw [inner_readout,norm_lift]

#print axioms roleLift
#print axioms inner_lifts
#print axioms direction_role
end BKLMWickRoleLift
