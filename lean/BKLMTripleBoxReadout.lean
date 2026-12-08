module

public import BKLMGaussianSmoothing
public import BKLMRolePolynomialPhase

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMTripleBoxReadout

open BKLMGaussianSmoothing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]

local notation "γ" => stdGaussian E
local notation "q" => Real.sqrt (1/2 : ℝ)
local notation "Ω" => Seeds E
local notation "G" => BKLMGaussianSmoothing.law E

def targetPair (J : E ≃ₗᵢ[ℝ] E) : Ω →L[ℝ] E × E :=
  let B := J.toContinuousLinearEquiv.toContinuousLinearMap
  (q • (row 1 0 0 0 + B.comp (row 0 1 0 0))).prod
    (q • (B.comp (row 1 0 0 0) + row 0 1 0 0))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E] in
theorem targetPair_apply (J : E ≃ₗᵢ[ℝ] E) (p : Ω) :
    targetPair J p = (q • (p.1+J p.2.1),q • (J p.1+p.2.1)) := by
  unfold targetPair
  simp [row_apply]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E] in
theorem inner_sum_cyclic (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x : E, x+J x+J.symm x=0) (u v : E) :
    ⟪u, J.symm v⟫ + ⟪J.symm u,v⟫ = -⟪u,v⟫ := by
  have h₁ : ⟪J.symm u,v⟫ = ⟪u,J v⟫ := by simpa using J.inner_map_map (J.symm u) v |>.symm
  rw [h₁,← inner_add_right]
  have h₂ : J.symm v+J v = -v := by
    have h := hJ v
    calc
      _ = v+J v+J.symm v-v := by abel
      _ = _ := by rw [h,zero_sub]
  rw [h₂,inner_neg_right]

theorem target_probe (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x : E, x+J x+J.symm x=0) (L : StrongDual ℝ (E × E)) :
    charFunDual ((G).map (targetPair J)) L =
    let u := (InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E E))
    let v := (InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inr ℝ E E))
    Complex.exp (-((‖u‖^2 + ‖v‖^2 - ⟪u,v⟫) / 2 : ℝ)) := by
  rw [charFunDual_map]
  unfold BKLMGaussianSmoothing.law
  simp_rw [charFunDual_prod, charFunDual_stdGaussian, ← Complex.exp_add]
  let i := ContinuousLinearMap.inl ℝ E E
  let j := ContinuousLinearMap.inr ℝ E E
  let u := (InnerProductSpace.toDual ℝ E).symm (L.comp i)
  let v := (InnerProductSpace.toDual ℝ E).symm (L.comp j)
  have hu : L.comp i = innerSL ℝ u := by
    ext x
    exact (InnerProductSpace.toDual_symm_apply (x := x) (y := L.comp i)).symm
  have hv : L.comp j = innerSL ℝ v := by
    ext x
    exact (InnerProductSpace.toDual_symm_apply (x := x) (y := L.comp j)).symm
  have split (z : E × E) : L z = ⟪u,z.1⟫ + ⟪v,z.2⟫ := by
    have t := L.comp_inl_add_comp_inr z
    change (L.comp i) z.1 + (L.comp j) z.2 = L z at t
    rw [← t, hu, hv]
    rfl
  have inner_flip (a b : E) : ⟪a,J b⟫ = ⟪J.symm a,b⟫ := by
    simpa using (J.inner_map_map (J.symm a) b)
  let T := L.comp (targetPair J)
  let j1 := ContinuousLinearMap.inl ℝ E (E × E × E)
  let j234 := ContinuousLinearMap.inr ℝ E (E × E × E)
  let j2 := ContinuousLinearMap.inl ℝ E (E × E)
  let j34 := ContinuousLinearMap.inr ℝ E (E × E)
  have e1 : T.comp j1 = innerSL ℝ (q • (u + J.symm v)) := by
    ext x
    change L (targetPair J (x,0)) = _
    rw [targetPair_apply,split]
    simp [inner_flip,real_inner_smul_right]
  have e2 : (T.comp j234).comp j2 = innerSL ℝ (q • (J.symm u + v)) := by
    ext x
    change L (targetPair J (0,x,0,0)) = _
    rw [targetPair_apply,split]
    simp [inner_flip,real_inner_smul_right]
  have e3 : ((T.comp j234).comp j34).comp i = 0 := by
    ext x
    change L (targetPair J (0,0,x,0)) = 0
    simp [targetPair_apply,split]
  have e4 : ((T.comp j234).comp j34).comp j = 0 := by
    ext x
    change L (targetPair J (0,0,0,x)) = 0
    simp [targetPair_apply,split]
  change Complex.exp (-(((‖T.comp j1‖ : ℝ)) : ℂ)^2 / 2 +
    (-(((‖(T.comp j234).comp j2‖ : ℝ)) : ℂ)^2 / 2 +
    (-(((‖((T.comp j234).comp j34).comp i‖ : ℝ)) : ℂ)^2 / 2 +
    -(((‖((T.comp j234).comp j34).comp j‖ : ℝ)) : ℂ)^2 / 2))) = _
  rw [e1,e2,e3,e4]
  simp only [innerSL_apply_norm,norm_zero,Complex.ofReal_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    neg_zero,zero_div,add_zero]
  have hq : q*q = 1/2 := by rw [← pow_two, Real.sq_sqrt (by norm_num)]
  have hh : ‖q • (u+J.symm v)‖^2 + ‖q • (J.symm u+v)‖^2 =
      ‖u‖^2+‖v‖^2-⟪u,v⟫ := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map]
    simp only [← real_inner_comm (J.symm v) u, ← real_inner_comm v (J.symm u)]
    have h := inner_sum_cyclic J hJ u v
    calc
      _ = (q*q) * (2*(⟪u,u⟫+⟪v,v⟫)+2*(⟪u,J.symm v⟫+⟪J.symm u,v⟫)) := by ring
      _ = _ := by rw [hq,h]; ring
  congr 1
  norm_cast
  linarith

theorem targetPair_law (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x : E, x+J x+J.symm x=0) :
    (G).map (targetPair J) = (G).map (mix q q 0 0 (-q) 0 q 0) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [target_probe J hJ,char_mix]
  have hs : q^2 = (1/2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs' : q * -q = -(1/2 : ℝ) := by nlinarith
  simp only [hs',mul_zero,zero_mul,add_zero,neg_sq,hs,zero_pow (by decide : (2:ℕ) ≠ 0)]
  congr 1
  norm_cast
  ring

#print axioms targetPair_law
end BKLMTripleBoxReadout
