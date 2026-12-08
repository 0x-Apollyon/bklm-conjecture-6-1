module

public import BKLMGaussianCenter

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace BKLMGaussianSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

abbrev Seeds (E : Type*) := E × E × E × E

noncomputable def law (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] : Measure (Seeds E) :=
  let γ := stdGaussian E
  γ.prod (γ.prod (γ.prod γ))

instance : IsProbabilityMeasure (law E) := by
  unfold law
  infer_instance

section Linear
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

noncomputable def row (a b c d : ℝ) : Seeds E →L[ℝ] E :=
  let p := ContinuousLinearMap.fst ℝ E (E × E × E)
  let q := ContinuousLinearMap.snd ℝ E (E × E × E)
  let r := ContinuousLinearMap.fst ℝ E (E × E)
  let s := ContinuousLinearMap.snd ℝ E (E × E)
  let t := ContinuousLinearMap.fst ℝ E E
  let u := ContinuousLinearMap.snd ℝ E E
  a • p + b • r.comp q + c • (t.comp s).comp q + d • (u.comp s).comp q

theorem row_apply (a b c d : ℝ) (z : Seeds E) :
    row a b c d z = a • z.1 + b • z.2.1 + c • z.2.2.1 + d • z.2.2.2 := rfl

noncomputable def mix (a b c d e f g h : ℝ) : Seeds E →L[ℝ] E × E :=
  (row a b c d).prod (row e f g h)

theorem mix_apply (a b c d e f g h : ℝ) (z : Seeds E) :
    mix a b c d e f g h z =
      (a • z.1 + b • z.2.1 + c • z.2.2.1 + d • z.2.2.2,
       e • z.1 + f • z.2.1 + g • z.2.2.1 + h • z.2.2.2) := rfl

theorem norm_sq_mix (u v : E) (a b c d e f g h : ℝ) :
    ‖a • u + e • v‖^2 + (‖b • u + f • v‖^2 +
      (‖c • u + g • v‖^2 + ‖d • u + h • v‖^2)) =
      (a^2+b^2+c^2+d^2)*‖u‖^2 + (e^2+f^2+g^2+h^2)*‖v‖^2 +
        2*(a*e+b*f+c*g+d*h)*⟪u,v⟫ := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v u]
  ring
end Linear

theorem char_mix (a b c d e f g h : ℝ) (L : StrongDual ℝ (E × E)) :
    charFunDual ((law E).map (mix a b c d e f g h)) L =
    let u := (InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E E))
    let v := (InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inr ℝ E E))
    Complex.exp (-(((a^2+b^2+c^2+d^2)*‖u‖^2 + (e^2+f^2+g^2+h^2)*‖v‖^2 +
      2*(a*e+b*f+c*g+d*h)*⟪u,v⟫) / 2 : ℝ)) := by
  rw [charFunDual_map]
  unfold law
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
  let T := L.comp (mix a b c d e f g h)
  let j1 := ContinuousLinearMap.inl ℝ E (E × E × E)
  let j234 := ContinuousLinearMap.inr ℝ E (E × E × E)
  let j2 := ContinuousLinearMap.inl ℝ E (E × E)
  let j34 := ContinuousLinearMap.inr ℝ E (E × E)
  have e1 : T.comp j1 = innerSL ℝ (a • u + e • v) := by
    ext x
    change L (mix a b c d e f g h (x,0)) = _
    rw [mix_apply, split]
    simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero, innerSL_apply_apply,
      inner_add_left, real_inner_smul_left, real_inner_smul_right]
  have e2 : (T.comp j234).comp j2 = innerSL ℝ (b • u + f • v) := by
    ext x
    change L (mix a b c d e f g h (0,x,0,0)) = _
    rw [mix_apply, split]
    simp only [smul_zero, zero_add, add_zero, innerSL_apply_apply,
      inner_add_left, real_inner_smul_left, real_inner_smul_right]
  have e3 : ((T.comp j234).comp j34).comp i = innerSL ℝ (c • u + g • v) := by
    ext x
    change L (mix a b c d e f g h (0,0,x,0)) = _
    rw [mix_apply, split]
    simp only [smul_zero, zero_add, add_zero, innerSL_apply_apply,
      inner_add_left, real_inner_smul_left, real_inner_smul_right]
  have e4 : ((T.comp j234).comp j34).comp j = innerSL ℝ (d • u + h • v) := by
    ext x
    change L (mix a b c d e f g h (0,0,0,x)) = _
    rw [mix_apply, split]
    simp only [smul_zero, zero_add, add_zero, innerSL_apply_apply,
      inner_add_left, real_inner_smul_left, real_inner_smul_right]
  change Complex.exp (-(((‖T.comp j1‖ : ℝ)) : ℂ)^2 / 2 +
    (-(((‖(T.comp j234).comp j2‖ : ℝ)) : ℂ)^2 / 2 +
    (-(((‖((T.comp j234).comp j34).comp i‖ : ℝ)) : ℂ)^2 / 2 +
    -(((‖((T.comp j234).comp j34).comp j‖ : ℝ)) : ℂ)^2 / 2))) = _
  rw [e1,e2,e3,e4]
  simp only [innerSL_apply_norm]
  congr 1
  norm_cast
  linarith [norm_sq_mix u v a b c d e f g h]

set_option maxHeartbeats 1200000 in
/-- Equality of the two row norms and their inner product gives equality of
the actual laws, including singular endpoints. -/
theorem mix_gram (a b c d e f g h A B C D P Q R S : ℝ)
    (h1 : a^2+b^2+c^2+d^2 = A^2+B^2+C^2+D^2)
    (h2 : e^2+f^2+g^2+h^2 = P^2+Q^2+R^2+S^2)
    (h12 : a*e+b*f+c*g+d*h = A*P+B*Q+C*R+D*S) :
    (law E).map (mix a b c d e f g h) = (law E).map (mix A B C D P Q R S) := by
  let F1 : IsFiniteMeasure ((law E).map (mix a b c d e f g h)) :=
    (law E).isFiniteMeasure_map _
  let F2 : IsFiniteMeasure ((law E).map (mix A B C D P Q R S)) :=
    (law E).isFiniteMeasure_map _
  apply Measure.ext_of_charFunDual
  ext L
  rw [char_mix, char_mix, h1, h2, h12]

#print axioms mix_gram

/-- The law when refreshing just the first port of a two-input Gaussian kernel
twice with the second port held fixed. No nonsingularity condition is needed. -/
theorem left_refresh_law (r v : ℝ) (hrv : r^2 + v^2 = 1) :
    let q := Real.sqrt (1/2 : ℝ)
    let k := (1 + r^2)/2
    (law E).map (mix (q*r) q (q*v) 0 (q*r) q 0 (q*v)) =
      (law E).map (mix 1 0 0 0 k (Real.sqrt (1-k^2)) 0 0) := by
  dsimp only
  have hq : Real.sqrt (1/2 : ℝ)^2 = (1/2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hr : r^2 ≤ 1 := by nlinarith [sq_nonneg v]
  have hk : (0:ℝ) ≤ (1+r^2)/2 := by positivity
  have hk' : (1+r^2)/2 ≤ 1 := by linarith
  have hk2 : ((1+r^2)/2)^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hk' hk]
  have hs : Real.sqrt (1-((1+r^2)/2)^2)^2 = 1-((1+r^2)/2)^2 :=
    Real.sq_sqrt (by linarith)
  apply mix_gram
  · simp only [mul_pow, zero_pow (by decide : (2:ℕ) ≠ 0), hq, one_pow]
    linarith
  · simp only [mul_pow, zero_pow (by decide : (2:ℕ) ≠ 0), hq, hs]
    linarith
  · simp only [mul_zero, zero_mul, add_zero]
    nlinarith [congrArg (fun x : ℝ => x*r^2) hq]

/-- Orthogonal perturbation of two independent Gaussian inputs, with auxiliary
seeds ignored on both sides. -/
theorem rotated_inputs (r v : ℝ) (hrv : r^2+v^2 = 1) :
    (law E).map (mix r v 0 0 (-v) r 0 0) =
      (law E).map (mix 1 0 0 0 0 1 0 0) := by
  apply mix_gram
  · simpa using hrv
  · simp only [neg_sq]
    linarith
  · ring

#print axioms left_refresh_law
#print axioms rotated_inputs

theorem row_std (a b c d : ℝ) (h : a^2+b^2+c^2+d^2=1) :
    (law E).map (row a b c d) = stdGaussian E := by
  have hh : (law E).map (mix a b c d 0 0 0 0) =
      (law E).map (mix 1 0 0 0 0 0 0 0) := by
    apply mix_gram
    · simpa using h
    · rfl
    · ring
  have H := congrArg (Measure.map (Prod.fst : E × E → E)) hh
  have ha : Measurable (mix a b c d 0 0 0 0 : Seeds E →L[ℝ] E × E) :=
    ContinuousLinearMap.measurable _
  have hb : Measurable (mix 1 0 0 0 0 0 0 0 : Seeds E →L[ℝ] E × E) :=
    ContinuousLinearMap.measurable _
  rw [Measure.map_map measurable_fst ha, Measure.map_map measurable_fst hb] at H
  have hfst : (fun x : Seeds E => (mix 1 0 0 0 0 0 0 0 x).1) = Prod.fst := by
    funext x
    simp [mix_apply]
  change (law E).map (row a b c d) =
    (law E).map (fun x : Seeds E => (mix 1 0 0 0 0 0 0 0 x).1) at H
  simpa [hfst, law] using H

#print axioms row_std
end BKLMGaussianSmoothing
