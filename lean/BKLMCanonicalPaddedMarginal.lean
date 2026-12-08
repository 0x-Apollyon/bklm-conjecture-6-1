module

public import BKLMGradeOneActualCoefficient

@[expose] public section


open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
namespace BKLMCanonicalPaddedMarginal
open BKLMHigherCoefficient BKLMHigherResidualPSD BKLMActualRoleBlocks BKLMOrbitOptionalProjection
open BKLMCanonicalGradeOne BKLMGradeOneActualCoefficient

theorem roleTurn_two (s j : Fin 3) : roleTurn 2 s j = turn j s := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases s <;> fin_cases j <;>
    norm_num [roleTurn, turn, Fin.sum_univ_three, Matrix.cons_val_two] <;>
    nlinarith only [e]

theorem roleTurn_row_dot (r s t : Fin 3) :
    (∑ u, roleTurn r s u * roleTurn r t u) = delta s t := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases r <;> fin_cases s <;> fin_cases t <;>
    simp (config := {decide := true}) [delta, roleTurn, turn,
      Fin.sum_univ_three, Matrix.cons_val_two] <;> nlinarith only [e]

theorem higher_single_role (k : ℕ) (hk : 2 ≤ k) (r s t : Fin 3) :
    (∑ e : Seed, coefficient k (r,s) e * coefficient k (r,t) e) = delta s t := by
  rw [coefficient_pair k hk]
  unfold target BKLMActualOrbitCovariance.rho
  simp [roleTurn_row_dot]

theorem one_single_role (r s t : Fin 3) :
    (∑ e : Seed, coefficientOne (r,s) e * coefficientOne (r,t) e) = delta s t := by
  rw [coefficientOne_gram]
  by_cases hs : s = 0
  · subst s
    rw [BKLMCanonicalGaussianGram.gram_entry, Fintype.sum_prod_type]
    change (∑ b : Fin 3, ∑ u : Fin 3, coeff r 0 b u * coeff r t b u) = _
    rw [Fin.sum_univ_three]
    have he₁ := Real.sq_sqrt (show (0 : ℝ) ≤ 12 by norm_num)
    have he₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
    have hn : Real.sqrt 12 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    fin_cases t <;>
      simp (config := {decide := true}) [coeff, moving, delta, -Real.sqrt_div]
    field_simp [hn]
    nlinarith only [he₁, he₂]
  · by_cases ht : t = 0
    · subst t
      rw [BKLMCanonicalGaussianGram.gram_entry, Fintype.sum_prod_type]
      change (∑ b : Fin 3, ∑ u : Fin 3, coeff r s b u * coeff r 0 b u) = _
      fin_cases s <;> simp (config := {decide := true}) [coeff, moving, delta, Fin.sum_univ_three] at hs ⊢
    · rw [BKLMCanonicalGradeOneLaw.predicted_covariance _ _ _ _ hs ht, roleTurn_row_dot]
      simp [BKLMActualOrbitCovariance.rho]

abbrev C := EuclideanSpace ℝ (Fin 3)

def unifiedCoefficient (d : ℕ) (i : I) : Seed → ℝ :=
  if d = 0 then coefficientOne i else coefficient (d+1) i

theorem unified_left (d : ℕ) (i : I) (u : Fin 3) :
    unifiedCoefficient d i (.inl u) = if i.2=u then Real.sqrt (1/12) else 0 := by
  by_cases hd : d = 0
  · simp [unifiedCoefficient, hd, coefficientOne_base]
  · simp [unifiedCoefficient, hd, coefficient]

theorem unified_single_gram (d : ℕ) (r : Fin 3) :
    BKLMCanonicalGaussianGram.gram
      (Matrix.of (fun s : Fin 3 => unifiedCoefficient d (r,s))) = 1 := by
  ext s t
  rw [BKLMCanonicalGaussianGram.gram_entry]
  change (∑ e : Seed, unifiedCoefficient d (r,s) e * unifiedCoefficient d (r,t) e) =
    (1 : Matrix (Fin 3) (Fin 3) ℝ) s t
  rw [Matrix.one_apply]
  by_cases hd : d = 0
  · simpa [unifiedCoefficient, hd, delta] using one_single_role r s t
  · simpa [unifiedCoefficient, hd, delta] using higher_single_role (d+1) (by omega) r s t

def unmaskedRole (d : ℕ) (r : Fin 3) (x : Seed → ℝ) (s : Fin 3) : ℝ :=
  ∑ u : Seed, unifiedCoefficient d (r,s) u * x u

theorem unmaskedRole_law (d : ℕ) (r : Fin 3) :
    (Measure.pi (fun _ : Seed => gaussianReal 0 1)).map (unmaskedRole d r) =
      Measure.pi (fun _ : Fin 3 => gaussianReal 0 1) := by
  let c := Matrix.of (fun s : Fin 3 => unifiedCoefficient d (r,s))
  let a := BKLMCanonicalGaussianGram.clm c
  have h :=
    BKLMCanonicalGaussianGram.matrix_map c
  rw [unified_single_gram d r, multivariateGaussian_zero_one] at h
  have he : a ∘ (toLp 2) = (toLp 2) ∘ unmaskedRole d r := by
    funext x
    change (c.toLpLin 2 2) (toLp 2 x) = _
    rw [Matrix.toLpLin_apply]
    rfl
  have h1 : Measurable ((toLp 2) : (Seed → ℝ) → EuclideanSpace ℝ Seed) :=
    (PiLp.continuous_toLp 2 _).measurable
  have h2 : Measurable ((toLp 2) : (Fin 3 → ℝ) → C) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hU : Measurable (unmaskedRole d r) := by unfold unmaskedRole; fun_prop
  have hh :
      ((Measure.pi (fun _ : Seed => gaussianReal 0 1)).map (unmaskedRole d r)).map (toLp 2)
        = (Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)).map (toLp 2) := by
    rw [Measure.map_map h2 hU, ← he, ← Measure.map_map a.continuous.measurable h1]
    rwa [map_pi_eq_stdGaussian, map_pi_eq_stdGaussian]
  have hinv := congrArg (Measure.map (fun x : C => x.ofLp)) hh
  have h3 : Measurable (fun x : C => x.ofLp) := (PiLp.continuous_ofLp 2 _).measurable
  have hcomp : (fun x : C => x.ofLp) ∘ (toLp 2) = (id : (Fin 3 → ℝ) → _) :=
    funext (WithLp.ofLp_toLp 2)
  simpa only [Measure.map_map h3 h2, hcomp, Measure.map_id] using hinv

#print axioms unmaskedRole_law
#print axioms higher_single_role
#print axioms one_single_role
end BKLMCanonicalPaddedMarginal
