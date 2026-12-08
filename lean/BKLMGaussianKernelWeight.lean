module

public import BKLMGaussianPositionNormalized

@[expose] public section


open MeasureTheory ProbabilityTheory
noncomputable section
namespace BKLMGaussianKernelWeight
open BKLMGaussianPositionError BKLMGaussianPositionTransfer BKLMGaussianPositionNormalized

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [Fintype ι]

local notation "γ" => stdGaussian E

theorem position_integrable (D : E →L[ℝ] ℂ) (H : E → ℝ) (hm : Measurable H) (hh : ∀ u, 0 ≤ H u)
    (hI : Integrable (fun u => (‖D u‖^2 + ∫ w, ‖D w‖^2 ∂γ) / 2 * H u) γ) :
    Integrable (fun p : E × E => ‖D p.1‖^2 * H (pair p).1) (Measure.prod γ γ) := by
  let F : E × E → ℝ := fun p => ‖D (r • (p.1-p.2))‖^2 * H p.1
  have hF : Measurable F := by
    unfold F
    fun_prop
  have hs (u : E) : Integrable (fun w => F (u,w)) γ := by
    simpa only [F, map_smul, map_sub, norm_smul, mul_pow] using
      (((centered_sq_integrable D (D u)).const_mul (‖r‖^2)).mul_const (H u))
  have hs' (u : E) :
      (∫ w, F (u,w) ∂γ) = (‖D u‖^2 + ∫ w, ‖D w‖^2 ∂γ) / 2 * H u := by
    unfold F
    change (∫ w, ‖D (r • (u-w))‖^2 * H u ∂γ) = _
    rw [integral_mul_const, conditional_position]
  have hprod : Integrable F (Measure.prod γ γ) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hs, ?_⟩
    have he (u w : E) : ‖F (u,w)‖ = F (u,w) := Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hh _))
    simp_rw [he, hs']
    exact hI
  have hmp : MeasurePreserving (pair (E := E)) (Measure.prod γ γ) (Measure.prod γ γ) :=
    ⟨pair_measurable, pair_invariant⟩
  have hmap : Integrable F ((Measure.prod γ γ).map pair) := hmp.map_eq.symm ▸ hprod
  have hcomp := (integrable_map_measure hF.aestronglyMeasurable hmp.measurable.aemeasurable).mp hmap
  change Integrable (fun p => F (pair p)) _ at hcomp
  simpa only [F, from_rotated_pair] using hcomp

theorem weighted_midpoint (b : OrthonormalBasis ι ℝ E) (D : E →L[ℝ] ℂ)
    (f q : E → ℂ) (hf : Measurable f) (hq : Measurable q) (hbound : ∀ x, ‖f x‖ ≤ 1)
    (hI : Integrable (fun u => (1+‖u‖^2)*‖q u - f u‖^2) γ)
    (η : ℝ) (he : (∫ u, (1+‖u‖^2)*‖q u - f u‖^2 ∂γ) ≤ η) :
    Integrable (fun p : E × E => ‖D p.1‖^2 * ‖q (pair p).1‖^2) (Measure.prod γ γ) ∧
      (∫ p : E × E, ‖D p.1‖^2 * ‖q (pair p).1‖^2 ∂Measure.prod γ γ) ≤
        (2+η) * ∑ j, ‖D (b j)‖^2 := by
  let W := ∑ j, ‖D (b j)‖^2
  let ms := fun p : E × E => ‖D p.1‖^2
  let H := fun u => ‖q u - f u‖^2
  have hH : Measurable H := (hq.sub hf).norm.pow_const 2
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hγ : (∫ w, ‖D w‖^2 ∂γ) = W := BKLMGaussianDirectional.directional_moment D b
  have hC (u : E) :
      0 ≤ (‖D u‖^2+W)/2*H u ∧ (‖D u‖^2+W)/2*H u ≤ (W/2)*((1+‖u‖^2)*H u) := by
    refine ⟨by dsimp [H]; positivity, ?_⟩
    have hh := hs_bound b D u
    change ‖D u‖^2 ≤ ‖u‖^2*W at hh
    calc
      _ ≤ (‖u‖^2*W+W)/2*H u := by
        gcongr
      _ = _ := by ring
  have hHi : Integrable (fun u => (‖D u‖^2+W)/2*H u) γ :=
    (hI.const_mul (W/2)).mono'
      (((D.continuous.measurable.norm.pow_const 2).add measurable_const).div_const 2 |>.mul hH).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hC u).1]; exact (hC u).2)
  have hI' : Integrable (fun u => (‖D u‖^2 + ∫ w, ‖D w‖^2 ∂γ) / 2 * H u) γ := by
    rw [hγ]; exact hHi
  have hErr : Integrable (fun p : E × E => ms p * H (pair p).1) (Measure.prod γ γ) :=
    position_integrable D H hH (fun _ => sq_nonneg _) hI'
  have hErrB : (∫ p : E × E, ms p * H (pair p).1 ∂Measure.prod γ γ) ≤ (W/2)*η := by
    rw [exact_position_error D H hH (fun _ => sq_nonneg _) hI', hγ]
    refine (integral_mono hHi (hI.const_mul _) (fun u => (hC u).2)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hms : Integrable ms (Measure.prod γ γ) := (BKLMGaussianDirectional.complex_second_integrable D).comp_fst γ
  have hmsB : (∫ p : E × E, ms p ∂Measure.prod γ γ) = W := by
    unfold ms
    calc
      _ = (stdGaussian E).real Set.univ • ∫ x, ‖D x‖^2 ∂γ := integral_fun_fst (fun x => ‖D x‖^2)
      _ = W := by rw [probReal_univ, one_smul, hγ]
  have hpoint (p : E × E) : ms p * ‖q (pair p).1‖^2 ≤ 2*ms p + 2*(ms p * H (pair p).1) := by
    have ht : ‖q (pair p).1‖ ≤ 1 + ‖q (pair p).1 - f (pair p).1‖ := by
      calc
        _ ≤ ‖f (pair p).1‖ + ‖q (pair p).1 - f (pair p).1‖ := norm_le_insert' _ _
        _ ≤ _ := by linarith [hbound (pair p).1]
    have hp' := pow_le_pow_left₀ (norm_nonneg _) ht 2
    have hh : ‖q (pair p).1‖^2 ≤ 2+2*H (pair p).1 := by
      dsimp [H]
      nlinarith [sq_nonneg (‖q (pair p).1 - f (pair p).1‖-1)]
    calc
      _ ≤ ms p * (2+2*H (pair p).1) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = _ := by ring
  have hi : Integrable (fun p : E × E => ms p * ‖q (pair p).1‖^2) (Measure.prod γ γ) :=
    ((hms.const_mul 2).add (hErr.const_mul 2)).mono'
      (((D.continuous.measurable.comp measurable_fst).norm.pow_const 2).mul
        ((hq.comp (measurable_fst.comp pair_measurable)).norm.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact hpoint p)
  refine ⟨hi, (integral_mono hi ((hms.const_mul 2).add (hErr.const_mul 2)) hpoint).trans ?_⟩
  change (∫ p, 2*ms p + 2*(ms p * H (pair p).1) ∂Measure.prod γ γ) ≤ _
  rw [integral_add (hms.const_mul 2) (hErr.const_mul 2), integral_const_mul, integral_const_mul, hmsB]
  dsimp only [W] at *
  nlinarith

#print axioms position_integrable
#print axioms weighted_midpoint
end BKLMGaussianKernelWeight
