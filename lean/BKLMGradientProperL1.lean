module

public import BKLMGradientProperLimit
public import BKLMGaussianPath

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMGradientProperL1
open BKLMWickPureTensor BKLMWickTensorProjection BKLMGradientProperFlattening
open BKLMGradientProperLimit BKLMWickGradientPolynomial BKLMHermiteGradeProjection

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype K]
local notation "V" => EuclideanSpace ℝ ι

theorem gradient_memLp (p q : ℕ) (c : J → ℝ) (d : K → ℝ) (u : J → V) (v : K → V) :
    MemLp (fun x : V => ⟪wickGradient p c u x,wickGradient q d v x⟫) 2 (stdGaussian V) := by
  obtain ⟨t,C,_,hp,_⟩ := polynomial_band _ _ (gradientProduct_degree p q c d u v)
  have he : (fun x : V => ⟪wickGradient p c u x,wickGradient q d v x⟫) =
      fun x : V => series t C x.ofLp := by
    funext x
    exact (gradientProduct_eval p q c d u v x).symm.trans (hp _)
  rw [he, ← map_pi_eq_stdGaussian]
  have hc : Continuous (series t C) := continuous_finsetSum _ fun a _ =>
    continuous_const.mul (BKLMHermiteComplete.continuous_mode a)
  apply (memLp_map_measure_iff (g := fun x : V => series t C x.ofLp)
    (hc.comp (PiLp.continuous_ofLp _ _)).aestronglyMeasurable
    (by fun_prop : AEMeasurable (WithLp.toLp 2 : (ι → ℝ) → V) (BKLMHermiteTensor.law ι))).2
  exact series_memLp t C

theorem l1_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, f x^2 ∂μ) := by
  have h1 : Integrable (fun x => ‖f x‖) μ := (hf.integrable (by norm_num)).norm
  have h2 : Integrable (fun x => ‖‖f x‖‖^2) μ := by
    simp only [norm_norm]
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h := BKLMGaussianPath.sq_norm_integral_le h1 h2 (by simp)
  simp only [probReal_univ, one_mul, Real.norm_eq_abs, sq_abs] at h
  exact Real.le_sqrt_of_sq_le h

variable {I : Type*} (δ : I → Type*) [∀ j, Fintype (δ j)] [∀ j, DecidableEq (δ j)]
variable (S T : I → Type*) [∀ j, Fintype (S j)] [∀ j, Fintype (T j)]
local notation "Vi" => fun j => EuclideanSpace ℝ (δ j)

theorem proper_gradient_L1_limit
    (p q : ℕ) (c : ∀ j, S j → ℝ) (d : ∀ j, T j → ℝ)
    (u : ∀ j, S j → Vi j) (v : ∀ j, T j → Vi j)
    (κ : I → ℝ) {F : Filter I} (hκ : Tendsto κ F (𝓝 0))
    (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ j i a b, p=i+a → q=i+b → 0 < a →
      operatorBound a (i+1) (tensor (a+(i+1)) (c j) (u j)) (κ j))
    (hD : ∀ j i a b, p=i+a → q=i+b → 0 < b →
      operatorBound b (i+1) (tensor (b+(i+1)) (d j) (v j)) (κ j))
    (hnA : ∀ j i a, p=i+a → ∑ z, (tensor (a+(i+1)) (c j) (u j) z)^2 ≤ B)
    (hnD : ∀ j i b, q=i+b → ∑ z, (tensor (b+(i+1)) (d j) (v j) z)^2 ≤ B) :
    let g := fun j (x : Vi j) => ⟪wickGradient p (c j) (u j) x,wickGradient q (d j) (v j) x⟫
    Tendsto (fun j => ∫ x, ‖g j x - (∫ y, g j y ∂stdGaussian (Vi j))‖ ∂stdGaussian (Vi j))
      F (𝓝 0) := by
  dsimp only
  have h := proper_gradient_limit δ S T p q c d u v κ hκ B hB hA hD hnA hnD
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  rw [Real.sqrt_zero] at hs
  exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun j => l1_le_sqrt ((gradient_memLp p q (c j) (d j) (u j) (v j)).sub (memLp_const _))) hs

#print axioms proper_gradient_L1_limit
end BKLMGradientProperL1
