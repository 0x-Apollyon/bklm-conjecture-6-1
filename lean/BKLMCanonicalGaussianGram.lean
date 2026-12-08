module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section


open MeasureTheory ProbabilityTheory Matrix Complex
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMCanonicalGaussianGram
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def gram (A : Matrix J I ℝ) : Matrix J J ℝ := A * Aᵀ

omit [DecidableEq I] [DecidableEq J] in
theorem gram_psd (A : Matrix J I ℝ) : (gram A).PosSemidef := by
  exact Matrix.posSemidef_self_mul_conjTranspose A

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem gram_entry (A : Matrix J I ℝ) (j l : J) :
    gram A j l = ∑ i, A j i * A l i := rfl

def clm (A : Matrix J I ℝ) : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J :=
  A.toEuclideanLin.toContinuousLinearMap

theorem matrix_map (A : Matrix J I ℝ) :
    (stdGaussian (EuclideanSpace ℝ I)).map (clm A) =
      multivariateGaussian 0 (gram A) := by
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map, integral_id_stdGaussian,
      integral_id_multivariateGaussian, map_zero]
    exact IsGaussian.integrable_id
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  rw [covarianceBilin_map IsGaussian.memLp_two_id (clm A) x y, covarianceBilin_stdGaussian]
  simp only [innerSL_apply_apply ℝ,
    covarianceBilin_multivariateGaussian (gram_psd A)]
  have ha (z : EuclideanSpace ℝ J) : (clm A).adjoint z = Aᵀ.toEuclideanLin z := by
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    rw [show A.conjTranspose = Aᵀ by ext; rfl] at h
    change (A.toEuclideanLin.toContinuousLinearMap).adjoint z = _
    rw [h]
    rfl
  rw [ha, ha, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  change (Aᵀ *ᵥ x.ofLp) ⬝ᵥ (Aᵀ *ᵥ y.ofLp) = x.ofLp ⬝ᵥ (A * Aᵀ) *ᵥ y.ofLp
  rw [← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose]
  rw [transpose_transpose, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec]

#print axioms matrix_map
end BKLMCanonicalGaussianGram
