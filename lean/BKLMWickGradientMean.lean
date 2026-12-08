module

public import BKLMWickTensorProjection

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickGradientMean
open BKLMWickPureTensor BKLMWickTensorProjection BKLMWickJetLeibniz
open BKLMWickDirectionalGradient BKLMWickDirectionalGram BKLMWickTripleMoment

variable {ι J K : Type*} [Fintype ι] [Fintype J] [Fintype K]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

theorem pure_gradient_mean (p q : ℕ) (u v : V) :
    (∫ x, ⟪gradient p u x,gradient q v x⟫ ∂γ) =
      ((p+1 : ℕ) : ℝ) * (if p+1 = q+1 then ((p+1).factorial : ℝ) * ⟪u,v⟫^(p+1) else 0) := by
  have h := gradient_projection p q 0 u v (0:V)
  simp only [dir_zero,mul_one] at h
  rw [h]
  have he : tripleMoment p q 0 u v (0:V) = ∫ x, direction p u x * direction q v x ∂γ := by
    simp [tripleMoment,dir_zero]
  rw [he, BKLMWickDirectionalGram.integral_pair]
  by_cases hp : p=q
  · subst q
    simp only [if_true,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring
  · rw [if_neg hp, if_neg (by omega), mul_zero, mul_zero]

/-- The mean gradient contraction is precisely the same shared-seed
covariance times the degree of the first Wick family. -/
theorem gradient_mean (p q : ℕ) (c : J → ℝ) (d : K → ℝ) (u : J → V) (v : K → V) :
    (∫ x, ⟪wickGradient p c u x,wickGradient q d v x⟫ ∂γ) =
      ((p+1 : ℕ) : ℝ) * (∫ x, wick (p+1) c u x * wick (q+1) d v x ∂γ) := by
  have h0 (x : V) : wick 0 (fun _ : Unit => 1) (fun _ => (0:V)) x = 1 := by simp [wick,dir_zero]
  have h := integral_gradient_triple p q 0 c d (fun _ : Unit => 1) u v (fun _ => (0:V))
  simp only [h0,dir_zero,mul_one,Fintype.sum_unique] at h
  rw [h, integral_wick]
  simp_rw [pure_gradient_mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

#print axioms gradient_mean
end BKLMWickGradientMean
