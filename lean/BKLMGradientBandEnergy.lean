module

public import BKLMWickGradientPolynomial
public import BKLMWickProjectionEnergy
public import BKLMHermiteGradeProjection

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMGradientBandEnergy
open BKLMHermiteGradeProjection BKLMWickGradientPolynomial BKLMWickTensorProjection
open BKLMWickProjectionEnergy BKLMWickPureTensor BKLMWickPureContraction BKLMWickDirectionalGradient
variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype K]
local notation "V" => EuclideanSpace ℝ ι
local notation "Word" => fun p => Fin p → ι
local notation "γ" => stdGaussian V

/-- Extract all actual Hermite bands of the Wick gradient dot product
and identify the exact bounds for each band at the same Gaussian law. -/
theorem gradient_bands (p q : ℕ) (c : J → ℝ) (d : K → ℝ) (u : J → V) (v : K → V) :
    ∃ (t : Finset (ι → ℕ)) (C : (ι → ℕ) → ℝ),
      (∀ z ∈ t, BKLMHermiteTensor.degree z ≤ p+q) ∧
      (∀ x : V, series t C x.ofLp = ⟪wickGradient p c u x,wickGradient q d v x⟫) ∧
      (∀ k, (¬ ∃ i a b : ℕ, p=i+a ∧ q=i+b ∧ k=a+b) →
        (∫ x : V, (series (band t k) C x.ofLp)^2 ∂γ) = 0) ∧
      ∀ (i a b : ℕ), p=i+a → q=i+b → ∀ (M : ℝ), 0 ≤ M →
      (∑ x : Word a, ∑ y : Word b,
        contraction (tensor (a+(i+1)) c u) (tensor (b+(i+1)) d v) x y ^ 2) ≤ M →
      ((a+b).factorial : ℝ) * (∫ x : V, (series (band t (a+b)) C x.ofLp)^2 ∂γ) ≤
        (gradeFactor i a b)^2*M := by
  obtain ⟨t,C,ht,hpoly,hproj⟩ := polynomial_band _ _ (gradientProduct_degree p q c d u v)
  have hp (x : V) : series t C x.ofLp = ⟪wickGradient p c u x,wickGradient q d v x⟫ :=
    (hpoly x.ofLp).symm.trans (gradientProduct_eval p q c d u v x)
  refine ⟨t,C,ht,hp,?_,?_⟩
  · intro k hn
    obtain ⟨l,e,w,hw,he⟩ := hproj k
    simp_rw [gradientProduct_eval] at he
    simp_rw [← hw]
    rw [he,integral_gradient_triple]
    simp_rw [gradient_projection_of_none p q k _ _ _ hn, mul_zero, Finset.sum_const_zero]
  · intro i a b hpa hqb M hM hbound
    subst p
    subst q
    obtain ⟨l,e,w,hw,he⟩ := hproj (a+b)
    simp_rw [gradientProduct_eval] at he
    simpa only [hw] using projection_energy i a b c d e u v w M hM he hbound

#print axioms gradient_bands
end BKLMGradientBandEnergy
