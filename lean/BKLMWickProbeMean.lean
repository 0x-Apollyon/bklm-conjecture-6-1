module

public import BKLMWickGradientMean
public import BKLMGradientProperL1
public import BKLMWickTensorRealization

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickProbeMean
open BKLMWickPureTensor BKLMWickTensorProjection BKLMWickGradientMean
open BKLMGradientProperL1 BKLMWickTensorRealization
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] {S : K → Type*} [∀ j, Fintype (S j)]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

def probe (p : K → ℕ) (c : ∀ j, S j → ℝ) (u : ∀ j, S j → V) (θ : K → ℝ) (x : V) : ℝ :=
  ∑ j, θ j * wick (p j+1) (c j) (u j) x

def steinFactor (p : K → ℕ) (c : ∀ j, S j → ℝ) (u : ∀ j, S j → V) (θ : K → ℝ) (x : V) : ℝ :=
  ∑ j, ∑ k, (θ j*θ k / ((p j+1 : ℕ) : ℝ)) *
    ⟪wickGradient (p j) (c j) (u j) x,wickGradient (p k) (c k) (u k) x⟫

/-- The mean of the actual centered-error Stein factor equals the second
moment of the corresponding finite real linear probe. -/
theorem mean_eq_second (p : K → ℕ) (c : ∀ j, S j → ℝ) (u : ∀ j, S j → V) (θ : K → ℝ) :
    (∫ x, steinFactor p c u θ x ∂γ) = ∫ x, (probe p c u θ x)^2 ∂γ := by
  have hL (j k : K) :
      Integrable (fun x : V => ⟪wickGradient (p j) (c j) (u j) x,wickGradient (p k) (c k) (u k) x⟫) γ :=
    (gradient_memLp (p j) (p k) (c j) (c k) (u j) (u k)).integrable (by norm_num)
  have hW (j k : K) : Integrable (fun x : V => wick (p j+1) (c j) (u j) x *
      wick (p k+1) (c k) (u k) x) γ :=
    (wick_memLp_two _ _ _).integrable_mul (wick_memLp_two _ _ _)
  have he (x : V) : (probe p c u θ x)^2 = ∑ j, ∑ k, (θ j*θ k) *
      (wick (p j+1) (c j) (u j) x * wick (p k+1) (c k) (u k) x) := by
    simp only [probe,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold steinFactor
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => (hL j k).const_mul _)),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => (hW j k).const_mul _))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => (hL j k).const_mul _),
    integral_finsetSum _ (fun k _ => (hW j k).const_mul _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, integral_const_mul, gradient_mean]
  have hn : (((p j+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp

#print axioms mean_eq_second
end BKLMWickProbeMean
