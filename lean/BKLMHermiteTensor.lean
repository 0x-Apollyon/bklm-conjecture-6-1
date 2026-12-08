module

public import BKLMHermiteOrthogonal
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace BKLMHermiteTensor

open BKLMHermiteMehler BKLMHermiteOrthogonal

variable {ι : Type*} [Fintype ι]

abbrev law (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

def mode (a : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, H (a i) (x i)

def degree (a : ι → ℕ) : ℕ := ∑ i, a i

/-- The actual finite product Gaussian refresh multiplies each tensor mode by
the noise parameter raised to its total Hermite degree. -/
theorem mehler_mode (a : ι → ℕ) (x : ι → ℝ) (r s : ℝ) (hs : r^2+s^2=1) :
    (∫ y, mode a (fun i => r*x i+s*y i) ∂law ι) = r^degree a * mode a x := by
  unfold law mode degree
  rw [integral_fintype_prod_eq_prod (fun i z => H (a i) (r*x i+s*z))]
  simp_rw [mehler_refresh _ _ _ _ hs]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Orthogonality and exact squared norms of the total-degree tensor modes. -/
theorem integral_mode_mul_mode (a b : ι → ℕ) :
    (∫ x, mode a x * mode b x ∂law ι) =
    if a = b then ∏ i, ((a i).factorial : ℝ) else 0 := by
  classical
  unfold law mode
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i z => H (a i) z * H (b i) z)]
  simp_rw [integral_H_mul_H]
  by_cases h : a = b
  · subst b
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! he
      exact h (funext he)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

#print axioms mehler_mode
#print axioms integral_mode_mul_mode
end BKLMHermiteTensor
