module

public import BKLMHermiteCoordinateAdjoint

@[expose] public section


open MeasureTheory Complex
noncomputable section
namespace BKLMHermiteHomogeneousAdjoint
open BKLMHermiteTensor BKLMHermiteCoordinateAdjoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {J : Type*} [Fintype J]

def expansion (a : J → ι → ℕ) (c : J → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ j, c j * mode (a j) x

def partialExpansion (a : J → ι → ℕ) (c : J → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  ∑ j, c j * ((a j i : ℝ) * mode (Function.update (a j) i (a j i - 1)) x)

theorem expansion_hasDerivAt (a : J → ι → ℕ) (c : J → ℝ) (i : ι) (x : ι → ℝ) :
    HasDerivAt (fun t => expansion a c (Function.update x i t)) (partialExpansion a c i x) (x i) := by
  unfold expansion partialExpansion
  exact HasDerivAt.fun_sum fun j _ => (BKLMHermiteLadder.mode_hasDerivAt (a j) x i).const_mul (c j)

theorem homogeneous_adjoint (a : J → ι → ℕ) (c : J → ℝ) (k : ℕ)
    (ha : ∀ j, degree (a j) = k) (f : (ι → ℝ) → ℂ) (df : ι → (ι → ℝ) → ℂ)
    (hd : ∀ (i : ι) (x : ι → ℝ),
      HasDerivAt (fun t => f (Function.update x i t)) (df i x) (x i))
    (hf : ∀ j, Integrable (fun x => (mode (a j) x : ℂ) * f x) (law ι))
    (h0 : ∀ j i, a j i ≠ 0 → Integrable
      (fun x => (mode (Function.update (a j) i (a j i-1)) x : ℂ) * f x) (law ι))
    (h1 : ∀ j i, Integrable
      (fun x => (mode (Function.update (a j) i (a j i-1)) x : ℂ) * df i x) (law ι)) :
    (k : ℂ) * (∫ x, (expansion a c x : ℂ) * f x ∂law ι) =
      ∑ i, ∫ x, (partialExpansion a c i x : ℂ) * df i x ∂law ι := by
  have hx (x : ι → ℝ) : (expansion a c x : ℂ) * f x =
      ∑ j, (c j : ℂ) * ((mode (a j) x : ℂ) * f x) := by
    simp only [expansion, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
  have hdx (i : ι) (x : ι → ℝ) : (partialExpansion a c i x : ℂ) * df i x =
      ∑ j, ((c j : ℂ) * (a j i : ℂ)) * ((mode (Function.update (a j) i (a j i - 1)) x : ℂ) * df i x) := by
    simp only [partialExpansion, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      Finset.sum_mul, mul_assoc]
  have hF : (∫ x, (expansion a c x : ℂ) * f x ∂law ι) =
      ∑ j, (c j : ℂ) * (∫ x, (mode (a j) x : ℂ) * f x ∂law ι) := by
    simp_rw [hx]
    rw [integral_finsetSum _ (fun j _ => (hf j).const_mul (c j : ℂ))]
    simp_rw [integral_const_mul]
  have hDF (i : ι) : (∫ x, (partialExpansion a c i x : ℂ) * df i x ∂law ι) =
      ∑ j, (c j : ℂ) * ((a j i : ℂ) *
        (∫ x, (mode (Function.update (a j) i (a j i-1)) x : ℂ) * df i x ∂law ι)) := by
    simp_rw [hdx i]
    rw [integral_finsetSum _ (fun j _ => (h1 j i).const_mul ((c j : ℂ) * (a j i : ℂ)))]
    simp_rw [integral_const_mul, mul_assoc]
  rw [hF, Finset.mul_sum]
  simp_rw [hDF]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← Finset.mul_sum]
  rw [mul_left_comm (k : ℂ), ← ha j]
  exact congrArg (fun y : ℂ => (c j : ℂ) * y)
    (mode_adjoint (a j) f df hd (hf j) (h0 j) (fun i _ => h1 j i))

#print axioms expansion_hasDerivAt
#print axioms homogeneous_adjoint
end BKLMHermiteHomogeneousAdjoint
