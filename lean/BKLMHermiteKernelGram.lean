module

public import BKLMHermiteKernelMatrix
public import BKLMRectangleL2

@[expose] public section


open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace BKLMHermiteKernelGram

open BKLMHermiteTensor BKLMHermiteBasis BKLMHermiteComplete BKLMHermiteCorrelation BKLMHermiteKernelMatrix
variable {ι : Type*} [Fintype ι]

theorem memLp_φ (a : Multi ι) : MemLp (φ a) 2 (law ι) :=
  (memLp_mode a).ofReal.const_mul _

theorem φ_real (a : Multi ι) (x : ι → ℝ) :
    conj (φ a x) = φ a x := by simp [φ]

theorem gram (a b : Multi ι) [DecidableEq ι] :
    (∫ x, φ a x * φ b x ∂law ι) = if a = b then 1 else 0 := by
  classical
  have he (x : ι → ℝ) : φ a x * φ b x =
      ((scal a * scal b : ℝ) : ℂ) * ((mode a x * mode b x : ℝ) : ℂ) := by
    simp only [φ, Complex.ofReal_mul]
    ring
  simp_rw [he, integral_const_mul, integral_complex_ofReal, integral_mode_mul_mode]
  by_cases h : a = b
  · subst b
    simp only [if_pos]
    have hs : ((scal a * scal a * mass a : ℝ) : ℂ) = 1 := by
      exact_mod_cast (congrArg (fun z : ℝ => z * mass a) (pow_two (scal a))).symm.trans
        (scal_sq_mul a)
    simpa only [mass, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_natCast,
      Nat.cast_prod] using hs
  · simp [h]

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem memLp_kernel (a : σ → Multi ι) (A : Matrix σ σ ℂ) :
    MemLp (fun p : (ι → ℝ) × (ι → ℝ) => kernel a A p.1 p.2) 2 ((law ι).prod (law ι)) := by
  unfold kernel
  apply memLp_finsetSum
  intro i _
  apply memLp_finsetSum
  intro j _
  have h := BKLMRectangleL2.prod_memLp (law ι) (memLp_φ (a i)) (memLp_φ (a j))
  simpa only [mul_assoc] using h.const_mul (A i j)

theorem extract_series [DecidableEq ι] (a : σ → Multi ι)
    (ha : Function.Injective a) (b : σ → ℂ) (j : σ) :
    (∫ y, (∑ l, b l * φ (a l) y) * φ (a j) y ∂law ι) = b j := by
  classical
  have he (l : σ) : Integrable (fun y => b l * (φ (a l) y * φ (a j) y)) (law ι) :=
    ((memLp_φ (a l)).integrable_mul (memLp_φ (a j))).const_mul _
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun l _ => he l)]
  simp_rw [integral_const_mul, gram]
  simp [ha.eq_iff]

theorem extract_right [DecidableEq ι] (a : σ → Multi ι)
    (ha : Function.Injective a) (A : Matrix σ σ ℂ) (x : ι → ℝ) (j : σ) :
    (∫ y, kernel a A x y * φ (a j) y ∂law ι) = ∑ i, A i j * φ (a i) x := by
  classical
  have he (y : ι → ℝ) : kernel a A x y =
      ∑ l, (∑ i, A i l * φ (a i) x) * φ (a l) y := by
    unfold kernel
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  simp_rw [he]
  exact extract_series a ha _ _

theorem extract_entry [DecidableEq ι] (a : σ → Multi ι)
    (ha : Function.Injective a) (A : Matrix σ σ ℂ) (i j : σ) :
    (∫ x, (∫ y, kernel a A x y * φ (a j) y ∂law ι) * φ (a i) x ∂law ι) = A i j := by
  simp_rw [extract_right a ha A]
  exact extract_series a ha _ _

theorem kernel_injective [DecidableEq ι] (a : σ → Multi ι)
    (ha : Function.Injective a) : Function.Injective (kernel a) := by
  intro A B h
  ext i j
  rw [← extract_entry a ha A i j, ← extract_entry a ha B i j, h]

#print axioms gram
#print axioms memLp_kernel
#print axioms kernel_injective
end BKLMHermiteKernelGram
