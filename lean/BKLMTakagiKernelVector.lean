module

public import BKLMHermiteKernelTrace
public import BKLMTakagiMoments

@[expose] public section


open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace BKLMTakagiKernelVector
open BKLMHermiteTensor BKLMHermiteKernelGram BKLMHermiteKernelMatrix BKLMHermiteKernelTrace
variable {ι σ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype κ] [DecidableEq κ]

def vector (a : σ → Multi ι) (U : Matrix σ κ ℂ) (k : κ) (x : ι → ℝ) : ℂ :=
  ∑ j, U j k * φ (a j) x

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem vector_memLp (a : σ → Multi ι) (U : Matrix σ κ ℂ) (k : κ) :
    MemLp (vector a U k) 2 (law ι) := by
  unfold vector
  exact memLp_finsetSum _ fun j _ => (memLp_φ (a j)).const_mul _

omit [Fintype κ] [DecidableEq κ] in
theorem partial_inner (a : σ → Multi ι) (ha : Function.Injective a)
    (A : Matrix σ σ ℂ) (U : Matrix σ κ ℂ) (k : κ) (x : ι → ℝ) :
    (∫ y, kernel a A x y * conj (vector a U k y) ∂law ι) =
      vector a (A * U.map conj) k x := by
  classical
  have he (y : ι → ℝ) : kernel a A x y * conj (vector a U k y) =
      ∑ j, conj (U j k) * (kernel a A x y * φ (a j) y) := by
    simp only [vector, map_sum, map_mul, φ_real, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi (j : σ) : Integrable (fun y => conj (U j k) * (kernel a A x y * φ (a j) y)) (law ι) :=
    ((kernel_section_memLp a A x).integrable_mul (memLp_φ (a j))).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [integral_const_mul, extract_right a ha]
  unfold vector
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The true normalized singular-vector equation, not just a finite
matrix eigenvalue identity. It is pointwise in the first Gaussian port. -/
theorem takagi_vector (a : σ → Multi ι) (ha : Function.Injective a)
    (A : Matrix σ σ ℂ) (U : Matrix σ κ ℂ) (L : κ → ℝ) (hu : Uᴴ * U = 1)
    (hA : A = (U * Matrix.diagonal (fun k => (L k : ℂ))) * Uᵀ) (k : κ) (x : ι → ℝ) :
    (∫ y, kernel a A x y * conj (vector a U k y) ∂law ι) = (L k : ℂ) * vector a U k x := by
  rw [partial_inner a ha]
  have hUT : Uᵀ * U.map conj = 1 := by
    change Uᵀ * U.map star = 1
    have h := congrArg Matrix.transpose hu
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.conjTranspose_transpose] using h
  have hM : A * U.map conj = U * Matrix.diagonal (fun k => (L k : ℂ)) := by
    rw [hA, Matrix.mul_assoc, hUT, Matrix.mul_one]
  rw [hM]
  unfold vector
  simp only [Matrix.mul_diagonal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype κ] in
theorem vector_normalized (a : σ → Multi ι) (ha : Function.Injective a)
    (U : Matrix σ κ ℂ) (hu : Uᴴ * U = 1) (k : κ) :
    (∫ x, ‖vector a U k x‖^2 ∂law ι) = 1 := by
  classical
  have he (x : ι → ℝ) : ((‖vector a U k x‖^2 : ℝ) : ℂ) =
      (∑ i, ∑ j, U i k * conj (U j k) * (φ (a i) x * φ (a j) x)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [vector, map_sum, map_mul, φ_real, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi (i j : σ) : Integrable
      (fun x => U i k * conj (U j k) * (φ (a i) x * φ (a j) x)) (law ι) :=
    ((memLp_φ (a i)).integrable_mul (memLp_φ (a j))).const_mul _
  have hc : ((∫ x, ‖vector a U k x‖^2 ∂law ι : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, gram, ha.eq_iff]
    have hs (i : σ) : (∑ j, U i k * conj (U j k) * (if i = j then 1 else 0)) =
        U i k * conj (U i k) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    simp_rw [hs]
    have h := congrArg (fun M : Matrix κ κ ℂ => M k k) hu
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    change (∑ j, U j k * star (U j k)) = 1
    simpa only [Matrix.conjTranspose_apply, mul_comm] using h
  exact_mod_cast hc

#print axioms partial_inner
#print axioms takagi_vector
#print axioms vector_normalized
end BKLMTakagiKernelVector
