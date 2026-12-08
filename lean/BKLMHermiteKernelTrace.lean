module

public import BKLMHermiteKernelGram
public import BKLMRectangleContinuity

@[expose] public section


open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace BKLMHermiteKernelTrace
open BKLMHermiteTensor BKLMHermiteKernelMatrix BKLMHermiteKernelGram
variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

omit [DecidableEq ι] in
theorem kernel_transpose (a : σ → Multi ι) (A : Matrix σ σ ℂ) (x y : ι → ℝ) :
    kernel a Aᵀ x y = kernel a A y x := by
  unfold kernel
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.transpose_apply]
  ring

omit [DecidableEq ι] in
theorem kernel_conj (a : σ → Multi ι) (A : Matrix σ σ ℂ) (x y : ι → ℝ) :
    conj (kernel a A x y) = kernel a (Aᴴ)ᵀ x y := by
  unfold kernel
  simp only [map_sum, map_mul, φ_real, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  rfl

omit [DecidableEq ι] in
theorem kernel_section_memLp (a : σ → Multi ι) (A : Matrix σ σ ℂ) (x : ι → ℝ) :
    MemLp (kernel a A x) 2 (law ι) := by
  unfold kernel
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
    (memLp_φ (a j)).const_mul _

theorem integrate_right (a : σ → Multi ι) (ha : Function.Injective a)
    (A B : Matrix σ σ ℂ) (x z : ι → ℝ) :
    (∫ y, kernel a A x y * kernel a B z y ∂law ι) = kernel a (A * Bᵀ) x z := by
  classical
  have he (y : ι → ℝ) : kernel a A x y * kernel a B z y =
      ∑ l, ∑ j, (B l j * φ (a l) z) * (kernel a A x y * φ (a j) y) := by
    rw [show kernel a B z y = ∑ l, ∑ j, B l j * φ (a l) z * φ (a j) y from rfl]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi (l j : σ) : Integrable (fun y => (B l j * φ (a l) z) *
      (kernel a A x y * φ (a j) y)) (law ι) :=
    ((kernel_section_memLp a A x).integrable_mul (memLp_φ (a j))).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun j _ => hi l j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, extract_right a ha A]
  unfold kernel
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ l, ∑ i, ∑ j, (B l j * φ (a l) z) * (A i j * φ (a i) x) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ l, ∑ j, (B l j * φ (a l) z) * (A i j * φ (a i) x) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem integrate_diag (a : σ → Multi ι) (ha : Function.Injective a) (A : Matrix σ σ ℂ) :
    (∫ x, kernel a A x x ∂law ι) = A.trace := by
  classical
  unfold kernel Matrix.trace
  have hi (i j : σ) : Integrable (fun x => A i j * (φ (a i) x * φ (a j) x)) (law ι) :=
    ((memLp_φ (a i)).integrable_mul (memLp_φ (a j))).const_mul _
  simp only [mul_assoc]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, gram]
  simp [ha.eq_iff, Matrix.diag]

theorem integrate_kernel_pair (a : σ → Multi ι) (ha : Function.Injective a)
    (A B : Matrix σ σ ℂ) :
    (∫ p : (ι → ℝ) × (ι → ℝ), kernel a A p.1 p.2 * kernel a B p.1 p.2 ∂(law ι).prod (law ι)) =
      (A * Bᵀ).trace := by
  have hi : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      kernel a A p.1 p.2 * kernel a B p.1 p.2) ((law ι).prod (law ι)) := by
    exact (memLp_kernel a A).integrable_mul (memLp_kernel a B)
  rw [integral_prod _ hi]
  simp_rw [integrate_right a ha]
  exact integrate_diag a ha _

section regroup
variable {X : Type*} [MeasurableSpace X]

def regroup : ((X × X) × (X × X)) ≃ᵐ ((X × X) × (X × X)) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun p : (X × X) × (X × X) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : (X × X) × (X × X) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
    fun_prop

theorem regroup_preserving (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (regroup (X := X)) ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) := by
  have rr := measurePreserving_prodAssoc μ μ μ
  have h1 := MeasurePreserving.symm MeasurableEquiv.prodAssoc rr
  have h2 := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id μ)
  have h3 := rr.comp (h2.comp h1)
  have h4 := (MeasurePreserving.id μ).prod h3
  have hb := measurePreserving_prodAssoc μ μ (μ.prod μ)
  have hf := MeasurePreserving.symm MeasurableEquiv.prodAssoc hb
  exact hf.comp (h4.comp hb)
end regroup

section factor
variable {X : Type*} [MeasurableSpace X]

def contracted (μ : Measure X) (f : X × X → ℂ) (x z : X) : ℂ :=
  ∫ y, f (x,y) * conj (f (z,y)) ∂μ

theorem rectangle_factor (μ : Measure X) [SigmaFinite μ] (f : X × X → ℂ)
    (hf : MemLp f 2 (μ.prod μ)) :
    BKLMRectangleContinuity.value μ μ f (fun p => conj (f p)) (fun p => conj (f p)) f =
      ∫ p, contracted μ f p.1 p.2 * contracted μ f p.2 p.1 ∂μ.prod μ := by
  let F := fun p : (X × X) × (X × X) =>
    (f p.1 * f p.2) * (conj (f (p.1.1,p.2.2)) * conj (f (p.2.1,p.1.2)))
  let Q := fun p : (X × X) × (X × X) =>
    (f (p.1.1,p.2.1) * conj (f (p.1.2,p.2.1))) *
      (f (p.1.2,p.2.2) * conj (f (p.1.1,p.2.2)))
  have he : F = Q ∘ regroup := by
    funext p
    unfold Q F
    change _ = (f p.1 * conj (f (p.2.1,p.1.2))) * (f p.2 * conj (f (p.1.1,p.2.2)))
    ring
  have hF : Integrable F ((μ.prod μ).prod (μ.prod μ)) :=
    BKLMRectangleContinuity.integrable_kernel μ μ
      (f := f) (g := fun p => conj (f p)) (h := fun p => conj (f p)) (k := f)
      hf hf.star hf.star hf
  have hQ : Integrable Q ((μ.prod μ).prod (μ.prod μ)) := by
    exact ((regroup_preserving μ).integrable_comp_emb regroup.measurableEmbedding).mp (he ▸ hF)
  change (∫ p, F p ∂(μ.prod μ).prod (μ.prod μ)) = _
  rw [he]
  calc
    _ = ∫ p, Q p ∂(μ.prod μ).prod (μ.prod μ) :=
      (regroup_preserving μ).integral_comp regroup.measurableEmbedding Q
    _ = ∫ p, ∫ q, Q (p,q) ∂μ.prod μ ∂μ.prod μ := integral_prod Q hQ
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun p =>
      integral_prod_mul (fun y => f (p.1,y) * conj (f (p.2,y)))
        (fun w => f (p.2,w) * conj (f (p.1,w))))
end factor

/-- Actual Gaussian rectangle mass of a kernel in a finite Hermite basis
equals the fourth Schatten trace of its coefficient matrix. -/
theorem rectangle_trace (a : σ → Multi ι) (ha : Function.Injective a)
    (A : Matrix σ σ ℂ) :
    let f := fun p : (ι → ℝ) × (ι → ℝ) => kernel a A p.1 p.2
    BKLMRectangleContinuity.value (law ι) (law ι) f (fun p => conj (f p)) (fun p => conj (f p)) f =
      ((A * Aᴴ) * (A * Aᴴ)).trace := by
  classical
  let f := fun p : (ι → ℝ) × (ι → ℝ) => kernel a A p.1 p.2
  change BKLMRectangleContinuity.value (law ι) (law ι) f _ _ f = _
  rw [rectangle_factor (law ι) f (memLp_kernel a A)]
  have hi (x z : ι → ℝ) : contracted (law ι) f x z = kernel a (A * Aᴴ) x z := by
    unfold contracted f
    simp_rw [kernel_conj]
    rw [integrate_right a ha, Matrix.transpose_transpose]
  calc
    _ = ∫ p : (ι → ℝ) × (ι → ℝ), kernel a (A * Aᴴ) p.1 p.2 *
        kernel a (A * Aᴴ)ᵀ p.1 p.2 ∂(law ι).prod (law ι) := by
      apply integral_congr_ae (Filter.Eventually.of_forall _)
      intro p
      rw [hi, hi, kernel_transpose]
    _ = _ := by
      rw [integrate_kernel_pair a ha, Matrix.transpose_transpose]

#print axioms integrate_right
#print axioms integrate_kernel_pair
#print axioms rectangle_factor
#print axioms rectangle_trace
end BKLMHermiteKernelTrace
