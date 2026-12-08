module

public import BKLMHermiteKernelDerivative
public import BKLMHermiteKernelTrace
public import BKLMTakagiMoments

@[expose] public section


open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace BKLMHermiteKernelBridge

open BKLMHermiteTensor BKLMHermiteKernelMatrix BKLMHermiteKernelTrace BKLMHermiteKernelDerivative
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def midpointKernel (r : ℝ) (q : MvPolynomial ι ℂ) (p : (ι → ℝ) × (ι → ℝ)) : ℂ :=
  evalR q (midpoint r p.1 p.2)

/-- Concrete joint endpoint: one finite Hermite coefficient matrix performs
the pointwise expansion, coordinate derivative intertwining, and exact
second and fourth Gaussian moment extractions. -/
theorem midpoint_bridge (r : ℝ) (q : MvPolynomial ι ℂ) :
    ∃ (s : Finset (Multi ι)) (A : Matrix s s ℂ)
      (hs : ∀ (a : s) i n, n ≤ a.val i → Function.update a.val i n ∈ s)
      (L : s ⊕ s → ℝ),
      Aᵀ = A ∧
      (∀ x y : ι → ℝ, midpointKernel r q (x,y) = kernel Subtype.val A x y) ∧
      (∀ i, derivativeMatrix s hs i * A = A * (derivativeMatrix s hs i)ᵀ) ∧
      (∫ p, midpointKernel r q p * conj (midpointKernel r q p) ∂(law ι).prod (law ι)) =
        ∑ i with 0 < L i, (L i : ℂ)^2 ∧
      BKLMRectangleContinuity.value (law ι) (law ι) (midpointKernel r q)
        (fun p => conj (midpointKernel r q p)) (fun p => conj (midpointKernel r q p))
        (midpointKernel r q) = ∑ i with 0 < L i, (L i : ℂ)^4 := by
  classical
  obtain ⟨s,A,hA,hs,hq⟩ := exists_kernel_matrix r q
  obtain ⟨L,h2,h4⟩ := BKLMTakagiMoments.exists_positive_moments A hA
  have hf : midpointKernel r q = fun p => kernel (fun a : s => a.val) A p.1 p.2 := by
    funext p
    exact hq _ _
  refine ⟨s,A,hs,L,hA,hq,fun i => midpoint_intertwining s hs r q A hq i,?_,?_⟩
  · rw [hf]
    simp_rw [kernel_conj]
    rw [integrate_kernel_pair _ Subtype.val_injective, Matrix.transpose_transpose]
    exact h2
  · rw [hf]
    exact (rectangle_trace _ Subtype.val_injective A).trans h4

#print axioms midpoint_bridge
end BKLMHermiteKernelBridge
