module

public import BKLMPaddedHeadMomentum
public import BKLMSpectralGapHead

@[expose] public section


open MeasureTheory Matrix
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace BKLMPaddedMidpointSpectrum
open BKLMHermiteTensor BKLMHermiteKernelMatrix BKLMHermiteKernelGram BKLMHermiteKernelTrace
open BKLMHermiteBoxIntertwining BKLMHermiteBoxPadding BKLMHermiteBoxMomentum BKLMHermiteKernelBridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real squared/kernel rectangle masses of the actual midpoint are precisely
the moments of one padded, square-unitary Takagi spectrum. -/
theorem padded_spectrum (r : ℝ) (q : MvPolynomial ι ℂ) :
    ∃ (n : ℕ) (A U : Matrix (ι → Fin n) (ι → Fin n) ℂ) (L : (ι → Fin n) → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ k, 0 ≤ L k) ∧
      A = (U * diagonal (fun k => (L k : ℂ))) * Uᵀ ∧
      (∀ a b, (∃ j, n ≤ (a j).val + 1) → A a b = 0) ∧
      (∀ x y : ι → ℝ, midpointKernel r q (x,y) = kernel (modes n) A x y) ∧
      (∀ j, BKLMHermiteBoxMomentum.deriv n j * A = A * (BKLMHermiteBoxMomentum.deriv n j)ᵀ) ∧
      (∫ p, ‖midpointKernel r q p‖^2 ∂(law ι).prod (law ι)) = ∑ k, (L k)^2 ∧
      (BKLMRectangleContinuity.value (law ι) (law ι) (midpointKernel r q)
        (fun p => conj (midpointKernel r q p)) (fun p => conj (midpointKernel r q p))
        (midpointKernel r q)).re = ∑ k, (L k)^4 := by
  obtain ⟨n,A,hSym,hrow,_,hK,hD⟩ := exists_padded_midpoint r q
  obtain ⟨U,L,hU₁,hU₂,hL,hA⟩ := BKLMTakagiUnitary.exists_unitary A hSym
  have h (p : (ι → ℝ) × (ι → ℝ)) : midpointKernel r q p = kernel (modes n) A p.1 p.2 :=
    hK _ _
  obtain ⟨h₂,h₄⟩ := BKLMTakagiMoments.trace_moments U hU₁ L
  rw [← hA] at h₂ h₄
  refine ⟨n,A,U,L,hU₁,hU₂,hL,hA,hrow,hK,hD,?_,?_⟩
  · have he (p : (ι → ℝ) × (ι → ℝ)) :
        ((‖midpointKernel r q p‖^2 : ℝ) : ℂ) =
        midpointKernel r q p * conj (midpointKernel r q p) := by
      rw [Complex.sq_norm, Complex.mul_conj]
    have hs : ((∫ p, ‖midpointKernel r q p‖^2 ∂(law ι).prod (law ι) : ℝ) : ℂ) =
        ∑ k, (L k : ℂ)^2 := by
      rw [← integral_complex_ofReal]
      simp_rw [he,h,kernel_conj]
      rw [integrate_kernel_pair _ (modes_injective n), Matrix.transpose_transpose]
      exact h₂
    exact_mod_cast hs
  · rw [show midpointKernel r q = (fun p => kernel (modes n) A p.1 p.2) from funext h]
    rw [rectangle_trace _ (modes_injective n) A, h₄, Complex.re_sum]
    simp_rw [← Complex.ofReal_pow, Complex.ofReal_re]

#print axioms padded_spectrum
end BKLMPaddedMidpointSpectrum
