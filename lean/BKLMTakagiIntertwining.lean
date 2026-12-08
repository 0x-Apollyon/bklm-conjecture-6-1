module

public import BKLMCompression
public import BKLMTakagiMoments

@[expose] public section


open Matrix
open scoped Matrix
noncomputable section
namespace BKLMTakagiIntertwining

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact covariance of the derivative intertwining under the Takagi change
of basis. Unlike unitary similarity, the original symmetric coefficient
matrix transforms with a transpose on the right. -/
theorem to_diagonal (A D U Λ : Matrix ι ι ℂ) (hu : Uᴴ * U = 1)
    (hA : A = U * Λ * Uᵀ) (hin : D * A = A * Dᵀ) :
    (Uᴴ * D * U) * Λ = Λ * (Uᴴ * D * U)ᵀ := by
  have ht : Uᵀ * (Uᴴ)ᵀ = 1 := by
    rw [← transpose_mul, hu, transpose_one]
  have h := congrArg (fun M : Matrix ι ι ℂ => Uᴴ * M * (Uᴴ)ᵀ) hin
  simp only [hA] at h
  calc
    (Uᴴ * D * U) * Λ = Uᴴ * (D * (U * Λ * Uᵀ)) * (Uᴴ)ᵀ := by
      simp [mul_assoc, ht]
    _ = Uᴴ * (U * Λ * Uᵀ * Dᵀ) * (Uᴴ)ᵀ := h
    _ = Λ * (Uᴴ * D * U)ᵀ := by
      simp only [transpose_mul]
      rw [show Uᴴ * (U * Λ * Uᵀ * Dᵀ) * (Uᴴ)ᵀ =
          (Uᴴ * U) * Λ * (Uᵀ * (Dᵀ * (Uᴴ)ᵀ)) by noncomm_ring,
        hu, one_mul]

theorem coefficient (D : Matrix ι ι ℂ) (σ : ι → ℝ)
    (h : D * diagonal (fun i => (σ i : ℂ)) = diagonal (fun i => (σ i : ℂ)) * Dᵀ)
    (l i : ι) : (σ i : ℂ) * D l i = (σ l : ℂ) * D i l := by
  have hc := congrArg (fun A : Matrix ι ι ℂ => A l i) h
  simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    mul_comm (D l i)] using hc

/-- The entrywise Schmidt-gap inequality also covers the entire zero
singular-value subspace, without differentiating any kernel mode there. -/
theorem squared_spill {ell mu : ℝ} (hlt : mu < ell) (hm : 0 ≤ mu)
    {v u : ℂ} (h : (ell : ℂ) * v = (mu : ℂ) * u) :
    (ell - mu)^2 * Complex.normSq v ≤ mu^2 * Complex.normSq (v + star u) := by
  by_cases hz : mu = 0
  · have he : ell ≠ 0 := (show 0 < ell by linarith).ne'
    have hv : v = 0 := by
      simpa [hz, he] using h
    simp [hz, hv]
  have hn : (mu : ℂ) ≠ 0 := by exact_mod_cast hz
  have hb : u = (↑(ell/mu) : ℂ) * v := by
    apply mul_left_cancel₀ hn
    rw [← h, Complex.ofReal_div, ← mul_assoc]
    field_simp [hn]
  have ht : v + star u = v + (↑(ell/mu) : ℂ) * star v := by rw [hb, star_mul]; simp [mul_comm]
  have hle := BKLMCompression.schmidt_gap_entry hlt (lt_of_le_of_ne hm (Ne.symm hz)) ht
  have hnon : 0 ≤ (ell-mu) * ‖v‖ := mul_nonneg (sub_nonneg.mpr hlt.le) (norm_nonneg _)
  have hs := pow_le_pow_left₀ hnon hle 2
  simpa only [mul_pow, Complex.sq_norm] using hs

#print axioms squared_spill
#print axioms to_diagonal
#print axioms coefficient
end BKLMTakagiIntertwining
