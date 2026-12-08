module

public import BKLMPositiveTakagi

@[expose] public section


open Matrix
open scoped ComplexConjugate
namespace BKLMTakagiMoments
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Given orthonormal Takagi columns, the box moment and squared mass are the
fourth and second moments of the same nonnegative coefficients. -/
theorem trace_moments (Z : Matrix ι κ ℂ) (hZ : Zᴴ * Z = 1) (L : κ → ℝ) :
    let K := (Z * diagonal (fun i => (L i : ℂ))) * Zᵀ
    let G := K * Kᴴ
    G.trace = ∑ i, (L i : ℂ)^2 ∧ (G * G).trace = ∑ i, (L i : ℂ)^4 := by
  let D : Matrix κ κ ℂ := diagonal (fun i => (L i : ℂ))
  let K := (Z * D) * Zᵀ
  let G := K * Kᴴ
  change G.trace = _ ∧ (G * G).trace = _
  have hD : Dᴴ = D := by
    simp [D, Matrix.diagonal_conjTranspose]
  have hZT : Zᵀ * Zᵀᴴ = 1 := by
    have h := congrArg Matrix.transpose hZ
    simpa [Matrix.transpose_mul, Matrix.transpose_conjTranspose,
      Matrix.conjTranspose_transpose] using h
  have hG : G = Z * (D * D) * Zᴴ := by
    change K * Kᴴ = _
    dsimp only [K]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD]
    calc
      _ = Z * D * (Zᵀ * Zᵀᴴ) * D * Zᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hZT, Matrix.mul_one, Matrix.mul_assoc Z D D]
  have hGG : G * G = Z * ((D * D) * (D * D)) * Zᴴ := by
    rw [hG]
    calc
      _ = (Z * (D * D)) * (Zᴴ * Z) * (D * D) * Zᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hZ, Matrix.mul_one, Matrix.mul_assoc Z (D*D) (D*D)]
  have htr (E : Matrix κ κ ℂ) : (Z * E * Zᴴ).trace = E.trace := by
    rw [Matrix.trace_mul_cycle Z E Zᴴ, hZ, Matrix.one_mul]
  rw [hGG, hG, htr, htr]
  simp [D, Matrix.diagonal_mul_diagonal, pow_succ, mul_assoc]

#print axioms trace_moments

omit [Fintype κ] [DecidableEq κ] in
/-- Full finite trace-moment extraction for a complex symmetric kernel. -/
theorem exists_positive_moments (A : Matrix ι ι ℂ) (hA : Aᵀ = A) :
    ∃ (L : ι ⊕ ι → ℝ), (A * Aᴴ).trace = ∑ i with 0 < L i, (L i : ℂ)^2 ∧
      ((A * Aᴴ) * (A * Aᴴ)).trace = ∑ i with 0 < L i, (L i : ℂ)^4 := by
  classical
  obtain ⟨L, z, hz, hA'⟩ := BKLMPositiveTakagi.takagi A hA
  let κ := {i : ι ⊕ ι // 0 < L i}
  let W : Matrix ι κ ℂ := fun i k => z k i
  let D : Matrix κ κ ℂ := diagonal (fun k => (L k : ℂ))
  have hW : Wᴴ * W = 1 := by
    ext k l
    change dotProduct (fun i => conj (z k i)) (z l) = (1 : Matrix κ κ ℂ) k l
    rw [hz k l k.property l.property, Matrix.one_apply]
    by_cases h : (k : ι ⊕ ι) = (l : ι ⊕ ι)
    · rw [if_pos h, if_pos (Subtype.ext h)]
    · rw [if_neg h, if_neg (fun e => h (congrArg Subtype.val e))]
  have hs (f : (ι ⊕ ι) → ℂ) :
      (∑ a with 0 < L a, f a) = ∑ a : κ, f a :=
    Finset.sum_subtype _ (fun _ => by simp) f
  have hK : A = W * D * Wᵀ := by
    ext i j
    rw [hA', Matrix.mul_apply, hs]
    apply Finset.sum_congr rfl
    intro k _
    rw [show (W * D) i k = W i k * (L k : ℂ) from Matrix.mul_diagonal _ _ _ _]
    change (L k : ℂ) * z k i * z k j = z k i * (L k : ℂ) * z k j
    ring
  obtain ⟨h2,h4⟩ := trace_moments W hW (fun k => L k)
  change (W * D * Wᵀ * (W * D * Wᵀ)ᴴ).trace = _ at h2
  change ((W * D * Wᵀ * (W * D * Wᵀ)ᴴ) * (W * D * Wᵀ * (W * D * Wᵀ)ᴴ)).trace = _ at h4
  rw [← hK] at h2 h4
  refine ⟨L, ?_, ?_⟩
  · simpa only [hs] using h2
  · simpa only [hs] using h4

#print axioms exists_positive_moments
end BKLMTakagiMoments
