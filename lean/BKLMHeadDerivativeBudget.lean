module

public import BKLMMomentumCancellation
public import BKLMHermitianRecurse

@[expose] public section


open Matrix
open scoped Matrix
noncomputable section
namespace BKLMHeadDerivativeBudget
open BKLMMomentumFrobenius BKLMMomentumCancellation
open BKLMHermitianRecurse

variable {a b J : Type*} [Fintype a] [Fintype b] [Fintype J]

def onHead (v : a → ℂ) : a ⊕ b → ℂ := Sum.elim v (fun _ => 0)

theorem vecSq_head (v : a → ℂ) : vecSq (onHead (b := b) v) = vecSq v := by
  simp [vecSq, onHead, Fintype.sum_sum_type]

theorem vecSq_add {κ : Type*} [Fintype κ] (x y : κ → ℂ) :
    vecSq (x+y) ≤ 2*(vecSq x + vecSq y) := by
  have hp (x y : ℂ) : Complex.normSq (x+y) ≤ 2*(Complex.normSq x + Complex.normSq y) := by
    simp only [← Complex.sq_norm]
    have h := pow_le_pow_left₀ (norm_nonneg (x+y)) (norm_add_le x y) 2
    nlinarith [sq_nonneg (‖x‖-‖y‖)]
  unfold vecSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hp _ _

theorem scale_vecSq {κ : Type*} [Fintype κ] (c : ℂ) (v : κ → ℂ) :
    vecSq (c • v) = Complex.normSq c * vecSq v := by
  simp only [vecSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

theorem frob_vec (A : Matrix b a ℂ) (v : a → ℂ) :
    vecSq (A *ᵥ v) ≤ sqF A * vecSq v := by
  simpa only [sqF, BKLMHermitianSplit.frobSq, Complex.sq_norm] using vecSq_mulVec_le_frob A v

def shifted (D : Matrix (a ⊕ b) (a ⊕ b) ℂ) (ξ : ℝ) (v : a → ℂ) :
    a ⊕ b → ℂ := (D *ᵥ onHead v) - ((ξ : ℂ)*Complex.I) • onHead v

theorem upper_shifted (D : Matrix (a ⊕ b) (a ⊕ b) ℂ) (ξ : ℝ) (v : a → ℂ) :
    (fun i => shifted D ξ v (Sum.inl i)) =
      (2 : ℂ)⁻¹ • ((D+Dᴴ).toBlocks₁₁ *ᵥ v) +
      Complex.I • residual (momentum (D-Dᴴ).toBlocks₁₁) ξ v := by
  have hscalar : Complex.I * ((2 * Complex.I : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    field_simp [Complex.I_ne_zero]
  ext i
  simp only [shifted, onHead, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, BKLMHermitianRecurse.residual, momentum]
  have h₁ (j : a) : ((D + Dᴴ).toBlocks₁₁ i j) =
      D (Sum.inl i) (Sum.inl j) + star (D (Sum.inl j) (Sum.inl i)) := rfl
  have h₂ (j : a) : ((D - Dᴴ).toBlocks₁₁ i j) =
      D (Sum.inl i) (Sum.inl j) - star (D (Sum.inl j) (Sum.inl i)) := rfl
  simp_rw [h₁, Matrix.smul_apply, smul_eq_mul, h₂]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  have h : (∑ j : a, Complex.I * ((2 * Complex.I)⁻¹ * (D (Sum.inl i) (Sum.inl j) -
      star (D (Sum.inl j) (Sum.inl i))) * v j)) =
      ∑ j : a, (2 : ℂ)⁻¹ * (D (Sum.inl i) (Sum.inl j) -
        star (D (Sum.inl j) (Sum.inl i))) * v j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, ← mul_assoc, hscalar]
  rw [h]
  have h' : (∑ j : a, (2 : ℂ)⁻¹ *
        ((D (Sum.inl i) (Sum.inl j) + star (D (Sum.inl j) (Sum.inl i))) * v j)) +
      ∑ j : a, (2 : ℂ)⁻¹ * (D (Sum.inl i) (Sum.inl j) -
        star (D (Sum.inl j) (Sum.inl i))) * v j =
      ∑ j : a, D (Sum.inl i) (Sum.inl j) * v j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linear_combination -h'

theorem lower_shifted (D : Matrix (a ⊕ b) (a ⊕ b) ℂ) (ξ : ℝ) (v : a → ℂ) :
    (fun i => shifted D ξ v (Sum.inr i)) = D.toBlocks₂₁ *ᵥ v := by
  ext i
  simp only [shifted, onHead, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_zero]
  rfl

theorem shifted_sum (D : J → Matrix (a ⊕ b) (a ⊕ b) ℂ) (ξ : J → ℝ)
    (v : a → ℂ) (hv : vecSq v = 1) :
    (∑ j, vecSq (shifted (D j) (ξ j) v)) ≤
      (∑ j, sqF (D j).toBlocks₂₁) + (1/2)*(∑ j, sqF (D j+(D j)ᴴ).toBlocks₁₁) +
        2*(∑ j, vecSq (residual (momentum (D j-(D j)ᴴ).toBlocks₁₁) (ξ j) v)) := by
  have h (j : J) : vecSq (shifted (D j) (ξ j) v) ≤
      sqF (D j).toBlocks₂₁ + (1/2)*sqF (D j+(D j)ᴴ).toBlocks₁₁ +
        2*vecSq (residual (momentum (D j-(D j)ᴴ).toBlocks₁₁) (ξ j) v) := by
    have hsplit : vecSq (shifted (D j) (ξ j) v) =
        vecSq (fun i => shifted (D j) (ξ j) v (Sum.inl i)) +
        vecSq (fun i => shifted (D j) (ξ j) v (Sum.inr i)) := Fintype.sum_sum_type _
    rw [hsplit, upper_shifted, lower_shifted]
    have hh := vecSq_add ((2 : ℂ)⁻¹ • ((D j+(D j)ᴴ).toBlocks₁₁ *ᵥ v))
      (Complex.I • residual (momentum (D j-(D j)ᴴ).toBlocks₁₁) (ξ j) v)
    simp only [scale_vecSq, ← Complex.sq_norm, norm_inv, Complex.norm_I, Complex.norm_ofNat,
      one_pow, one_mul] at hh
    have h1 := frob_vec (D j).toBlocks₂₁ v
    have h2 := frob_vec (D j+(D j)ᴴ).toBlocks₁₁ v
    rw [hv, mul_one] at h1 h2
    linarith
  calc
    _ ≤ _ := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

#print axioms shifted_sum
end BKLMHeadDerivativeBudget
