module

public import BKLMTakagiUnitary
public import BKLMTakagiActualFrame
public import BKLMTakagiHeadFrames
public import BKLMHermitianCommonVector

@[expose] public section


open MeasureTheory Matrix
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace BKLMPaddedHeadMomentum

open BKLMHermiteTensor BKLMHermiteKernelMatrix BKLMHermiteBoxIntertwining
open BKLMHermiteBoxMomentum BKLMTakagiHeadCompression BKLMTakagiActualFrame
open BKLMMomentumFrobenius BKLMMomentumFrameBudget BKLMMomentumCancellation
open BKLMTakagiHeadFrames

variable {ι a b : Type*} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b]

omit [Fintype a] [Fintype b] in
theorem momentum_hermitian (D : Matrix (a ⊕ b) (a ⊕ b) ℂ) :
    (momentum (D-Dᴴ).toBlocks₁₁).IsHermitian := by
  ext i j
  change conj (((2 * Complex.I)⁻¹ : ℂ) *
    (D (Sum.inl j) (Sum.inl i) - conj (D (Sum.inl i) (Sum.inl j)))) = _
  change _ = ((2 * Complex.I)⁻¹ : ℂ) *
    (D (Sum.inl i) (Sum.inl j) - conj (D (Sum.inl j) (Sum.inl i)))
  have h : conj (((2 * Complex.I)⁻¹ : ℂ)) = -((2 * Complex.I)⁻¹ : ℂ) := by
    rw [map_inv₀, map_mul, Complex.conj_I]
    simp [show (2 : ℂ) = 1 + 1 by norm_num]
  simp only [map_mul, h, map_sub, starRingEnd_self_apply]
  ring

theorem padded_budget {n : ℕ}
    (A U : Matrix (ι → Fin n) (ι → Fin n) ℂ) (L : (ι → Fin n) → ℝ)
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hA : A = (U * diagonal (fun k => (L k : ℂ))) * Uᵀ)
    (hrow : ∀ a b, (∃ j, n ≤ (a j).val + 1) → A a b = 0)
    (hD : ∀ j, BKLMHermiteBoxMomentum.deriv n j * A = A * (BKLMHermiteBoxMomentum.deriv n j)ᵀ)
    (e : a ⊕ b ≃ (ι → Fin n)) (α C δ : ℝ) (hα : 0 < α) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hhead : ∀ i : a, α ≤ L (e (Sum.inl i)))
    (hL : ∀ l : b, 0 ≤ L (e (Sum.inr l)))
    (hgap : ∀ (i : a) (l : b), δ ≤ L (e (Sum.inl i)) - L (e (Sum.inr l)))
    (hmass : ∑ l : b, L (e (Sum.inr l)) ^ 2 ≤ 1)
    (hkernel : ∀ v : ι → ℂ, Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
        ‖linearTest v p.1‖^2 * ‖kernel (modes n) A p.1 p.2‖^2) ((law ι).prod (law ι)) ∧
      ∫ p : (ι → ℝ) × (ι → ℝ), ‖linearTest v p.1‖^2 * ‖kernel (modes n) A p.1 p.2‖^2
        ∂(law ι).prod (law ι) ≤ C * ∑ j, ‖v j‖^2) :
    let M := C/α^2
    let r := (Fintype.card a : ℝ)
    let P := fun j => changed U (pos n j) e
    let H := fun j => momentum (changed U (skew n j) e).toBlocks₁₁
    let E := ∑ j, sqF ((changed U (BKLMHermiteBoxMomentum.deriv n j) e).toBlocks₂₁)
    (∀ j, (H j).IsHermitian) ∧
    δ^2 * E ≤ r*M ∧
    ∑ j, sqF (P j).toBlocks₁₁ ≤ r^2*M ∧
    budget (fun j k => comm (H j) (H k)) ≤ 16*E^2 + 16*(r*M)*E + (r^2*M)^2 := by
  dsimp only
  let P := fun j => changed U (pos n j) e
  let M := C/α^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hdir := actual_directional_frame A U L hU₁ hU₂ hA hrow e α C hα hC hhead hkernel
  have hX := outside_frame P M hM hdir
  have hC' := inside_frob P M hM hdir
  have hb := head_budget A U L hU₁ hU₂ hA (BKLMHermiteBoxMomentum.deriv n) hD
    (pos_commute n) (skew_commute n) e δ M ((Fintype.card a : ℝ)*M) hδ hM hL hgap hmass
    (fun i l => each_entry P M hM hdir i (Sum.inr l)) hX
  refine ⟨?_,hb.1,hC',?_⟩
  · intro j
    rw [show changed U (skew n j) e =
      changed U (BKLMHermiteBoxMomentum.deriv n j) e -
        (changed U (BKLMHermiteBoxMomentum.deriv n j) e)ᴴ by rw [skew, change_sub, change_star]]
    exact momentum_hermitian _
  · apply hb.2.trans
    exact add_le_add_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sqF_nonneg _) hC' 2) _

omit [DecidableEq ι] in
theorem momentum_common [DecidableEq a] (H : ι → Matrix a a ℂ)
    (ha : 0 < Fintype.card a) (hH : ∀ j, (H j).IsHermitian)
    (s : ℝ) (hs : 0 < s) (hBudget : budget (fun j k => comm (H j) (H k)) ≤ s^2) :
    ∃ (v : a → ℂ) (ξ : ι → ℝ), BKLMHermitianRecurse.vecSq v = 1 ∧
      (∑ j, BKLMHermitianRecurse.vecSq (BKLMHermitianRecurse.residual (H j) (ξ j) v)) ≤
        2*(Fintype.card a : ℝ)^6*s := by
  apply BKLMHermitianCommonVector.exists_approx_common_eigenvector ha H hH s hs
  simpa only [budget, sqF, BKLMHermitianSplit.frobSq,
    BKLMMomentumCancellation.comm, BKLMHermitianSplit.comm, Complex.sq_norm] using hBudget

#print axioms momentum_common
#print axioms padded_budget
end BKLMPaddedHeadMomentum
