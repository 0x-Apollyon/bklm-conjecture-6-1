module

public import BKLMTakagiIntertwining
public import BKLMPositionLeakage
public import BKLMMomentumCancellation

@[expose] public section


open Matrix
open scoped Matrix
noncomputable section
namespace BKLMTakagiHeadCompression
open BKLMMomentumFrobenius BKLMMomentumFrameBudget BKLMMomentumCancellation

variable {κ a b J : Type*} [Fintype κ]

def changed (U M : Matrix κ κ ℂ) (e : a ⊕ b ≃ κ) : Matrix (a ⊕ b) (a ⊕ b) ℂ :=
  (Uᴴ * M * U).submatrix e e

theorem change_commute [DecidableEq κ] [Fintype a] [Fintype b] (U M N : Matrix κ κ ℂ) (hu : U * Uᴴ = 1)
    (e : a ⊕ b ≃ κ) (h : Commute M N) :
    Commute (changed U M e) (changed U N e) := by
  change changed U M e * changed U N e = changed U N e * changed U M e
  have hm (X Y : Matrix κ κ ℂ) :
      Uᴴ * X * U * (Uᴴ * Y * U) = Uᴴ * (X * Y) * U := by
    rw [show Uᴴ * X * U * (Uᴴ * Y * U) = Uᴴ * X * (U * Uᴴ) * Y * U by noncomm_ring,
      hu, mul_one]
    noncomm_ring
  unfold changed
  rw [submatrix_mul_equiv, submatrix_mul_equiv, hm, hm, h.eq]

theorem change_add (U M N : Matrix κ κ ℂ) (e : a ⊕ b ≃ κ) :
    changed U (M + N) e = changed U M e + changed U N e := by
  simp only [changed, Matrix.mul_add, Matrix.add_mul, Matrix.submatrix_add]
  rfl

theorem change_sub (U M N : Matrix κ κ ℂ) (e : a ⊕ b ≃ κ) :
    changed U (M - N) e = changed U M e - changed U N e := by
  simp only [changed, Matrix.mul_sub, Matrix.sub_mul, Matrix.submatrix_sub]
  rfl

theorem change_star (U M : Matrix κ κ ℂ) (e : a ⊕ b ≃ κ) :
    changed U Mᴴ e = (changed U M e)ᴴ := by
  unfold changed
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, mul_assoc]

theorem pos_blocks (D : Matrix (a ⊕ b) (a ⊕ b) ℂ) :
    fromBlocks (D+Dᴴ).toBlocks₁₁ (D+Dᴴ).toBlocks₂₁ᴴ
      (D+Dᴴ).toBlocks₂₁ (D+Dᴴ).toBlocks₂₂ = D+Dᴴ := by
  have h : (D+Dᴴ).toBlocks₂₁ᴴ = (D+Dᴴ).toBlocks₁₂ := by
    ext i j
    change star (D (Sum.inr j) (Sum.inl i) + star (D (Sum.inl i) (Sum.inr j))) =
      D (Sum.inl i) (Sum.inr j) + star (D (Sum.inr j) (Sum.inl i))
    rw [star_add, star_star, add_comm]
  rw [h, fromBlocks_toBlocks]

theorem skew_blocks (D : Matrix (a ⊕ b) (a ⊕ b) ℂ) :
    fromBlocks (D-Dᴴ).toBlocks₁₁ (-(R (fun _ : Unit => D.toBlocks₂₁)
      (fun _ => (D+Dᴴ).toBlocks₂₁) ())ᴴ)
      (R (fun _ : Unit => D.toBlocks₂₁) (fun _ => (D+Dᴴ).toBlocks₂₁) ())
      (D-Dᴴ).toBlocks₂₂ = D-Dᴴ := by
  have hr : (R (fun _ : Unit => D.toBlocks₂₁) (fun _ => (D+Dᴴ).toBlocks₂₁) ()) =
      (D-Dᴴ).toBlocks₂₁ := by
    ext j i
    change (2 : ℂ) * D (Sum.inr j) (Sum.inl i) -
      (D (Sum.inr j) (Sum.inl i) + star (D (Sum.inl i) (Sum.inr j))) =
        D (Sum.inr j) (Sum.inl i) - star (D (Sum.inl i) (Sum.inr j))
    ring
  have h : -((D-Dᴴ).toBlocks₂₁)ᴴ = (D-Dᴴ).toBlocks₁₂ := by
    ext i j
    change -(star (D (Sum.inr j) (Sum.inl i) - star (D (Sum.inl i) (Sum.inr j)))) =
      D (Sum.inl i) (Sum.inr j) - star (D (Sum.inr j) (Sum.inl i))
    rw [star_sub, star_star, neg_sub]
  rw [hr, h, fromBlocks_toBlocks]

variable [Fintype J] [DecidableEq κ] [Fintype a] [Fintype b]

/-- Actual Takagi coordinates satisfy the hypotheses of the previously
abstract block-cancellation theorem. The only bounds left to supply are
the two position frames and the spectral gap and mass. -/
theorem head_budget (A U : Matrix κ κ ℂ) (L : κ → ℝ)
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hA : A = (U * diagonal (fun k => (L k : ℂ))) * Uᵀ)
    (D : J → Matrix κ κ ℂ) (hD : ∀ j, D j * A = A * (D j)ᵀ)
    (hp : ∀ j k, Commute (D j + (D j)ᴴ) (D k + (D k)ᴴ))
    (hs : ∀ j k, Commute (D j - (D j)ᴴ) (D k - (D k)ᴴ))
    (e : a ⊕ b ≃ κ) (δ M G : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hL : ∀ l : b, 0 ≤ L (e (Sum.inr l)))
    (hgap : ∀ (i : a) (l : b), δ ≤ L (e (Sum.inl i)) - L (e (Sum.inr l)))
    (hmass : ∑ l : b, L (e (Sum.inr l)) ^ 2 ≤ 1)
    (hpos : ∀ (i : a) (l : b), (∑ j : J, Complex.normSq
      (changed U (D j + (D j)ᴴ) e (Sum.inr l) (Sum.inl i))) ≤ M)
    (hframe : Frame (fun j => (changed U (D j + (D j)ᴴ) e).toBlocks₂₁) G) :
    let P := fun j => changed U (D j + (D j)ᴴ) e
    let S := fun j => changed U (D j - (D j)ᴴ) e
    let E := ∑ j, sqF ((changed U (D j) e).toBlocks₂₁)
    δ^2 * E ≤ (Fintype.card a : ℝ) * M ∧
    budget (fun j k => comm (momentum (S j).toBlocks₁₁) (momentum (S k).toBlocks₁₁)) ≤
      16*E^2 + 16*G*E + (∑ j, sqF (P j).toBlocks₁₁)^2 := by
  dsimp only
  let B := fun j => changed U (D j) e
  have hP (j : J) : B j + (B j)ᴴ = changed U (D j + (D j)ᴴ) e := by
    rw [change_add, change_star]
  have hS (j : J) : B j - (B j)ᴴ = changed U (D j - (D j)ᴴ) e := by
    rw [change_sub, change_star]
  have hc (i : a) (l : b) (j : J) :
      (L (e (Sum.inl i)) : ℂ) * B j (Sum.inr l) (Sum.inl i) =
        (L (e (Sum.inr l)) : ℂ) * B j (Sum.inl i) (Sum.inr l) :=
    BKLMTakagiIntertwining.coefficient (Uᴴ * D j * U) L
      (BKLMTakagiIntertwining.to_diagonal A (D j) U _ hU₁ hA (hD j)) _ _
  constructor
  · have h := BKLMPositionLeakage.leakage B (L ∘ e) δ M hδ hM hL hgap hc
      (fun i l => by simpa only [← hP, Matrix.add_apply, conjTranspose_apply] using hpos i l) hmass
    have he : (∑ j, sqF ((B j).toBlocks₂₁)) = BKLMPositionLeakage.spillSq B := by
      unfold sqF BKLMPositionLeakage.spillSq
      simp_rw [Complex.sq_norm]
      change (∑ j : J, ∑ l : b, ∑ i : a, Complex.normSq (B j (Sum.inr l) (Sum.inl i))) =
        ∑ i : a, ∑ l : b, ∑ j : J, Complex.normSq (B j (Sum.inr l) (Sum.inl i))
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset b)) (t := (Finset.univ : Finset a))]
      rw [Finset.sum_comm (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset a))]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    rw [he]
    exact h
  · have hp' (j k) : Commute (B j + (B j)ᴴ) (B k + (B k)ᴴ) := by
      rw [hP, hP]
      exact change_commute U _ _ hU₂ e (hp j k)
    have hs' (j k) : Commute (B j - (B j)ᴴ) (B k - (B k)ᴴ) := by
      rw [hS, hS]
      exact change_commute U _ _ hU₂ e (hs j k)
    simp_rw [← hP, ← hS] at *
    exact momentum_budget (fun j => (B j + (B j)ᴴ).toBlocks₁₁)
      (fun j => (B j - (B j)ᴴ).toBlocks₁₁) (fun j => (B j).toBlocks₂₁)
      (fun j => (B j + (B j)ᴴ).toBlocks₂₁) (fun j => (B j + (B j)ᴴ).toBlocks₂₂)
      (fun j => (B j - (B j)ᴴ).toBlocks₂₂) G
      (fun j k => by simpa only [pos_blocks] using hp' j k)
      (fun j k => by
        change Commute
          (fromBlocks (B j-(B j)ᴴ).toBlocks₁₁
            (-(R (fun _ : Unit => (B j).toBlocks₂₁) (fun _ => (B j+(B j)ᴴ).toBlocks₂₁) ())ᴴ)
            (R (fun _ : Unit => (B j).toBlocks₂₁) (fun _ => (B j+(B j)ᴴ).toBlocks₂₁) ())
            (B j-(B j)ᴴ).toBlocks₂₂)
          (fromBlocks (B k-(B k)ᴴ).toBlocks₁₁
            (-(R (fun _ : Unit => (B k).toBlocks₂₁) (fun _ => (B k+(B k)ᴴ).toBlocks₂₁) ())ᴴ)
            (R (fun _ : Unit => (B k).toBlocks₂₁) (fun _ => (B k+(B k)ᴴ).toBlocks₂₁) ())
            (B k-(B k)ᴴ).toBlocks₂₂)
        simpa only [skew_blocks] using hs' j k) hframe

#print axioms head_budget
end BKLMTakagiHeadCompression
