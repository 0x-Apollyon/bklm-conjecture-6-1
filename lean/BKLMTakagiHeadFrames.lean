module

public import BKLMTakagiHeadCompression
public import BKLMPositionDirectionalFrame

@[expose] public section


open Matrix WithLp
open scoped Matrix InnerProductSpace
noncomputable section
namespace BKLMTakagiHeadFrames
open BKLMMomentumFrobenius BKLMMomentumFrameBudget

variable {a b J : Type*} [Fintype a] [Fintype b] [Fintype J]

theorem each_head_frame (P : J → Matrix (a ⊕ b) (a ⊕ b) ℂ)
    (M : ℝ) (hM : 0 ≤ M)
    (hdir : ∀ (i : a) (v : J → ℂ),
      (∑ l : a ⊕ b, ‖∑ j, v j * P j l (Sum.inl i)‖^2) ≤ M * ∑ j, ‖v j‖^2)
    (i : a) (z : a ⊕ b → ℂ) :
    (∑ j, ‖∑ l : a ⊕ b, star (P j l (Sum.inl i)) * z l‖^2) ≤
      M * ∑ l, ‖z l‖^2 := by
  let X (j : J) : EuclideanSpace ℂ (a ⊕ b) := toLp 2 (fun l => P j l (Sum.inl i))
  let Z : EuclideanSpace ℂ (a ⊕ b) := toLp 2 z
  have h (v : J → ℂ) : ‖∑ j, v j • X j‖^2 ≤ M * ∑ j, ‖v j‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [X, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp, smul_eq_mul] using hdir i v
  have hf := BKLMPositionDirectionalFrame.directional_frame X M hM h Z
  rw [EuclideanSpace.norm_sq_eq] at hf
  simp only [EuclideanSpace.inner_eq_star_dotProduct, X, Z] at hf
  have he (j : J) : (∑ l : a ⊕ b, star (P j l (Sum.inl i)) * z l) =
      star (dotProduct (fun l => P j l (Sum.inl i)) (star z)) := by
    let w : a ⊕ b → ℂ := fun l => P j l (Sum.inl i)
    change dotProduct (star w) z = star (dotProduct w (star z))
    exact (star_dotProduct w z).trans (congrArg star (dotProduct_comm _ _))
  simp_rw [he, norm_star] 
  exact hf

theorem each_entry (P : J → Matrix (a ⊕ b) (a ⊕ b) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hdir : ∀ (i : a) (v : J → ℂ),
      (∑ l : a ⊕ b, ‖∑ j, v j * P j l (Sum.inl i)‖^2) ≤ M * ∑ j, ‖v j‖^2)
    (i : a) (l : a ⊕ b) :
    ∑ j, Complex.normSq (P j l (Sum.inl i)) ≤ M := by
  classical
  have h := each_head_frame P M hM hdir i (Pi.single (M := fun _ : a ⊕ b => ℂ) l 1)
  have he (j : J) :
      (∑ k : a ⊕ b, star (P j k (Sum.inl i)) * Pi.single (M := fun _ : a ⊕ b => ℂ) l 1 k) =
        star (P j l (Sum.inl i)) := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  simp only [he, norm_star] at h
  have hs : (∑ k : a ⊕ b, ‖Pi.single (M := fun _ : a ⊕ b => ℂ) l 1 k‖^2) = 1 := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  rw [hs, mul_one] at h
  simpa only [Complex.sq_norm] using h

theorem outside_frame (P : J → Matrix (a ⊕ b) (a ⊕ b) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hdir : ∀ (i : a) (v : J → ℂ),
      (∑ l : a ⊕ b, ‖∑ j, v j * P j l (Sum.inl i)‖^2) ≤ M * ∑ j, ‖v j‖^2) :
    Frame (fun j => (P j).toBlocks₂₁) ((Fintype.card a : ℝ) * M) := by
  intro u
  have h (i : a) := each_head_frame P M hM hdir i (Sum.elim (fun _ => 0) u)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero,
    norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_add] at h
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : a, M * ∑ l : b, ‖u l‖^2 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [mul_assoc]

theorem inside_frob (P : J → Matrix (a ⊕ b) (a ⊕ b) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hdir : ∀ (i : a) (v : J → ℂ),
      (∑ l : a ⊕ b, ‖∑ j, v j * P j l (Sum.inl i)‖^2) ≤ M * ∑ j, ‖v j‖^2) :
    ∑ j, sqF (P j).toBlocks₁₁ ≤ (Fintype.card a : ℝ)^2 * M := by
  unfold sqF
  simp_rw [Complex.sq_norm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset a))]
  have h (l : a) : ∑ j : J, ∑ i : a, Complex.normSq (P j (Sum.inl l) (Sum.inl i)) ≤
      ∑ _ : a, M := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => each_entry P M hM hdir i (Sum.inl l)
  calc
    _ ≤ ∑ _ : a, ∑ _ : a, M := Finset.sum_le_sum fun l _ => h l
    _ = _ := by simp [pow_two, mul_assoc]

#print axioms each_head_frame
#print axioms each_entry
#print axioms outside_frame
#print axioms inside_frob
end BKLMTakagiHeadFrames
