module

public import BKLMActualRoleBlocks

@[expose] public section


open scoped RealInnerProductSpace
noncomputable section
namespace BKLMOrbitActiveMask
open BKLMOrbitCountable BKLMOrbitOptionalProjection BKLMActualRoleBlocks
open BKLMOrbitInnovation BKLMOrbitPacket
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem turn_separates (r s j : Fin 3)
    (h : (s = 0 ∧ j ≠ 0) ∨ (s ≠ 0 ∧ j = 0)) : roleTurn r s j = 0 := by
  fin_cases r <;> fin_cases s <;> fin_cases j <;>
    norm_num [roleTurn, turn, Fin.sum_univ_three, Matrix.cons_val_two] at *

theorem plane_slots_together (R : V →ₗ[ℝ] V) (h3 : ∀ v, R (R (R v)) = v)
    (hI : ∀ v w, ⟪R v,R w⟫ = ⟪v,w⟫) (v : V) :
    (packet R v 1 = 0 ∧ packet R v 2 = 0) ∨
      (⟪packet R v 1, packet R v 1⟫ = 1 ∧ ⟪packet R v 2, packet R v 2⟫ = 1) := by
  by_cases h : ‖moving R v‖ = 0
  · exact Or.inl (plane_inactive R v h)
  · have hu : 0 < ‖moving R v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    obtain ⟨h₁,_,h₂⟩ := plane_gram R hI _ (moving_cycle R h3 v) hu
    exact Or.inr ⟨h₁,h₂⟩

/-- For a real active readout the inactive coordinates of the full-size
latent Gaussian block do not affect its covariance. -/
theorem active_dot (R : V →ₗ[ℝ] V) (h3 : ∀ v, R (R (R v)) = v)
    (hI : ∀ v w, ⟪R v,R w⟫ = ⟪v,w⟫) (v : V)
    (r l s t : Fin 3) (hs : ⟪packet R v s,packet R v s⟫ = 1) :
    (∑ j, (roleTurn r s j * roleTurn l t j) * ⟪packet R v j,packet R v j⟫) =
      ∑ j, roleTurn r s j * roleTurn l t j := by
  have ho := packet_ortho R h3 hI v
  have hp := plane_slots_together R h3 hI v
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases ho.2 j with hj | hj
  · have hz : roleTurn r s j = 0 := by
      by_cases h : s = 0
      · have hne : j ≠ 0 := by
          intro h'
          have he : packet R v s = 0 := by rw [h, ← h']; exact hj
          rw [he, inner_zero_left] at hs
          norm_num at hs
        exact turn_separates r s j (Or.inl ⟨h,hne⟩)
      · by_cases h' : j = 0
        · exact turn_separates r s j (Or.inr ⟨h,h'⟩)
        · exfalso
          have hcases (l : Fin 3) (hl : l ≠ 0) : l = 1 ∨ l = 2 := by
            fin_cases l <;> simp_all
          rcases hp with hp | hp
          · rcases hcases s h with e | e
            · rw [e,hp.1,inner_zero_left] at hs
              norm_num at hs
            · rw [e,hp.2,inner_zero_left] at hs
              norm_num at hs
          · rcases hcases j h' with e | e
            · rw [← e,hj,inner_zero_left] at hp
              exact zero_ne_one hp.1
            · rw [← e,hj,inner_zero_left] at hp
              exact zero_ne_one hp.2
    simp [hz]
  · rw [hj, mul_one]

#print axioms active_dot
end BKLMOrbitActiveMask
