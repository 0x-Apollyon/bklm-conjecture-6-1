module

public import BKLMGradeOnePlane
public import BKLMOrbitActiveMask

@[expose] public section


open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
namespace BKLMCanonicalGradeOne
open BKLMActualRoleBlocks BKLMOrbitPacket BKLMOrbitActiveMask
open BKLMWickGaugedRoleCovariance BKLMRolePolynomialPhase BKLMOrbitInnovation BKLMOrbitOptionalProjection BKLMActualOrbitCovariance

def delta (s t : Fin 3) : ℝ := if s = t then 1 else 0

/-- The projected moving part of the transposed role rotation. The line
coordinate is padded later by a common independent Gaussian. -/
def moving (r s j : Fin 3) : ℝ := if s = 0 ∨ j = 0 then 0 else roleTurn r j s

/-- Coefficients of the independent shared base, shared residual and rotating
residual, in that order. Each seed has the standard three-dimensional law. -/
def coeff (r s : Fin 3) (b j : Fin 3) : ℝ :=
  ![fun j => Real.sqrt (1/12) * delta s j,
    fun j => (if s=0 then Real.sqrt (11/12) else Real.sqrt (5/12)) * delta s j,
    fun j => Real.sqrt (1/2) * moving r s j] b j

theorem moving_identity (r l s t : Fin 3) (hs : s ≠ 0) (ht : t ≠ 0) :
    (1/2 : ℝ) * (delta s t + ∑ j, moving r s j * moving l t j) =
      rho r l * ∑ j, roleTurn r s j * roleTurn l t j := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases r <;> fin_cases l <;> fin_cases s <;> fin_cases t <;>
    simp (config := {decide := true}) [delta, moving, roleTurn, turn, rho,
      Fin.sum_univ_three, Matrix.cons_val_two] at hs ht ⊢
  all_goals nlinarith [h]

theorem covariance_active (r l s t : Fin 3) (hs : s ≠ 0) (ht : t ≠ 0) :
    (∑ b, ∑ j, coeff r s b j * coeff l t b j) =
      rho r l * ∑ j, roleTurn r s j * roleTurn l t j := by
  rw [← moving_identity r l s t hs ht]
  have h₁ := Real.sq_sqrt (show (0:ℝ) ≤ 1/12 by norm_num)
  have h₂ := Real.sq_sqrt (show (0:ℝ) ≤ 5/12 by norm_num)
  have h₃ := Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  simp only [Fin.sum_univ_three (f := fun b => ∑ j, coeff r s b j * coeff l t b j)]
  have hzero (a b j : Fin 3) : coeff a b 0 j = Real.sqrt (1/12) * delta b j := rfl
  have hone (a b j : Fin 3) (hb : b ≠ 0) :
      coeff a b 1 j = Real.sqrt (5/12) * delta b j := by simp [coeff, hb]
  have htwo (a b j : Fin 3) : coeff a b 2 j = Real.sqrt (1/2) * moving a b j := rfl
  simp only [hzero, hone _ _ _ hs, hone _ _ _ ht, htwo]
  simp only [show ∀ (q a b : ℝ), q * a * (q * b) = q^2 * (a*b) by intros; ring,
    h₁,h₂,h₃]
  have h (j : Fin 3) : delta s j * delta t j = if j = s then delta s t else 0 := by
    by_cases e : j = s
    · subst j
      simp [delta, eq_comm]
    · simp [delta, e, Ne.symm e]
  simp_rw [h]
  simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

#print axioms moving_identity
#print axioms covariance_active
end BKLMCanonicalGradeOne
