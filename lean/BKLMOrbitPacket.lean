module

public import BKLMOrbitInnovation

@[expose] public section


open scoped RealInnerProductSpace
noncomputable section
namespace BKLMOrbitPacket
open BKLMOrbitInnovation
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

def unitLine (R : V →ₗ[ℝ] V) (x : V) : V := first (fixed R x)
def unitPlane₁ (R : V →ₗ[ℝ] V) (x : V) : V := first (moving R x)
def unitPlane₂ (R : V →ₗ[ℝ] V) (x : V) : V := second R (moving R x)

theorem fixed_moving_rotate_ortho (R : V →ₗ[ℝ] V) (h3 : ∀ v, R (R (R v)) = v)
    (hI : ∀ v w, ⟪R v, R w⟫ = ⟪v,w⟫) (x : V) :
    ⟪fixed R x, R (moving R x)⟫ = 0 := by
  have he := hI (fixed R x) (moving R x)
  rw [fixed_rotate R h3, fixed_moving_ortho R h3 hI] at he
  exact he

theorem line_ortho (R : V →ₗ[ℝ] V) (h3 : ∀ v, R (R (R v)) = v)
    (hI : ∀ v w, ⟪R v, R w⟫ = ⟪v,w⟫) (x : V) :
    ⟪unitLine R x, unitPlane₁ R x⟫ = 0 ∧ ⟪unitLine R x, unitPlane₂ R x⟫ = 0 := by
  constructor
  · simp only [unitLine, unitPlane₁, first, real_inner_smul_left, real_inner_smul_right,
      fixed_moving_ortho R h3 hI, mul_zero]
  · simp only [unitLine, unitPlane₂, first, second, real_inner_smul_left, real_inner_smul_right,
      inner_add_right, fixed_moving_ortho R h3 hI, fixed_moving_rotate_ortho R h3 hI, mul_zero, add_zero]

theorem normalize_remainder (v : V) : ‖v - ‖v‖ • first v‖ = 0 := by
  by_cases h : ‖v‖ = 0
  · simp [h]
  · rw [first, smul_smul, mul_inv_cancel₀ h, one_smul, sub_self, norm_zero]

theorem reconstruction (R : V →ₗ[ℝ] V) (x : V) :
    ‖x - (‖fixed R x‖ • unitLine R x + ‖moving R x‖ • unitPlane₁ R x)‖ = 0 := by
  have eq : x - (‖fixed R x‖ • unitLine R x + ‖moving R x‖ • unitPlane₁ R x) =
      (fixed R x - ‖fixed R x‖ • unitLine R x) +
        (moving R x - ‖moving R x‖ • unitPlane₁ R x) := by
    unfold moving
    abel
  apply le_antisymm _ (norm_nonneg _)
  rw [eq]
  have h := norm_add_le (fixed R x - ‖fixed R x‖ • unitLine R x)
    (moving R x - ‖moving R x‖ • unitPlane₁ R x)
  rw [unitLine, unitPlane₁, normalize_remainder, normalize_remainder, add_zero] at h
  exact h

theorem line_rotate (R : V →ₗ[ℝ] V) (h3 : ∀ v, R (R (R v)) = v) (x : V) :
    R (unitLine R x) = unitLine R x := by
  rw [unitLine, first, map_smul, fixed_rotate R h3]

theorem line_unit (R : V →ₗ[ℝ] V) (x : V) (hx : 0 < ‖fixed R x‖) :
    ⟪unitLine R x, unitLine R x⟫ = 1 := by
  rw [unitLine, first, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

theorem line_inactive (R : V →ₗ[ℝ] V) (x : V) (hx : ‖fixed R x‖ = 0) :
    unitLine R x = 0 := by simp [unitLine, first, hx]

theorem plane_inactive (R : V →ₗ[ℝ] V) (x : V) (hx : ‖moving R x‖ = 0) :
    unitPlane₁ R x = 0 ∧ unitPlane₂ R x = 0 := by
  simp [unitPlane₁, unitPlane₂, first, second, hx]

/-- Pairing with each orbit slot vanishes if the test annihilates the
actual three-element orbit. Used after subtracting older blocks. -/
theorem orthogonal_to_packet (R : V →ₗ[ℝ] V) (x y : V)
    (h₀ : ⟪x,y⟫ = 0) (h₁ : ⟪R x,y⟫ = 0) (h₂ : ⟪R (R x),y⟫ = 0)
    (h3 : ∀ v, R (R (R v)) = v) :
    ⟪unitLine R x,y⟫ = 0 ∧ ⟪unitPlane₁ R x,y⟫ = 0 ∧ ⟪unitPlane₂ R x,y⟫ = 0 := by
  have hs : ⟪fixed R x,y⟫ = 0 := by
    simp [fixed, real_inner_smul_left, inner_add_left, h₀, h₁, h₂]
  have hu : ⟪moving R x,y⟫ = 0 := by rw [moving, inner_sub_left, h₀, hs, sub_self]
  have hur : ⟪R (moving R x),y⟫ = 0 := by
    rw [moving, map_sub, fixed_rotate R h3, inner_sub_left, h₁, hs, sub_self]
  simp [unitLine, unitPlane₁, unitPlane₂, first, second, real_inner_smul_left, inner_add_left, hs, hu, hur]

#print axioms line_ortho
#print axioms reconstruction
#print axioms orthogonal_to_packet
end BKLMOrbitPacket
