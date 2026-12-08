module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section


open Matrix

namespace BKLMCompression

variable {a b : Type*} [Fintype a] [Fintype b]

/-- Top-left block of a commuting pair. -/
theorem corner_eq (A B : Matrix a a ℂ) (F G : Matrix a b ℂ)
    (X Y : Matrix b a ℂ) (D E : Matrix b b ℂ)
    (h : Commute (fromBlocks A F X D) (fromBlocks B G Y E)) :
    A*B + F*Y = B*A + G*X := by
  have h' := h.eq
  rw [fromBlocks_multiply, fromBlocks_multiply] at h'
  exact congrArg Matrix.toBlocks₁₁ h'

/-- The large position leakage terms cancel exactly, since the full
position operators commute. -/
theorem position_cancel (C D : Matrix a a ℂ)
    (X Y : Matrix b a ℂ) (F G : Matrix b b ℂ)
    (h : Commute (fromBlocks C Xᴴ X F) (fromBlocks D Yᴴ Y G)) :
    Xᴴ*Y - Yᴴ*X = -(C*D-D*C) := by
  have e := corner_eq C D Xᴴ Yᴴ X Y F G h
  calc
    Xᴴ*Y - Yᴴ*X = (C*D+Xᴴ*Y)-(D*C+Yᴴ*X)-(C*D-D*C) := by abel
    _ = _ := by rw [e, sub_self, zero_sub]

/-- The analogous identity for two skew-adjoint commuting momenta. -/
theorem skew_cancel (C D : Matrix a a ℂ)
    (X Y : Matrix b a ℂ) (F G : Matrix b b ℂ)
    (h : Commute (fromBlocks C (-Xᴴ) X F) (fromBlocks D (-Yᴴ) Y G)) :
    C*D - D*C = Xᴴ*Y - Yᴴ*X := by
  have e := corner_eq C D (-Xᴴ) (-Yᴴ) X Y F G h
  simp only [Matrix.neg_mul] at e
  calc
    C*D - D*C = (C*D + -(Xᴴ*Y))-(D*C + -(Yᴴ*X))+(Xᴴ*Y-Yᴴ*X) := by abel
    _ = _ := by rw [e, sub_self, zero_add]

/-- A positive Schmidt gap converts derivative spillover into a
bounded position matrix entry. -/
theorem schmidt_gap_entry {ell μ : ℝ} {v w : ℂ}
    (hell : μ < ell) (hμ : 0 < μ)
    (h : w = v + (↑(ell/μ) : ℂ) * star v) :
    (ell-μ) * ‖v‖ ≤ μ * ‖w‖ := by
  have huv : ‖(↑(ell/μ) : ℂ) * star v‖ = (ell/μ) * ‖v‖ := by
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
    exact div_pos (hμ.trans hell) hμ
  have he : (↑(ell/μ) : ℂ) * star v = w + -v := by rw [h]; abel
  have hh := norm_add_le w (-v)
  rw [← he, huv, norm_neg] at hh
  have hm := mul_le_mul_of_nonneg_left hh hμ.le
  have hmul : μ * (ell / μ) = ell := by field_simp
  rw [← mul_assoc, hmul] at hm
  nlinarith

#print axioms corner_eq
#print axioms position_cancel
#print axioms skew_cancel
#print axioms schmidt_gap_entry

end BKLMCompression
