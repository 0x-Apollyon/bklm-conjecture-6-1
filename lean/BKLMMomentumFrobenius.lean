module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic

@[expose] public section


open scoped BigOperators Matrix
noncomputable section
namespace BKLMMomentumFrobenius

def sqF {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a b ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖^2

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

theorem sqF_nonneg (A : Matrix a b ℂ) : 0 ≤ sqF A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqF_star (A : Matrix a b ℂ) : sqF Aᴴ = sqF A := by
  unfold sqF
  simp only [Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

theorem sqF_smul (r : ℂ) (A : Matrix a b ℂ) : sqF (r • A) = ‖r‖^2 * sqF A := by
  unfold sqF
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem sqF_add (A B : Matrix a b ℂ) : sqF (A+B) ≤ 2*(sqF A + sqF B) := by
  unfold sqF
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h := norm_add_le (A i j) (B i j)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  change ‖A i j + B i j‖^2 ≤ _
  nlinarith only [h', sq_nonneg (‖A i j‖ - ‖B i j‖)]

theorem sqF_neg (A : Matrix a b ℂ) : sqF (-A) = sqF A := by
  unfold sqF
  simp only [Matrix.neg_apply, norm_neg]

theorem sqF_sub (A B : Matrix a b ℂ) : sqF (A-B) ≤ 2*(sqF A + sqF B) := by
  rw [sub_eq_add_neg]
  have h := sqF_add A (-B)
  rwa [sqF_neg] at h

theorem sqF_mul (A : Matrix a b ℂ) (B : Matrix b c ℂ) : sqF (A*B) ≤ sqF A * sqF B := by
  classical
  have h (i : a) (j : c) : ‖(A*B) i j‖^2 ≤
      (∑ k : b, ‖A i k‖^2) * (∑ k : b, ‖B k j‖^2) := by
    rw [Matrix.mul_apply]
    have h1 : ‖∑ k : b, A i k * B k j‖ ≤ ∑ k : b, ‖A i k‖ * ‖B k j‖ := by
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun k : b => A i k * B k j)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖))
  unfold sqF
  calc
    _ ≤ ∑ i : a, ∑ j : c, (∑ k : b, ‖A i k‖^2) * (∑ k : b, ‖B k j‖^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by
      simp only [← Finset.mul_sum]
      rw [show (∑ j : c, ∑ k : b, ‖B k j‖^2) = ∑ k : b, ∑ j : c, ‖B k j‖^2 from Finset.sum_comm,
        Finset.sum_mul]

#print axioms sqF_mul
#print axioms sqF_add
end BKLMMomentumFrobenius
