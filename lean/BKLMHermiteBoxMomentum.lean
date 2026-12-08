module

public import BKLMHermiteCoordinateAction
public import BKLMNormalizedHermiteLadder
public import BKLMHermiteKernelMatrix

@[expose] public section


open scoped BigOperators Matrix
noncomputable section
namespace BKLMHermiteBoxMomentum

open BKLMNormalizedHermiteLadder BKLMCoordinateTensorMatrix BKLMHermiteCoordinateAction
open BKLMHermiteKernelMatrix BKLMHermiteBasis BKLMHermiteTensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)

def lower1 : Matrix (Fin n) (Fin n) ℂ := fun k a =>
  if k.val + 1 = a.val then coefficient a.val else 0

def deriv (i : ι) : Matrix (ι → Fin n) (ι → Fin n) ℂ := coordinate n i (lower1 n)

def pos (i : ι) : Matrix (ι → Fin n) (ι → Fin n) ℂ := deriv n i + (deriv n i)ᴴ

def skew (i : ι) : Matrix (ι → Fin n) (ι → Fin n) ℂ := deriv n i - (deriv n i)ᴴ

theorem pos_commute (i j : ι) : Commute (pos n i) (pos n j) := by
  simp only [pos, deriv, coordinate_conjTranspose, ← coordinate_add]
  exact coordinate_commute n i j _

theorem skew_commute (i j : ι) : Commute (skew n i) (skew n j) := by
  simp only [skew, deriv, coordinate_conjTranspose, ← coordinate_sub]
  exact coordinate_commute n i j _

theorem pos_adjoint (i : ι) : (pos n i)ᴴ = pos n i := by
  simp [pos, add_comm]

theorem skew_adjoint (i : ι) : (skew n i)ᴴ = -(skew n i) := by
  simp [skew]

theorem lower1_apply (a : Fin n) (x : ℝ) :
    (∑ k : Fin n, lower1 n k a * phi1 k.val x) =
      coefficient a.val * phi1 (a.val-1) x := by
  classical
  by_cases ha : a.val = 0
  · simp [lower1, ha, coefficient]
  · let k : Fin n := ⟨a.val-1, lt_of_le_of_lt (Nat.sub_le ..) a.isLt⟩
    rw [Finset.sum_eq_single k]
    · have he : k.val + 1 = a.val := by dsimp [k]; omega
      simp [lower1, he, k]
    · intro j _ hj
      have h : j.val + 1 ≠ a.val := by
        intro hh
        apply hj
        apply Fin.ext
        dsimp [k]
        omega
      simp [lower1, h]
    · simp

theorem raise1_apply (a : Fin n) (h : a.val+1 < n) (x : ℝ) :
    (∑ k : Fin n, ((lower1 n)ᴴ) k a * phi1 k.val x) =
      coefficient (a.val+1) * phi1 (a.val+1) x := by
  classical
  let k : Fin n := ⟨a.val+1,h⟩
  rw [Finset.sum_eq_single k]
  · have he : a.val + 1 = k.val := rfl
    simp [Matrix.conjTranspose_apply, lower1, k, coefficient_real]
  · intro j _ hj
    have h' : a.val + 1 ≠ j.val := by
      intro hh
      apply hj
      apply Fin.ext
      exact hh.symm
    simp [Matrix.conjTranspose_apply, lower1, h']
  · simp

def evalBox (a : ι → Fin n) (x : ι → ℝ) : ℂ := ∏ i, phi1 (a i).val (x i)

omit [DecidableEq ι] in
theorem evalBox_eq (a : ι → Fin n) (x : ι → ℝ) :
    evalBox n a x = φ (fun i => (a i).val) x := by
  unfold evalBox phi1 φ
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.ofReal_prod]
  congr 1
  · congr 1
    unfold normFactor scal mass
    rw [Real.sqrt_prod Finset.univ (fun j _ => by positivity), Finset.prod_inv_distrib]

theorem evalBox_update (a : ι → Fin n) (i : ι) (l : Fin n) (x : ι → ℝ) :
    evalBox n (Function.update a i l) x =
      phi1 l.val (x i) * ∏ j ∈ Finset.univ.erase i, phi1 (a j).val (x j) := by
  unfold evalBox
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem derivative_action (a : ι → Fin n) (i : ι) (x : ι → ℝ) :
    HasDerivAt (fun t => evalBox n a (Function.update x i t))
      (∑ k : ι → Fin n, deriv n i k a * evalBox n k x) (x i) := by
  let R := ∏ j ∈ Finset.univ.erase i, phi1 (a j).val (x j)
  have hf (t : ℝ) : evalBox n a (Function.update x i t) = phi1 (a i).val t * R := by
    unfold evalBox
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    unfold R
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hf]
  unfold deriv
  rw [coordinate_action]
  simp_rw [evalBox_update, ← mul_assoc]
  rw [← Finset.sum_mul, lower1_apply]
  exact (phi1_deriv (a i).val (x i)).mul_const R

/-- Away from the top coordinate boundary, the sum of lowering plus its
adjoint is actual coordinate multiplication. The upward padding is exactly
the one extra mode used by the compression, not a formal substitute. -/
theorem position_action (a : ι → Fin n) (i : ι) (x : ι → ℝ) (h : (a i).val+1 < n) :
    (∑ k : ι → Fin n, pos n i k a * evalBox n k x) = (x i : ℂ) * evalBox n a x := by
  unfold pos deriv
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, coordinate_conjTranspose]
  rw [coordinate_action, coordinate_action]
  simp_rw [evalBox_update, ← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.sum_mul, lower1_apply, raise1_apply _ _ h, ← add_mul, add_comm, ← phi1_position]
  rw [mul_assoc]
  congr 1
  unfold evalBox
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

#print axioms pos_commute
#print axioms skew_commute
#print axioms evalBox_eq
#print axioms derivative_action
#print axioms position_action
end BKLMHermiteBoxMomentum
