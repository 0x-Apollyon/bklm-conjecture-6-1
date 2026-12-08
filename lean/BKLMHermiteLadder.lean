module

public import BKLMHermiteTensor

@[expose] public section


open Polynomial
noncomputable section
namespace BKLMHermiteLadder

open BKLMHermiteTensor BKLMHermiteMehler

theorem derivative_succ_hermite (n : ℕ) :
    derivative (hermite (n+1)) = (n+1) • hermite n := by
  induction n with
  | zero => simp [hermite_zero]
  | succ n ih =>
    rw [hermite_succ (n+1), derivative_sub, derivative_mul, derivative_X, one_mul, ih, derivative_smul]
    rw [mul_smul_comm, add_sub_assoc, ← smul_sub, ← hermite_succ, add_smul, one_smul, add_comm]
    rw [add_smul, one_smul, add_smul, one_smul]

theorem deriv_aeval_hermite (n : ℕ) (x : ℝ) :
    aeval x (derivative (hermite n)) = (n : ℝ) * H (n-1) x := by
  cases n with
  | zero => simp [hermite_zero]
  | succ n =>
    rw [derivative_succ_hermite, map_nsmul]
    simp only [Nat.succ_sub_one, H, nsmul_eq_mul, Nat.cast_succ]

theorem H_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (H n) ((n : ℝ) * H (n-1) x) x := by
  rw [← deriv_aeval_hermite]
  exact (hermite n).hasDerivAt_aeval (𝕜 := ℝ) x

theorem H_step (n : ℕ) (x : ℝ) :
    x * H n x = H (n+1) x + (n : ℝ) * H (n-1) x := by
  change x * aeval x (hermite n) = aeval x (hermite (n+1)) + _
  rw [hermite_succ, map_sub, map_mul, aeval_X, deriv_aeval_hermite]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mode_update (a : ι → ℕ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    mode a (Function.update x i t) =
    H (a i) t * ∏ j ∈ Finset.univ.erase i, H (a j) (x j) := by
  unfold mode
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Directional differentiation in any single coordinate of an actual
Hermite tensor product lowers that Hermite coordinate with exact coefficient. -/
theorem mode_hasDerivAt (a : ι → ℕ) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => mode a (Function.update x i t))
      ((a i : ℝ) * mode (Function.update a i (a i-1)) x) (x i) := by
  simp_rw [mode_update]
  have hp := (H_hasDerivAt (a i) (x i)).mul_const
    (∏ j ∈ Finset.univ.erase i, H (a j) (x j))
  have hm : mode (Function.update a i (a i-1)) x =
      H (a i-1) (x i) * ∏ j ∈ Finset.univ.erase i, H (a j) (x j) := by
    unfold mode
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hcoeff : (a i : ℝ) * mode (Function.update a i (a i-1)) x =
      (a i : ℝ) * H (a i-1) (x i) *
        (∏ j ∈ Finset.univ.erase i, H (a j) (x j)) := by
    rw [hm]
    ring
  rw [hcoeff]
  exact hp

#print axioms derivative_succ_hermite
#print axioms H_hasDerivAt
#print axioms H_step
#print axioms mode_hasDerivAt
end BKLMHermiteLadder
