module

public import BKLMGaussianQuadraticJet

@[expose] public section


noncomputable section
namespace BKLMQuadraticJetParity
open BKLMGaussianQuadraticJet

theorem quadratic_deriv (c : ℝ) :
    deriv (fun t : ℝ => Real.exp (c*t^2)) = fun t => (2*c)*(t*Real.exp (c*t^2)) := by
  funext t
  have h := (((hasDerivAt_pow 2 t).const_mul c).exp).deriv
  rw [h]
  push_cast
  ring

theorem jet_zero (c : ℝ) : jet 0 0 c = 1 := by simp [jet]

theorem jet_one (c : ℝ) : jet 1 0 c = 0 := by
  simp only [jet, zero_mul, zero_add, iteratedDeriv_one, quadratic_deriv, mul_zero]

theorem jet_step (n : ℕ) (c : ℝ) :
    jet (n+2) 0 c = (2*c) * (n+1 : ℝ) * jet n 0 c := by
  simp only [jet, zero_mul, zero_add]
  rw [iteratedDeriv_succ', quadratic_deriv, iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_fun_id_zero]
  have hmem : 1 ∈ Finset.range (n + 1 + 1) := by simp
  rw [Finset.sum_eq_single_of_mem 1 hmem]
  · simp [mul_assoc]
  · intro j _ hj
    simp [hj]

theorem jet_odd (n : ℕ) (c : ℝ) : jet (2*n+1) 0 c = 0 := by
  induction n with
  | zero => simpa using jet_one c
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, jet_step, ih, mul_zero]

theorem jet_even (n : ℕ) (c : ℝ) :
    jet (2*n) 0 c = (((2*n).factorial : ℕ) : ℝ) / (n.factorial : ℝ) * c^n := by
  induction n with
  | zero => simp [jet_zero]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega, jet_step, ih, Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ]
    push_cast
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn, hf]
    ring

#print axioms jet_step
#print axioms jet_odd
#print axioms jet_even
end BKLMQuadraticJetParity
