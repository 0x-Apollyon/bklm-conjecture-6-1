module

public import BKLMHermiteMehler

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace BKLMGaussianQuadraticJet
open BKLMHermiteMehler

def jet (n : ℕ) (x c : ℝ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => Real.exp (x*t+c*t^2)) 0

theorem jet_eq_sum (n : ℕ) (x c : ℝ) :
    jet n x c = ∑ i ∈ Finset.range (n+1),
      ((n.choose i : ℝ) * iteratedDeriv i (fun t : ℝ => Real.exp (c*t^2)) 0) * x^(n-i) := by
  let f := fun t : ℝ => Real.exp (c*t^2)
  have he : (fun t : ℝ => Real.exp (x*t+c*t^2)) = fun t : ℝ => f t * Real.exp (x*t) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    simp [add_comm]
  unfold jet
  rw [he, iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  have hl (j : ℕ) : iteratedDeriv j (fun t : ℝ => Real.exp (x*t)) 0 = x^j := by
    rw [iteratedDeriv_comp_const_mul (by fun_prop : ContDiff ℝ j Real.exp)]
    have h : iteratedDeriv j Real.exp = Real.exp := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
    simp [h]
  simp only [f, hl]

theorem jet_integrable (n : ℕ) (m c : ℝ) (v : ℝ≥0) :
    Integrable (fun x => jet n x c) (gaussianReal m v) := by
  simp_rw [jet_eq_sum]
  exact integrable_finsetSum _ fun i _ => (pow_integrable m v (n-i)).const_mul _

/-- Gaussian integration of a finite quadratic exponential jet. Its proof
integrates only polynomials, never a derivative under an integral. -/
theorem integral_jet (n : ℕ) (m c : ℝ) (v : ℝ≥0) :
    (∫ x, jet n x c ∂gaussianReal m v) = jet n m (c+(v:ℝ)/2) := by
  let f := fun t : ℝ => Real.exp (c*t^2)
  let μ := gaussianReal m v
  have mg : mgf id μ = fun t => Real.exp (m*t + (v:ℝ)*t^2/2) := mgf_id_gaussianReal
  have hm : (fun t : ℝ => Real.exp (m*t + (c+(v:ℝ)/2)*t^2)) =
      fun t => f t * mgf id μ t := by
    rw [mg]
    ext t
    dsimp [f]
    rw [← Real.exp_add]
    congr 1
    ring
  have hd : ContDiff ℝ n (mgf id μ) := by rw [mg]; fun_prop
  conv_lhs => simp only [jet_eq_sum]
  rw [integral_finsetSum _ (fun i _ => (pow_integrable m v (n-i)).const_mul _)]
  simp_rw [integral_const_mul]
  unfold jet
  rw [hm, iteratedDeriv_fun_mul (by fun_prop) hd.contDiffAt]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_mgf_zero (by simp [μ])]
  rfl

#print axioms jet_eq_sum
#print axioms integral_jet
end BKLMGaussianQuadraticJet
