module

public import BKLMWickJetIntegrability
public import BKLMQuadraticJetParity

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace BKLMWickJetLeibniz
open BKLMGaussianQuadraticJet BKLMThreeWickJet BKLMWickJetIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def direction (p : ℕ) (u x : E) : ℝ := jet p ⟪u,x⟫ (-‖u‖^2/2)

def tripleMoment (p q r : ℕ) (u v w : E) : ℝ :=
  ∫ x, direction p u x * direction q v x * direction r w x ∂stdGaussian E

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem scale_deriv (j : ℕ) (u x : E) (s : ℝ) :
    iteratedDeriv j (fun t : ℝ => Real.exp (s*t*⟪u,x⟫-(s*t)^2*‖u‖^2/2)) 0 =
      s^j * direction j u x := by
  let F (t : ℝ) := Real.exp (⟪u,x⟫*t+(-‖u‖^2/2)*t^2)
  have h : (fun t : ℝ => Real.exp (s*t*⟪u,x⟫-(s*t)^2*‖u‖^2/2)) =
      fun t : ℝ => F (s*t) := by
    funext t
    unfold F
    congr 1
    ring
  rw [h, iteratedDeriv_comp_const_mul (by fun_prop)]
  simp [F,direction,jet]

/-- The entire homogeneous moment polynomial on the left of the finite-jet
identity, with independent weights retained for later coefficient extraction. -/
theorem moment_polynomial (n : ℕ) (u v w : E) (a b c : ℝ) :
    (∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (j+1),
      ((n.choose j : ℝ) * (j.choose i : ℝ) * a^i * b^(j-i) * c^(n-j)) *
        tripleMoment i (j-i) (n-j) u v w) =
      jet n 0 (a*b*⟪u,v⟫ + a*c*⟪u,w⟫ + b*c*⟪v,w⟫) := by
  rw [← integral_three_jet n u v w a b c]
  let F (j i : ℕ) (x : E) :=
    ((n.choose j : ℝ) * (j.choose i : ℝ) * a^i * b^(j-i) * c^(n-j)) *
      (direction i u x * direction (j-i) v x * direction (n-j) w x)
  have hi (j i : ℕ) : Integrable (F j i) (stdGaussian E) :=
    (triple_integrable u v w i (j-i) (n-j) _ _ _).const_mul _
  simp only [tripleMoment, ← integral_const_mul]
  change (∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (j+1),
    ∫ x, F j i x ∂stdGaussian E) = _
  have hinner (j : ℕ) : (∑ i ∈ Finset.range (j+1), ∫ x, F j i x ∂stdGaussian E) =
    ∫ x, ∑ i ∈ Finset.range (j+1), F j i x ∂stdGaussian E :=
    (integral_finsetSum _ (fun i _ => hi j i)).symm
  simp_rw [hinner]
  rw [← integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hi j i))]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop), scale_deriv]
  simp_rw [scale_deriv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [F]
  ring

#print axioms scale_deriv
#print axioms moment_polynomial
end BKLMWickJetLeibniz
