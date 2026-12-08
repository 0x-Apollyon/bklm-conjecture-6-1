module

public import BKLMWickJetLeibniz
public import BKLMWickMonomial

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace BKLMWickMomentCoeff
open BKLMWickJetLeibniz BKLMWickMonomial BKLMQuadraticJetParity
open MvPolynomial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def momentPoly (n : ℕ) (u v w : E) : MvPolynomial (Fin 3) ℝ :=
  ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (j+1),
    monomial (exponents i (j-i) (n-j))
      ((n.choose j : ℝ) * (j.choose i : ℝ) * tripleMoment i (j-i) (n-j) u v w)

def pairPoly (u v w : E) : MvPolynomial (Fin 3) ℝ :=
  monomial (exponents 1 1 0) ⟪u,v⟫ +
    monomial (exponents 1 0 1) ⟪u,w⟫ + monomial (exponents 0 1 1) ⟪v,w⟫

theorem momentPoly_eval (n : ℕ) (u v w : E) (x : Fin 3 → ℝ) :
    eval x (momentPoly n u v w) =
      BKLMGaussianQuadraticJet.jet n 0
        (x 0*x 1*⟪u,v⟫ + x 0*x 2*⟪u,w⟫ + x 1*x 2*⟪v,w⟫) := by
  rw [← moment_polynomial]
  simp only [momentPoly, map_sum, eval_three]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pairPoly_eval (u v w : E) (x : Fin 3 → ℝ) :
    eval x (pairPoly u v w) =
        x 0*x 1*⟪u,v⟫ + x 0*x 2*⟪u,w⟫ + x 1*x 2*⟪v,w⟫ := by
  simp only [pairPoly, map_add, eval_three, pow_one, pow_zero, mul_one]
  ring

theorem momentPoly_odd (n : ℕ) (u v w : E) : momentPoly (2*n+1) u v w = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [momentPoly_eval, jet_odd, map_zero]

theorem momentPoly_even (n : ℕ) (u v w : E) :
    momentPoly (2*n) u v w =
      C (((2*n).factorial : ℝ) / (n.factorial : ℝ)) * pairPoly u v w ^ n := by
  apply MvPolynomial.funext
  intro x
  rw [momentPoly_eval, jet_even, map_mul, eval_C, map_pow, pairPoly_eval]

omit [BorelSpace E] in
theorem coeff_momentPoly (p q r : ℕ) (u v w : E) :
    (momentPoly (p+q+r) u v w).coeff (exponents p q r) =
      ((p+q+r).choose (p+q) : ℝ) * ((p+q).choose p : ℝ) * tripleMoment p q r u v w := by
  simp only [momentPoly, coeff_sum, coeff_monomial, exponents_eq_iff]
  rw [Finset.sum_eq_single_of_mem (p+q) (by simp)]
  · rw [Finset.sum_eq_single_of_mem p (by simp)]
    · simp
    · intro i _ hi
      simp [hi]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro i hi
    have hil : i ≤ j := by simpa using hi
    split_ifs with h
    · exact False.elim (hj (by omega))
    · rfl

theorem tripleMoment_odd (p q r : ℕ) (u v w : E)
    (h : ∃ n, p+q+r = 2*n+1) : tripleMoment p q r u v w = 0 := by
  have hm := coeff_momentPoly p q r u v w
  obtain ⟨n, hn⟩ := h
  have hh := momentPoly_odd n u v w
  rw [← hn] at hh
  rw [hh, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hm
  have h₁ : ((p+q+r).choose (p+q) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h₂ : ((p+q).choose p : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  exact (mul_eq_zero.mp hm.symm).resolve_left (mul_ne_zero h₁ h₂)

#print axioms momentPoly_even
#print axioms coeff_momentPoly
#print axioms tripleMoment_odd
end BKLMWickMomentCoeff
