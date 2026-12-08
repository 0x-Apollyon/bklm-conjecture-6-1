module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace BKLMWickMonomial
open MvPolynomial

def exponents (p q r : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r

@[simp] theorem at0 (p q r : ℕ) : exponents p q r 0 = p := by simp [exponents]
@[simp] theorem at1 (p q r : ℕ) : exponents p q r 1 = q := by simp [exponents]
@[simp] theorem at2 (p q r : ℕ) : exponents p q r 2 = r := by simp [exponents]

theorem exponents_eq_iff {p q r a b c : ℕ} :
    exponents p q r = exponents a b c ↔ p = a ∧ q = b ∧ r = c := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun s : Fin 3 →₀ ℕ => s 0) h,
      by simpa using congrArg (fun s : Fin 3 →₀ ℕ => s 1) h,
      by simpa using congrArg (fun s : Fin 3 →₀ ℕ => s 2) h⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem eval_three (x : Fin 3 → ℝ) (p q r : ℕ) (a : ℝ) :
    eval x (monomial (exponents p q r) a) = a * x 0^p * x 1^q * x 2^r := by
  simp [exponents, monomial_add_single, ← C_mul_X_pow_eq_monomial]

/-- The three mixed monomials in the joint Gaussian generating function
encode a unique admissible number of edges for each pair of roles. -/
theorem mixed_injective {i j k i' j' k' : ℕ}
    (h : exponents (i+j) (i+k) (j+k) = exponents (i'+j') (i'+k') (j'+k')) :
    i = i' ∧ j = j' ∧ k = k' := by
  obtain ⟨h₁,h₂,h₃⟩ := exponents_eq_iff.mp h
  omega

theorem mixed_degree {i j k : ℕ} :
    (i+j) + (i+k) + (j+k) = 2 * (i+j+k) := by omega

#print axioms eval_three
#print axioms mixed_injective
end BKLMWickMonomial
