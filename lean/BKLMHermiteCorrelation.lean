module

public import BKLMHermiteTensor

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

noncomputable section
namespace BKLMHermiteCorrelation

open BKLMHermiteMehler BKLMHermiteOrthogonal BKLMHermiteTensor

variable {ι : Type*} [Fintype ι]

theorem integrable_mode_mul (a b : ι → ℕ) :
    Integrable (fun x => mode a x * mode b x) (law ι) := by
  unfold mode law
  simp_rw [← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun i => by
    simpa using polynomial_integrable (hpoly (a i) * hpoly (b i)) 0 1)

theorem integrable_refresh (a : ι → ℕ) (x : ι → ℝ) (r s : ℝ) :
    Integrable (fun y => mode a (fun i => r*x i+s*y i)) (law ι) := by
  unfold mode law
  apply Integrable.fintype_prod (f := fun i z => H (a i) (r*x i+s*z))
  intro i
  let p := (hpoly (a i)).comp (Polynomial.C (r*x i) + Polynomial.C s * Polynomial.X)
  have he : (fun z => p.eval z) = fun z => H (a i) (r*x i+s*z) := by
    funext z
    dsimp only [p]
    rw [Polynomial.eval_comp, eval_hpoly]
    congr 1
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [← he]
  exact polynomial_integrable p 0 1


def series (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) (x : ι → ℝ) : ℂ :=
  ∑ a ∈ t, c a * (mode a x : ℂ)

/-- Exact diagonal quadratic form for a finite complex Hermite expansion
under the actual Gaussian Mehler average. -/
theorem correlation (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) (r s : ℝ)
    (hs : r^2+s^2=1) :
    (∫ x, series t c x *
      conj (∫ y, series t c (fun i => r*x i+s*y i) ∂law ι) ∂law ι) =
    ∑ a ∈ t, (r : ℂ)^degree a * (Complex.normSq (c a) : ℂ) *
      (∏ i, ((a i).factorial : ℂ)) := by
  classical
  have hinner (x : ι → ℝ) :
      (∫ y, series t c (fun i => r*x i+s*y i) ∂law ι) =
      ∑ a ∈ t, (c a * (r : ℂ)^degree a) * (mode a x : ℂ) := by
    unfold series
    rw [integral_finsetSum _ (fun a _ => (integrable_refresh a x r s).ofReal.const_mul _)]
    simp only [integral_const_mul, integral_complex_ofReal, mehler_mode _ _ _ _ hs,
      Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
  have hrearr (x : ι → ℝ) :
      series t c x * conj (∫ y, series t c (fun i => r*x i+s*y i) ∂law ι) =
      ∑ a ∈ t, ∑ b ∈ t,
        (c a * conj (c b) * (r : ℂ)^degree b) *
          ((mode a x * mode b x : ℝ) : ℂ) := by
    rw [hinner]
    simp only [series, map_sum, map_mul, map_pow, Complex.conj_ofReal, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Complex.ofReal_mul]
    ring
  have hint (a b : ι → ℕ) :
      Integrable (fun x => (c a * conj (c b) * (r : ℂ)^degree b) *
        ((mode a x * mode b x : ℝ) : ℂ)) (law ι) :=
    (integrable_mode_mul a b).ofReal.const_mul _
  simp_rw [hrearr]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hint a b))]
  simp_rw [integral_finsetSum _ (fun b _ => hint _ b), integral_const_mul,
    integral_complex_ofReal, integral_mode_mul_mode]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single a]
  · simp only [if_pos, Complex.ofReal_prod, Complex.ofReal_natCast, ← Complex.mul_conj]
    ring
  · intro b _ h
    simp [Ne.symm h]
  · exact fun hn => (hn ha).elim

#print axioms integrable_mode_mul
#print axioms integrable_refresh
#print axioms correlation
end BKLMHermiteCorrelation
