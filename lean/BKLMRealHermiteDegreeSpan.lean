module

public import BKLMHermiteDegreeSpan

@[expose] public section


noncomputable section
namespace BKLMRealHermiteDegreeSpan
open Polynomial BKLMHermiteTensor BKLMHermiteDegreeSpan

variable {ι : Type*} [Fintype ι]

def modes (D : ℕ) : Submodule ℝ ((ι → ℝ) → ℝ) :=
  Submodule.span ℝ (mode ''
    {a : ι → ℕ | BKLMHermiteTensor.degree a ≤ D})

/-- Each multivariate monomial has a Hermite expansion whose total degree
does not exceed the sum of its exponents. -/
theorem monomial_mem (d : ι → ℕ) (D : ℕ) (hd : (∑ i, d i) ≤ D) :
    (fun x : ι → ℝ => (∏ i, x i ^ d i)) ∈ modes D := by
  classical
  choose c hc he using fun i => pow_expansion (d i)
  have hx : (fun x : ι → ℝ => (∏ i, x i ^ d i)) =
      ∑ a ∈ Fintype.piFinset (fun i => (c i).support),
        (∏ i, c i (a i)) • mode a := by
    funext x
    simp_rw [he]
    rw [Finset.prod_univ_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, 
       mode, Finset.prod_mul_distrib]
  rw [hx]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨a,?_,rfl⟩
  exact (Finset.sum_le_sum (fun i _ => hc i (a i) (Fintype.mem_piFinset.mp ha i))).trans hd

/-- Every polynomial on real Gaussian coordinates has an exact finite real
Hermite expansion with no increase in total degree. -/
theorem polynomial_expansion (p : MvPolynomial ι ℝ) (D : ℕ) (hp : p.totalDegree ≤ D) :
    ∃ (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ),
      (∀ a ∈ t, BKLMHermiteTensor.degree a ≤ D) ∧
      ∀ x : ι → ℝ, MvPolynomial.eval x p = ∑ a ∈ t, c a * mode a x := by
  classical
  have h : (fun x : ι → ℝ => MvPolynomial.eval x p) ∈ modes D := by
    have he : (fun x : ι → ℝ => MvPolynomial.eval x p) =
        ∑ d ∈ p.support, p.coeff d • (fun x : ι → ℝ =>
          (∏ i, x i ^ d i)) := by
      funext x
      conv_lhs => rw [p.as_sum]
      simp only [map_sum, MvPolynomial.eval_monomial, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      apply Finset.sum_congr rfl
      intro d _
      congr 1
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      simp [Finsupp.notMem_support_iff.mp hi]
    rw [he]
    apply Submodule.sum_mem
    intro d hd
    apply Submodule.smul_mem
    apply monomial_mem
    have hh := (MvPolynomial.le_totalDegree hd).trans hp
    have hsum : d.sum (fun (_ : ι) n => n) = ∑ i, d i := by
      unfold Finsupp.sum
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact Finsupp.notMem_support_iff.mp hi
    rwa [← hsum]
  obtain ⟨c, hc, he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp h
  refine ⟨c.support,c,fun a ha => (Finsupp.mem_supported ℝ c).mp hc ha, fun x => ?_⟩
  have hval := congrFun he x
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hval
  exact hval.symm

#print axioms monomial_mem
#print axioms polynomial_expansion
end BKLMRealHermiteDegreeSpan
