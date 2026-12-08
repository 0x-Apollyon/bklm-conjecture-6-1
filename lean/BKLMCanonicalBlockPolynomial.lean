module

public import BKLMCanonicalBlockArray

@[expose] public section


open MeasureTheory ProbabilityTheory MvPolynomial WithLp
noncomputable section
namespace BKLMCanonicalBlockPolynomial
open BKLMCanonicalBlockArray BKLMActualTensorRead BKLMActualGramModel BKLMWickProductBands
open BKLMSequenceGramCore BKLMWickGaugedRoleCovariance BKLMRolePolynomialPhase
open BKLMWickPureTensor

variable {ι : Type*} [Fintype ι] {k : ℕ}
local notation "V" => EuclideanSpace ℝ ι

def polynomial (A : ST (ι := ι) k) : MvPolynomial ι ℂ :=
  MvPolynomial.map Complex.ofRealHom (wickPolynomial k A.coeff A.basis)

theorem degree_le (A : ST (ι := ι) k) : (polynomial A).totalDegree ≤ k := by
  apply le_trans _ (wickPolynomial_degree k A.coeff A.basis)
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

theorem eval_real (A : ST (ι := ι) k) (x : V) :
    MvPolynomial.eval (fun j => (x j : ℂ)) (polynomial A) = (A.eval x : ℂ) := by
  rw [polynomial, MvPolynomial.eval_map]
  have he : (MvPolynomial.eval₂Hom Complex.ofRealHom (fun j => (x j : ℂ))) =
      Complex.ofRealHom.comp (MvPolynomial.eval x.ofLp) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro j
      simp
  change MvPolynomial.eval₂Hom Complex.ofRealHom (fun j => (x j : ℂ)) _ = _
  rw [he, RingHom.comp_apply, wickPolynomial_eval]
  rfl

theorem norm_budget (A : ST (ι := ι) k) :
    (∫ x, ‖MvPolynomial.eval (fun j => (x j : ℂ)) (polynomial A)‖^2
      ∂BKLMHermiteTensor.law ι) = (k.factorial : ℝ) * ‖A.val‖^2 := by
  let e := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hm : MeasurePreserving e (BKLMHermiteTensor.law ι) (stdGaussian V) :=
    ⟨e.measurable, map_pi_eq_stdGaussian⟩
  calc
    _ = ∫ x, A.eval (e x)^2 ∂BKLMHermiteTensor.law ι := by
      apply integral_congr_ae
      filter_upwards [] with x
      have hx := eval_real A (e x)
      change MvPolynomial.eval (fun j => (x j : ℂ)) (polynomial A) = _ at hx
      rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = ∫ x, A.eval x^2 ∂stdGaussian V := hm.integral_comp e.measurableEmbedding (fun x : V => A.eval x^2)
    _ = _ := A.eval_sq

#print axioms eval_real
#print axioms norm_budget
end BKLMCanonicalBlockPolynomial
