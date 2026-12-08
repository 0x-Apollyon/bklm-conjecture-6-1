module

public import BKLMSelectedPhaseLimit
public import BKLMGaussianDirectional

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMLowFrequencyPolynomial
open BKLMRolePolynomialPhase BKLMPairPolynomialLimit
variable {ι : Type*} [Fintype ι]

def lowPoly (v : Euc ι) : MvPolynomial ι ℂ :=
  ∑ i, MvPolynomial.C ((v i : ℝ) : ℂ) * MvPolynomial.X i

theorem degree (v : Euc ι) : (lowPoly v).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]

theorem eval (v : Euc ι) (x : ι → ℝ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (lowPoly v) =
      (⟪v, WithLp.toLp 2 x⟫ : ℝ) := by
  simp [lowPoly, PiLp.inner_apply, mul_comm]

theorem second_moment (v : Euc ι) :
    (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) (lowPoly v)‖^2
        ∂BKLMHermiteTensor.law ι) = ‖v‖^2 := by
  have hm : Measurable (fun x : Euc ι => (innerSL ℝ v x)^2) :=
    ((innerSL ℝ v).continuous.pow 2).measurable
  have h := BKLMGaussianDirectional.real_second_moment (innerSL ℝ v)
  rw [← map_pi_eq_stdGaussian, integral_map (φ := WithLp.toLp 2) (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.aemeasurable
    hm.aestronglyMeasurable] at h
  simp only [eval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [innerSL_apply_apply, innerSL_apply_norm] using h

theorem eval_role (v : Euc ι) (Q : Euc ι ≃ₗᵢ[ℝ] Euc ι) (p : Seeds (Euc ι)) :
    MvPolynomial.eval (fun i => (coordReadout Q p i : ℂ)) (lowPoly v) =
      (⟪v, roleMap Q p⟫ : ℝ) := eval v _

#print axioms degree
#print axioms eval
#print axioms second_moment
#print axioms eval_role
end BKLMLowFrequencyPolynomial
