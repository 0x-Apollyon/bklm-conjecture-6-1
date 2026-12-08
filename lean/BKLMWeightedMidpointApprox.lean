module

public import BKLMWeightedActualPolynomial
public import BKLMModulatedCorrelation

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section
namespace BKLMWeightedMidpointApprox
open BKLMHermiteTensor BKLMHermiteKernelMatrix BKLMGaussianWeighted BKLMModulatedCorrelation
open BKLMFullMehlerSpectrum
variable {ι : Type*} [Fintype ι]
local notation "X" => (ι → ℝ)
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => law ι

omit [Fintype ι] in
theorem measurable_eval (q : MvPolynomial ι ℂ) : Measurable (evalR q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [show evalR (MvPolynomial.C a) = (fun _ : X => a) from funext (fun _ => MvPolynomial.eval_C _)]
    exact measurable_const
  | add p q hp hq =>
    have he (x : X) : evalR (p+q) x = evalR p x+evalR q x := map_add _ _ _
    rw [funext he]
    exact hp.add hq
  | mul_X p j hp =>
    have hh (x : X) : evalR (p*MvPolynomial.X j) x = evalR p x * (x j : ℂ) := by
      simp [evalR]
    rw [funext hh]
    exact hp.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j))

def weightedError (f q : X → ℂ) (x : X) : ℝ :=
  (1+‖(WithLp.toLp 2 x : V)‖^2)*‖q x - f x‖^2

theorem weightedError_nonneg (f q : X → ℂ) (x : X) : 0 ≤ weightedError f q x := by
  unfold weightedError
  positivity

theorem error_le_weightedError (f q : X → ℂ) (x : X) :
    ‖q x - f x‖^2 ≤ weightedError f q x := by
  unfold weightedError
  nlinarith [mul_nonneg (sq_nonneg ‖(WithLp.toLp 2 x : V)‖) (sq_nonneg ‖q x - f x‖)]

theorem approx_real (f : X → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ q : MvPolynomial ι ℂ,
      Integrable (weightedError f (evalR q)) γ ∧
      (∫ x, weightedError f (evalR q) x ∂γ) ≤ η ∧
      MemLp (evalR q) 2 γ ∧ (∫ x, ‖evalR q x-f x‖^2 ∂γ) ≤ η := by
  have : IsProbabilityMeasure (law2 ι) := by unfold law2; infer_instance
  have hf2 : MemLp f 2 (law2 ι) := MemLp.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hb)
  obtain ⟨q,hq⟩ := BKLMWeightedActualPolynomial.weighted_actual_approx f hf hf2 η hη
  refine ⟨q,?_⟩
  let Z := weightedError f (evalR q)
  have hQ := measurable_eval q
  have hZ : Measurable Z :=
    ((measurable_const.add (((MeasurableEquiv.toLp 2 X).measurable.norm).pow_const 2))).mul
    ((hQ.sub hf).norm.pow_const 2)
  have hEq (x : X) : ENNReal.ofReal (Z x) = weight ι x * ‖f x - evalR q x‖ₑ ^ (2:ℕ) := by
    unfold Z weightedError weight BKLMGaussianWeighted.energy
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, enorm_sub_rev, EuclideanSpace.norm_sq_eq]
    simp
  have hZ' : (∫⁻ x, ENNReal.ofReal (Z x) ∂γ) < ENNReal.ofReal η := by simpa only [hEq] using hq
  have hI : Integrable Z γ := by
    refine ⟨hZ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Z).2 ?_⟩
    have hz (x : X) : ‖Z x‖ = Z x := Real.norm_of_nonneg (weightedError_nonneg _ _ _)
    simp_rw [hz]
    exact hZ'.trans_le le_top
  have hreal : (∫ x, Z x ∂γ) ≤ η := by
    have h := ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (weightedError_nonneg _ _))
    have h' := h.trans_lt hZ'
    exact (ENNReal.ofReal_lt_ofReal_iff hη).1 h' |>.le
  let R := fun x => ‖evalR q x - f x‖^2
  have he (x : X) : R x ≤ Z x := error_le_weightedError _ _ _
  have hR : Integrable R γ := hI.mono' ((hQ.sub hf).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact he x)
  have hdiff := (memLp_two_iff_integrable_sq_norm (hQ.sub hf).aestronglyMeasurable).2 hR
  have hfLp : MemLp f 2 γ := MemLp.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hb)
  have hLp : MemLp (evalR q) 2 γ := by
    have hsum := hdiff.add hfLp
    convert hsum using 1
    ext x
    simp
  exact ⟨hI,hreal,hLp,(integral_mono hR hI he).trans hreal⟩

#print axioms approx_real
end BKLMWeightedMidpointApprox
