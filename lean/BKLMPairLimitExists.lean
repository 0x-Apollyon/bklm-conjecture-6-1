module

public import BKLMPairPolynomialLimit
public import BKLMCountableTightness

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

noncomputable section
namespace BKLMPairLimitExists
open BKLMCompactPhases BKLMRolePolynomialPhase BKLMPairPolynomialLimit

variable {B A ι : Type*} [AddCommGroup B] [Countable B] [Countable A] [Fintype ι]
local instance : Countable (Multiplicative B) := inferInstanceAs (Countable B)
local notation "H" => Phase (Multiplicative B)
local notation "Z" => (H × H) × (A → ℂ)

/-- The actual joint readout has the polynomial's Gaussian second moments
in each coordinate irrespective of correlations among any other coordinates. -/
theorem observation_secondMoment
    (J : Euc ι ≃ₗᵢ[ℝ] Euc ι) (r : B →+ Euc ι)
    (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (P : A → MvPolynomial ι ℂ) (a : A) :
    (∫⁻ p : Z, ‖p.2 a‖ₑ^2 ∂(observationLaw J r Q P).toMeasure) =
      ENNReal.ofReal (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) (P a)‖^2
        ∂BKLMHermiteTensor.law ι) := by
  let h : (ι → ℝ) → ℂ := fun x => MvPolynomial.eval (fun k => (x k : ℂ)) (P a)
  have hh : Measurable h := (MvPolynomial.continuous_eval (P a)).measurable.comp
    (measurable_pi_lambda _ fun k => Complex.continuous_ofReal.measurable.comp (measurable_pi_apply k))
  have hm : Measurable (fun p : Z => ‖p.2 a‖ₑ^2) :=
    ((measurable_pi_apply a).comp measurable_snd).enorm.pow_const _
  have hobs := ((continuous_twoPhaseAt J r).prodMk (continuous_observe Q P)).measurable
  rw [show (observationLaw J r Q P).toMeasure = _ from observationLaw_map J r Q P,
    lintegral_map hm hobs]
  change (∫⁻ p, ‖h (coordReadout (Q a) p)‖ₑ^2 ∂stdGaussian (Seeds (Euc ι))) = _
  rw [← lintegral_map (hh.enorm.pow_const _) (coordReadout (Q a)).measurable,
    (coordReadout_preserving (Q a)).map_eq]
  obtain ⟨t,c,_,he⟩ := BKLMHermiteDegreeSpan.polynomial_expansion (P a) _ le_rfl
  have hLp : MemLp h 2 (BKLMHermiteTensor.law ι) := by
    simpa only [h,he] using BKLMFiniteTestStability.memLp_series t c
  have hInt := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hLp
  change _ = ENNReal.ofReal (∫ x, ‖h x‖^2 ∂BKLMHermiteTensor.law ι)
  rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _)]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Existence of a simultaneous weak limit along the prescribed ultrafilter,
and exact Haar factorization of its two phases from all its countable
polynomial observations. The observation law need not itself be Gaussian. -/
theorem exists_factored_limit {B A I : Type*} [AddCommGroup B] [Countable B]
    [Countable A] {ι : I → Type*} [∀ i, Fintype (ι i)]
    (U : Ultrafilter I)
    (J : ∀ i, Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (hS : ∀ i x, x + (J i).symm x + J i x = 0)
    (r : ∀ i, B →+ Euc (ι i))
    (hr : ∀ a ≠ 0, Tendsto (fun i => ‖r i a‖) (U : Filter I) atTop)
    (Q : ∀ i, A → Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i)) (P : ∀ i, A → MvPolynomial (ι i) ℂ)
    (D : A → ℕ) (hD : ∀ i a, (P i a).totalDegree ≤ D a)
    (M : A → ℝ) (hM : ∀ a, 0 ≤ M a)
    (hM' : ∀ i a, (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) (P i a)‖^2
        ∂BKLMHermiteTensor.law (ι i)) ≤ M a) :
    ∃ ξ : ProbabilityMeasure ((Phase (Multiplicative B) × Phase (Multiplicative B)) × (A → ℂ)),
      Tendsto (fun i => observationLaw (J i) (r i) (Q i) (P i)) (U : Filter I) (𝓝 ξ) ∧
      let μ := ξ.toMeasure.map
        (fun p : (Phase (Multiplicative B) × Phase (Multiplicative B)) × (A → ℂ) => p.1.1)
      μ.IsHaarMeasure ∧ ξ.toMeasure = (μ.prod μ).prod (ξ.toMeasure.map Prod.snd) := by
  let ξs := fun i => observationLaw (J i) (r i) (Q i) (P i)
  have hm (i : I) (a : A) : (∫⁻ p, ‖p.2 a‖ₑ^2 ∂(ξs i).toMeasure) ≤ ENNReal.ofReal (M a) := by
    rw [show (ξs i).toMeasure = (observationLaw (J i) (r i) (Q i) (P i)).toMeasure from rfl,
      observation_secondMoment]
    exact ENNReal.ofReal_le_ofReal (hM' i a)
  have ht := BKLMCountableTightness.tight_from_coordinate_tails ξs
    (BKLMCountableTightness.coordinate_tail_of_second_moment ξs
      (fun a => ENNReal.ofReal (M a)) (fun _ => ENNReal.ofReal_ne_top) hm)
  obtain ⟨ξ,hξ⟩ := BKLMCountableTightness.ultrafilter_of_tight ξs U ht
  exact ⟨ξ,hξ,gaussian_polynomial_phase_factor J hS r hr Q P D hD M hM hM' ξ hξ⟩

#print axioms observation_secondMoment
#print axioms exists_factored_limit
end BKLMPairLimitExists
