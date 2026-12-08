module

public import BKLMCompat
public import BKLMPairLimitExists

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section
namespace BKLMThreePhaseLimit
open BKLMCompactPhases BKLMPhasePair BKLMRolePolynomialPhase BKLMPairPolynomialLimit

variable {B A : Type*} [AddCommGroup B] [Countable B] [Countable A]
local instance : Countable (Multiplicative B) := inferInstanceAs (Countable B)
local notation "H" => Phase (Multiplicative B)
local notation "Z" => (H × H) × (A → ℂ)
local notation "Z₃" => (H × H × H) × (A → ℂ)

def readTriple (T : B →+ B) (p : Z) : Z₃ :=
  (readout (-(T.comp T)).toMultiplicative p.1, p.2)

omit [Countable B] [Countable A] in
theorem continuous_readTriple (T : B →+ B) :
    Continuous (readTriple (A := A) T) :=
  ((continuous_readout _).comp continuous_fst).prodMk continuous_snd

variable {ι : Type*} [Fintype ι]

def rawThree (J : Euc ι ≃ₗᵢ[ℝ] Euc ι) (r : B →+ Euc ι)
    (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (P : A → MvPolynomial ι ℂ) (p : Seeds (Euc ι)) : Z₃ :=
  ((phaseAt (LinearIsometryEquiv.refl ℝ _) r p, phaseAt J r p, phaseAt J.symm r p), observe Q P p)

omit [Countable B] [Countable A] in
theorem continuous_rawThree (J : Euc ι ≃ₗᵢ[ℝ] Euc ι) (r : B →+ Euc ι)
    (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (P : A → MvPolynomial ι ℂ) :
    Continuous (rawThree J r Q P) :=
  ((continuous_phaseAt _ _).prodMk ((continuous_phaseAt _ _).prodMk
    (continuous_phaseAt _ _))).prodMk (continuous_observe Q P)

def rawThreeLaw (J : Euc ι ≃ₗᵢ[ℝ] Euc ι) (r : B →+ Euc ι)
    (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (P : A → MvPolynomial ι ℂ) : ProbabilityMeasure Z₃ :=
  ProbabilityMeasure.map
    (⟨stdGaussian (Seeds (Euc ι)), inferInstance⟩ : ProbabilityMeasure (Seeds (Euc ι)))
    (continuous_rawThree J r Q P).measurable.aemeasurable

theorem map_obs_eq_raw (T : B →+ B) (h3 : ∀ a, T (T (T a)) = a)
    (hTs : ∀ a, a + T a + T (T a) = 0)
    (J : Euc ι ≃ₗᵢ[ℝ] Euc ι) (hJ : ∀ x, J.symm (J.symm x) = J x)
    (hS : ∀ x, x + J.symm x + J x = 0)
    (r : B →+ Euc ι) (hr : ∀ a, r (T a) = J.symm (r a))
    (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (P : A → MvPolynomial ι ℂ) :
    ProbabilityMeasure.map (observationLaw J r Q P)
      (continuous_readTriple T).measurable.aemeasurable = rawThreeLaw J r Q P := by
  apply Subtype.ext
  change ((observationLaw J r Q P).toMeasure.map (readTriple T)) =
    (stdGaussian _).map (rawThree J r Q P)
  rw [observationLaw_map, Measure.map_map (continuous_readTriple T).measurable
    ((continuous_twoPhaseAt J r).prodMk (continuous_observe Q P)).measurable]
  congr 1
  funext p
  exact congrArg (fun q => (q, observe Q P p)) (gaussian_readout J hJ hS T h3 hTs r hr p)

/-- Weak convergence of the exact three-role readout, under the genuine
Gaussian law at every index. Its limiting observation marginal is the
same one used in the simultaneous two-phase model. -/
theorem exact_three_of_factored {I : Type*} {κ : I → Type*} [∀ i, Fintype (κ i)]
    {L : Filter I}
    (T : B →+ B) (h3 : ∀ a, T (T (T a)) = a)
    (hTs : ∀ a, a + T a + T (T a) = 0)
    (J : ∀ i, Euc (κ i) ≃ₗᵢ[ℝ] Euc (κ i))
    (hJ : ∀ i x, (J i).symm ((J i).symm x) = J i x)
    (hS : ∀ i x, x + (J i).symm x + J i x = 0)
    (r : ∀ i, B →+ Euc (κ i)) (hr : ∀ i a, r i (T a) = (J i).symm (r i a))
    (Q : ∀ i, A → Euc (κ i) ≃ₗᵢ[ℝ] Euc (κ i))
    (P : ∀ i, A → MvPolynomial (κ i) ℂ)
    (ξ : ProbabilityMeasure Z) (hξ : Tendsto (fun i => observationLaw (J i) (r i) (Q i) (P i)) L (𝓝 ξ))
    (μ : Measure H) (ν : Measure (A → ℂ)) (hf : ξ.toMeasure = (μ.prod μ).prod ν) :
    ∃ ζ : ProbabilityMeasure Z₃,
      Tendsto (fun i => rawThreeLaw (J i) (r i) (Q i) (P i)) L (𝓝 ζ) ∧
      ζ.toMeasure = ((μ.prod μ).prod ν).map (readTriple T) := by
  let ζ := ProbabilityMeasure.map ξ (continuous_readTriple T).measurable.aemeasurable
  refine ⟨ζ,?_,?_⟩
  · have h := ((ProbabilityMeasure.continuous_map (continuous_readTriple (A := A) T)).continuousAt.tendsto).comp hξ
    change Tendsto (fun i => ProbabilityMeasure.map (observationLaw (J i) (r i) (Q i) (P i))
      (continuous_readTriple (A := A) T).measurable.aemeasurable) L (𝓝 ζ) at h
    simp_rw [map_obs_eq_raw T h3 hTs _ (hJ _) (hS _) _ (hr _)] at h
    exact h
  · change ξ.toMeasure.map (readTriple T) = _
    rw [hf]

/-- The three original phase roles have a jointly coupled weak limit whose
phase component is generated exactly by two independent Haar phases. The
countable polynomial observation marginal is independent of those phases. -/
theorem exists_three_phase_limit {I : Type*} {κ : I → Type*} [∀ i, Fintype (κ i)]
    (U : Ultrafilter I)
    (T : B →+ B) (h3 : ∀ a, T (T (T a)) = a)
    (hTs : ∀ a, a + T a + T (T a) = 0)
    (J : ∀ i, Euc (κ i) ≃ₗᵢ[ℝ] Euc (κ i))
    (hJ : ∀ i x, (J i).symm ((J i).symm x) = J i x)
    (hS : ∀ i x, x + (J i).symm x + J i x = 0)
    (r : ∀ i, B →+ Euc (κ i)) (hr : ∀ i a, r i (T a) = (J i).symm (r i a))
    (hd : ∀ a ≠ 0, Tendsto (fun i => ‖r i a‖) (U : Filter I) atTop)
    (Q : ∀ i, A → Euc (κ i) ≃ₗᵢ[ℝ] Euc (κ i)) (P : ∀ i, A → MvPolynomial (κ i) ℂ)
    (D : A → ℕ) (hD : ∀ i a, (P i a).totalDegree ≤ D a)
    (M : A → ℝ) (hM : ∀ a, 0 ≤ M a)
    (hM' : ∀ i a, (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) (P i a)‖^2
        ∂BKLMHermiteTensor.law (κ i)) ≤ M a) :
    ∃ ζ : ProbabilityMeasure Z₃, ∃ μ : Measure H, ∃ ν : Measure (A → ℂ),
      IsProbabilityMeasure μ ∧ μ.IsHaarMeasure ∧ IsProbabilityMeasure ν ∧
      Tendsto (fun i => rawThreeLaw (J i) (r i) (Q i) (P i)) (U : Filter I) (𝓝 ζ) ∧
      ζ.toMeasure = ((μ.prod μ).prod ν).map (readTriple T) := by
  obtain ⟨ξ,hξ,hh⟩ := BKLMPairLimitExists.exists_factored_limit U J hS r hd Q P D hD M hM hM'
  let μ := ξ.toMeasure.map (fun p : Z => p.1.1)
  let ν := ξ.toMeasure.map Prod.snd
  have hμ : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_fst.comp measurable_fst).aemeasurable
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  change μ.IsHaarMeasure ∧ ξ.toMeasure = (μ.prod μ).prod ν at hh
  obtain ⟨ζ,hζ,hζ'⟩ :=
    exact_three_of_factored T h3 hTs J hJ hS r hr Q P ξ hξ μ ν hh.2
  exact ⟨ζ,μ,ν,hμ,hh.1,hν,hζ,hζ'⟩

#print axioms exists_three_phase_limit
#print axioms map_obs_eq_raw
#print axioms exact_three_of_factored
end BKLMThreePhaseLimit
