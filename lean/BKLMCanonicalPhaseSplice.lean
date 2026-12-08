module

public import BKLMCompat
public import BKLMCanonicalObservationLaw
public import BKLMThreePhaseLimit

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMCanonicalPhaseSplice
open BKLMCanonicalBlockArray BKLMCanonicalObservationLaw BKLMCanonicalBlockPolynomial
open BKLMActualGramModel BKLMActualCountableOrbit BKLMWickGaugedRoleCovariance
open BKLMRolePolynomialPhase BKLMThreePhaseLimit BKLMCompactPhases BKLMPairPolynomialLimit
open BKLMSequenceGramCore BKLMActualTensorRead

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i, Euc (ω i) ≃ₗᵢ[ℝ] Euc (ω i))
variable (h3 : ∀ i x, (T i).symm ((T i).symm x) = T i x)
variable (hS : ∀ i x, x + (T i).symm x + T i x = 0)
variable (a : ∀ d : ℕ, ℕ → Model U ω (d+1))
local instance {B : Type*} [Countable B] : Countable (Multiplicative B) :=
    inferInstanceAs (Countable B)
variable {B : Type*} [AddCommGroup B] [Countable B]
local notation "K" => Phase (Multiplicative B)
local notation "γ" => Measure.infinitePi (fun _ : S => gaussianReal 0 1)

def obsPolynomial (i : ℕ) (j : Index) := polynomial (sequence U T a j i)

theorem obsBound (j : Index) :
    ∃ M ≥ (0 : ℝ), ∀ i,
      (∫ x, ‖MvPolynomial.eval (fun l => (x l : ℂ)) (obsPolynomial U T a i j)‖^2
        ∂BKLMHermiteTensor.law (ω i)) ≤ M := by
  obtain ⟨C,hC⟩ := (rep U (target U T a j)).property.1
  let cap := max C 0
  refine ⟨((j.grade+1).factorial : ℝ) * cap^2, by positivity, fun i => ?_⟩
  rw [obsPolynomial, norm_budget]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (norm_nonneg _) _ _
  exact (hC i).trans (le_max_left _ _)

include h3 hS in
/-- Exact independence of the high Haar phases from the explicit countable
Wick-block seed law, proved on the same filter and with the actual roles. -/
theorem countable_joint_phase (hU : (U : Filter ℕ) ≤ atTop)
    (ha : ∀ d n, a d n ∈ smallModel U)
    (V : B →+ B) (hV : ∀ b, V (V (V b)) = b)
    (hVs : ∀ b, b + V b + V (V b) = 0)
    (r : ∀ i, B →+ Euc (ω i)) (hr : ∀ i b, r i (V b) = (T i).symm (r i b))
    (hd : ∀ b ≠ 0, Tendsto (fun i => ‖r i b‖) (U : Filter ℕ) atTop) :
    ∃ ζ : ProbabilityMeasure ((K × K × K) × (Index → ℂ)), ∃ μ : Measure K,
      IsProbabilityMeasure μ ∧ μ.IsHaarMeasure ∧
      Tendsto (fun i => rawThreeLaw (T i) (r i) (fun j => rotation (T i) j.role)
        (obsPolynomial U T a i)) (U : Filter ℕ) (𝓝 ζ) ∧
      ζ.toMeasure = ((μ.prod μ).prod ((γ).map (latent U T a))).map (readTriple V) := by
  choose M hM hBound using obsBound U T a
  obtain ⟨ζ, μ, ν, hμ, hH, hν, hζ, hEq⟩ := exists_three_phase_limit U V hV hVs T h3 hS r hr hd
    (fun i j => rotation (T i) j.role) (obsPolynomial U T a) (fun j => j.grade+1)
    (fun i j => degree_le (sequence U T a j i)) M hM (fun i j => hBound j i)
  let p : ProbabilityMeasure (Index → ℂ) := ProbabilityMeasure.map ζ
    measurable_snd.fn
  have hp : Tendsto (actualLaw U T a) (U : Filter ℕ) (𝓝 p) := by
    have h := (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hζ
    refine h.congr ?_
    intro i
    apply ProbabilityMeasure.toMeasure_injective
    change ((stdGaussian (Seeds (Euc (ω i)))).map _).map Prod.snd =
      (stdGaussian (Seeds (Euc (ω i)))).map (actual U T a i)
    rw [Measure.map_map measurable_snd (continuous_rawThree ..).measurable,
      actual_poly]
    rfl
  have hpEq : p.toMeasure = ν := by
    change ζ.toMeasure.map Prod.snd = _
    rw [hEq, Measure.map_map measurable_snd (continuous_readTriple V).measurable]
    change ((μ.prod μ).prod ν).map Prod.snd = ν
    have : IsProbabilityMeasure μ := hμ
    simp
  have h := identify U T h3 hS a hU ha p hp
  rw [hpEq] at h
  exact ⟨ζ,μ,hμ,hH,hζ,hEq.trans (by rw [h])⟩

#print axioms countable_joint_phase
end BKLMCanonicalPhaseSplice
