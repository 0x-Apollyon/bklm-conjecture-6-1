module

public import BKLMCompat
public import BKLMPhaseReconstruction

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMFinitePhaseReconstruction

open BKLMRolePolynomialPhase BKLMPairPolynomialLimit BKLMThreePhaseLimit
open BKLMPhaseReconstruction BKLMCompactPhases BKLMTwoPhase

variable {B A C : Type*} [AddCommGroup B] [Countable B] [Countable A] [Countable C]
local instance : Countable (Multiplicative B) := inferInstanceAs (Countable B)
local notation "H" => Phase (Multiplicative B)
local notation "F" => Sum A (Fin 3 × C)
local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩

variable {I : Type*} {ι : I → Type*} [∀ i, Fintype (ι i)]

def finiteRead (s : Finset (Fin 3 × C)) (hi : C → B) (z : (H × H × H) × (F → ℂ)) :
    (s → Circle) × (A → ℂ) :=
  (fun k => (reconstruct hi z).1 k.val, (reconstruct hi z).2)

omit [Countable B] [Countable A] [Countable C] in
theorem continuous_finiteRead (s : Finset (Fin 3 × C)) (hi : C → B) :
    Continuous (finiteRead (A := A) s hi) :=
  (continuous_pi fun k : s => (continuous_apply k.val).comp
    (continuous_fst.comp (continuous_reconstruct hi))).prodMk
    (continuous_snd.comp (continuous_reconstruct hi))

def originalRead (s : Finset (Fin 3 × C)) {i : I} (J : Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (v : C → Euc (ι i)) (Q : A → Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (P : A → MvPolynomial (ι i) ℂ) (p : Seeds (Euc (ι i))) :
    (s → Circle) × (A → ℂ) :=
  (fun k => rolePhase (![LinearIsometryEquiv.refl ℝ _, J, J.symm] k.val.1) p (v k.val.2),
    observe Q P p)

omit [Countable A] [Countable C] in
theorem continuous_originalRead (s : Finset (Fin 3 × C)) {i : I}
    (J : Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (v : C → Euc (ι i)) (Q : A → Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (P : A → MvPolynomial (ι i) ℂ) :
    Continuous (originalRead s J v Q P) := by
  refine (continuous_pi fun k : s => ?_).prodMk (continuous_observe Q P)
  exact Circle.exp.continuous.comp (continuous_const.inner (roleMap _).continuous)

/-- A finite cylinder of actual original phases converges to the same
continuous reconstruction of the single common limiting law. -/
theorem original_cylinder_limit (s : Finset (Fin 3 × C)) (L : Filter I)
    (J : ∀ i, Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (r : ∀ i, B →+ Euc (ι i)) (hi : C → B)
    (lo v : ∀ i, C → Euc (ι i))
    (he : ∀ c, ∀ᶠ i in L, ∀ q : Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i),
      ∀ p : Seeds (Euc (ι i)), rolePhase q p (v i c) =
        ((phaseAt q (r i) p).val (Multiplicative.ofAdd (hi c))) *
          Circle.exp (inner ℝ (lo i c) (roleMap q p)))
    (Q : ∀ i, A → Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i)) (P : ∀ i, A → MvPolynomial (ι i) ℂ)
    (ζ : ProbabilityMeasure ((H × H × H) × (F → ℂ)))
    (hζ : Tendsto (fun i => rawThreeLaw (J i) (r i) (extraRole (Q i) (J i))
      (extraPoly (P i) (lo i))) L (𝓝 ζ)) :
    Tendsto (fun i => ProbabilityMeasure.map
      (⟨stdGaussian (Seeds (Euc (ι i))), inferInstance⟩ : ProbabilityMeasure (Seeds (Euc (ι i))))
      (continuous_originalRead s (J i) (v i) (Q i) (P i)).measurable.aemeasurable) L
      (𝓝 (ProbabilityMeasure.map ζ (continuous_finiteRead s hi).measurable.fn)) := by
  have h := ((ProbabilityMeasure.continuous_map (continuous_finiteRead (A := A) s hi)).continuousAt.tendsto).comp hζ
  refine h.congr' ?_
  have hs := eventually_all.2 (fun k : s => he k.val.2)
  filter_upwards [hs] with i eqi
  apply Subtype.ext
  change ((stdGaussian (Seeds (Euc (ι i)))).map
    (rawThree (J i) (r i) (extraRole (Q i) (J i)) (extraPoly (P i) (lo i)))).map
    (finiteRead s hi) = (stdGaussian _).map (originalRead s (J i) (v i) (Q i) (P i))
  rw [Measure.map_map (continuous_finiteRead s hi).measurable
    (continuous_rawThree (J i) (r i) (extraRole (Q i) (J i)) (extraPoly (P i) (lo i))).measurable]
  congr 1
  funext p
  apply Prod.ext
  · funext k
    have h (q : Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i)) :
        ((phaseAt q (r i) p).val (Multiplicative.ofAdd (hi k.val.2))) *
          Circle.exp ((MvPolynomial.eval (fun a => (coordReadout q p a : ℂ))
            (BKLMLowFrequencyPolynomial.lowPoly (lo i k.val.2))).re) =
          rolePhase q p (v i k.val.2) := by
      rw [BKLMLowFrequencyPolynomial.eval_role, Complex.ofReal_re]
      exact (eqi k q p).symm
    have hp (j : Fin 3) :
        (reconstruct hi (rawThree (J i) (r i) (extraRole (Q i) (J i))
          (extraPoly (P i) (lo i)) p)).1 (j,k.val.2) =
        rolePhase (![LinearIsometryEquiv.refl ℝ _, J i, (J i).symm] j) p (v i k.val.2) := by
      fin_cases j
      · exact h (LinearIsometryEquiv.refl ℝ _)
      · exact h (J i)
      · exact h (J i).symm
    exact hp k.val.1
  · exact keeps_observation (J i) (r i) (Q i) (P i) hi (lo i) p

#print axioms original_cylinder_limit
end BKLMFinitePhaseReconstruction
