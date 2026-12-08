module

public import BKLMCompat
public import BKLMCanonicalCountableGaussian
public import BKLMCanonicalBlockPolynomial
public import BKLMPairPolynomialLimit

@[expose] public section


open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology
noncomputable section
namespace BKLMCanonicalObservationLaw
open BKLMCanonicalBlockArray BKLMCanonicalBlockBridge BKLMCanonicalBlockPolynomial
open BKLMCanonicalCountableGaussian BKLMCanonicalSeedBlocks BKLMHigherCoefficient
open BKLMActualGramModel BKLMActualCountableOrbit BKLMWickGaugedRoleCovariance
open BKLMRolePolynomialPhase BKLMPairPolynomialLimit

instance : Countable Index := Function.Injective.countable (f :=
  (fun j : Index => (j.grade,j.block,j.slot,j.role))) (by
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ hh
    cases hh
    rfl)

abbrev S := (ℕ × ℕ) × Seed
local notation "γ" => Measure.infinitePi (fun _ : S => gaussianReal 0 1)

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i : ℕ, Euc (ω i) ≃ₗᵢ[ℝ] Euc (ω i))
variable (h3 : ∀ i x, (T i).symm ((T i).symm x) = T i x)
variable (hS : ∀ i x, x + (T i).symm x + T i x = 0)
variable (a : ∀ d : ℕ, ℕ → Model U ω (d+1))

def latent (x : S → ℝ) (j : Index) : ℂ :=
  (∑ e : Seed, coeff U T a j e * x (label j,e) : ℝ)

theorem continuous_latent : Continuous (latent U T a) := by
  apply continuous_pi
  intro j
  unfold latent
  fun_prop

def actual (i : ℕ) (x : Seeds (Euc (ω i))) (j : Index) : ℂ :=
  (sequence U T a j i).eval (roleMap (rotation (T i) j.role) x)

theorem actual_poly (i : ℕ) :
    actual U T a i =
      observe (fun j : Index => rotation (T i) j.role)
        (fun j : Index => polynomial (sequence U T a j i)) := by
  funext x j
  exact (eval_real _ _).symm

theorem continuous_actual (i : ℕ) : Continuous (actual U T a i) := by
  rw [actual_poly]
  exact continuous_observe _ _

def actualLaw (i : ℕ) : ProbabilityMeasure (Index → ℂ) :=
  ProbabilityMeasure.map (⟨stdGaussian (Seeds (Euc (ω i))), inferInstance⟩ :
    ProbabilityMeasure (Seeds (Euc (ω i)))) (continuous_actual U T a i).measurable.aemeasurable

include h3 hS in
/-- The polynomial observation marginal in the abstract phase-limit theorem
is the explicit joint law of the same countable canonical Gaussian seeds. -/
theorem identify (hU : (U : Filter ℕ) ≤ atTop)
    (ha : ∀ d j, a d j ∈ smallModel U)
    (ν : ProbabilityMeasure (Index → ℂ))
    (hν : Tendsto (actualLaw U T a) (U : Filter ℕ) (𝓝 ν)) :
    ν.toMeasure = (γ).map (latent U T a) := by
  classical
  let μ := (γ).map (latent U T a)
  let P : ∀ s : Finset Index, Measure (s → ℂ) := fun s => μ.map s.restrict
  have hμ : IsProjectiveLimit μ P := fun _ => rfl
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map
    (continuous_latent U T a).measurable.aemeasurable
  have hP (s : Finset Index) : IsFiniteMeasure (P s) := by
    dsimp [P]
    infer_instance
  apply IsProjectiveLimit.unique (P := P) _ hμ
  intro s
  let q : s → Index := Subtype.val
  let g : EuclideanSpace ℝ s → (s → ℂ) := fun x j => (x j : ℂ)
  have hg : Continuous g := by unfold g; fun_prop
  have hs : Continuous (s.restrict (π := fun _ => ℂ)) :=
    continuous_pi fun j => continuous_apply j.val
  have h₁ := (ProbabilityMeasure.continuous_map hs).continuousAt.tendsto.comp hν
  have h₂ := (ProbabilityMeasure.continuous_map hg).continuousAt.tendsto.comp
    (actual_countable_joint_marginals U T h3 hS a q hU ha)
  have he (i : ℕ) :
      (actualLaw U T a i).map hs.measurable.aemeasurable =
      (BKLMActualFiniteRoleLaw.law (fun j => (q j).grade)
        (fun j => sequence U T a (q j)) (fun m j => rotation (T m) (q j).role) i).map
          hg.measurable.aemeasurable := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((stdGaussian (Seeds (Euc (ω i)))).map (actual U T a i)).map s.restrict =
      ((stdGaussian (Seeds (Euc (ω i)))).map _).map g
    rw [Measure.map_map hs.measurable (continuous_actual U T a i).measurable,
      Measure.map_map hg.measurable]
    · rfl
    · exact BKLMWickRoleWeakLimit.observe_measurable _ _ _ _ _ _ _
  have hh := tendsto_nhds_unique h₁ (h₂.congr (fun i => (he i).symm))
  have hh' := congrArg ProbabilityMeasure.toMeasure hh
  change ν.toMeasure.map s.restrict =
    ((γ).map (probe (label ∘ q) (coeff U T a ∘ q))).map g at hh'
  rw [hh']
  change _ = ((γ).map (latent U T a)).map s.restrict
  rw [Measure.map_map hg.measurable, Measure.map_map hs.measurable
    (continuous_latent U T a).measurable]
  · rfl
  · unfold probe
    apply (WithLp.measurable_toLp 2 (s → ℝ)).comp
    fun_prop

#print axioms identify
end BKLMCanonicalObservationLaw
