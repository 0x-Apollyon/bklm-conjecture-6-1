module

public import BKLMScalarCanonicalInterface
public import BKLMScalarCylinderReadout

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 2000000
namespace BKLMCanonicalScalarTests
open BKLMScalarCanonicalInterface BKLMScalarCylinderReadout BKLMPrimitiveScalarBridge
open BKLMCanonicalRecurrenceSplice BKLMCanonicalBlockArray BKLMCanonicalObservationLaw
open BKLMCanonicalPhaseSplice BKLMCompactPhases BKLMThreePhaseLimit BKLMPairPolynomialLimit
open BKLMRolePolynomialPhase BKLMWickGaugedRoleCovariance BKLMActualCountablePrimitives

variable {ω : ℕ → Type} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i, Euc (ω i) ≃ₗᵢ[ℝ] Euc (ω i))
variable (a : ℕ → Label ω)
variable {B : Type} [AddCommGroup B] [Countable B]
local instance : Countable (Multiplicative B) := inferInstanceAs (Countable B)
local notation "K" => Phase (Multiplicative B)
local notation "A" => BKLMCanonicalLabeledPrimitives.graded U a
local notation "V" => fun i => Euc (ω i)
local notation "W" => fun i => Seeds (V i)

def source (r : ∀ i, B →+ V i) (i : ℕ) (x : W i) : LatentJoint (B := B) :=
  rawThree (T i) (r i) (fun j => rotation (T i) j.role)
    (obsPolynomial U T A i) x

omit [Countable B] in
theorem continuous_extract (j : Fin 3) : Continuous (extractRow (B := B) j) := by
  apply Continuous.prodMk
  · fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_fst.comp (continuous_snd.comp continuous_fst)
    · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
  · exact continuous_pi fun s => (continuous_apply (⟨s.1.1,s.1.2,s.2,j⟩ : Index)).comp continuous_snd

omit [Countable B] in
theorem extract_source (r : ∀ i, B →+ V i) (i : ℕ) (x : W i) (j : Fin 3) :
    extractRow j (source U T a r i x) =
      actualRaw U T a r i (roleMap (rotation (T i) j) x) := by
  apply Prod.ext
  · rw [show (actualRaw U T a r i (roleMap (rotation (T i) j) x)).1 =
          phaseAt (rotation (T i) j) (r i) x from phaseOn_role _ _ _]
    fin_cases j <;> rfl
  · funext s
    let k : Index := ⟨s.1.1,s.1.2,s.2,j⟩
    have h := congrFun (congrFun (actual_poly U T A i) x) k
    exact h.symm


def testLaw (r : ∀ i, B →+ V i) (i : ℕ) : ProbabilityMeasure (LatentJoint (B := B)) :=
  rawThreeLaw (T i) (r i) (fun j => rotation (T i) j.role) (obsPolynomial U T A i)

theorem test_limit (r : ∀ i, B →+ V i) (ζ : ProbabilityMeasure (LatentJoint (B := B)))
    (_hζ : Tendsto (testLaw U T a r) (U : Filter ℕ) (𝓝 ζ))
    (F : LatentJoint (B := B) → ℝ) (_hF : Continuous F) (M : ℝ) (_hM : ∀ x, |F x| ≤ M) :
    Tendsto (fun i => ∫ x, F (source U T a r i x) ∂stdGaussian (W i))
      (U : Filter ℕ) (𝓝 (∫ x, F x ∂(ζ : Measure (LatentJoint (B := B))))) := by
  let test := BoundedContinuousFunction.mkOfBound ⟨F,_hF⟩ (2*M) (fun x y => by
    change dist (F x) (F y) ≤ 2*M
    rw [Real.dist_eq]
    linarith [abs_sub (F x) (F y),_hM x,_hM y])
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp _hζ test
  apply h.congr
  intro i
  change (∫ x, F x ∂(stdGaussian (W i)).map (source U T a r i)) = _
  exact integral_map (continuous_rawThree ..).measurable.aemeasurable _hF.measurable.aestronglyMeasurable

theorem row_limit (r : ∀ i, B →+ V i) (ζ : ProbabilityMeasure (LatentJoint (B := B)))
    (_hζ : Tendsto (testLaw U T a r) (U : Filter ℕ) (𝓝 ζ))
    (S : B →+ B) (m : Measure K) [IsProbabilityMeasure m] [m.IsHaarMeasure]
    (_hEq : ζ.toMeasure = factored U T A S m)
    (F : LatentRow (B := B) → ℝ) (_hF : Continuous F) (M : ℝ) (_hM : ∀ x, |F x| ≤ M) :
    Tendsto (fun i => ∫ x, F (actualRaw U T a r i x) ∂stdGaussian (V i))
      (U : Filter ℕ) (𝓝 (∫ x, F x ∂marginal U T A m)) := by
  have h := test_limit U T a r ζ _hζ (F ∘ extractRow 0)
    (_hF.comp (continuous_extract 0)) M (fun x => _hM _)
  have htar : (∫ x, F (extractRow 0 x) ∂(ζ : Measure (LatentJoint (B := B)))) =
      ∫ x, F x ∂marginal U T A m := by
    have hp := preserve_extract U T A S m 0
    rw [_hEq, ← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable _hF.measurable.aestronglyMeasurable).symm
  change Tendsto _ _ (𝓝 (∫ x, F (extractRow 0 x) ∂(ζ : Measure (LatentJoint (B := B))))) at h
  rw [htar] at h
  apply h.congr
  intro i
  let q := roleMap (rotation (T i) 0)
  have mp : MeasurePreserving q (stdGaussian (W i)) (stdGaussian (V i)) :=
    ⟨q.measurable,role_map_law _⟩
  have hm : Measurable (fun x => F (actualRaw U T a r i x)) := _hF.measurable.comp
    ((continuous_phaseOn (r i)).measurable.prodMk (measurable_pi_lambda _ fun s =>
      (sequence U T A ⟨s.1.1,s.1.2,s.2,0⟩ i).measurable_eval.complex_ofReal))
  rw [← mp.map_eq,integral_map mp.measurable.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg F (extract_source U T a r i x 0)

#print axioms test_limit
#print axioms row_limit
end BKLMCanonicalScalarTests
