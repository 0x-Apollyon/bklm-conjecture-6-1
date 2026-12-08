module

public import BKLMPolynomialBlockApprox
public import BKLMBoxTestStability
public import BKLMCanonicalRecurrenceSplice

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace BKLMOriginalScalarApprox
open BKLMActualFeatureClass BKLMFiniteSeedUpdate BKLMPrimitiveScalarBridge
open BKLMPolynomialBlockApprox BKLMApproxTightExpression BKLMBoxTestStability
open BKLMCountableExpression BKLMProductDisagreement BKLMFiniteCylinderApprox
open BKLMRolePolynomialPhase BKLMLowFrequencyPolynomial BKLMFeaturePhaseSplit
open BKLMTwoPhase BKLMCompactPhases BKLMPairPolynomialLimit BKLMActualCountablePrimitives

local instance {B : Type*} [Countable B] : Countable (Multiplicative B) :=
  inferInstanceAs (Countable B)
local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "γ" => fun i : ℕ => stdGaussian (V i)

def polynomials (F : Feature ω) (lo : ℕ → ∀ i, V i) (j i : ℕ) : MvPolynomial (ω i) ℂ :=
  if j.unpair.2 < 2 then F.polynomial j.unpair.1 i else lowPoly (lo j.unpair.1 i)

def degree (F : Feature ω) (j : ℕ) : ℕ :=
  if j.unpair.2 < 2 then F.degree j.unpair.1 else 2

def projection (j : ℕ) : ℂ →ₗ[ℝ] ℝ :=
  if j.unpair.2 = 1 then Complex.imCLM.toLinearMap else Complex.reCLM.toLinearMap

theorem projection_norm (j : ℕ) (z : ℂ) : |projection j z| ≤ ‖z‖ := by
  unfold projection
  split
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

def value (F : Feature ω) (lo : ℕ → ∀ i, V i) (j i : ℕ) (x : V i) : ℝ :=
  projection j (polynomialValue (polynomials F lo j i) x)

omit [∀ i, DecidableEq (ω i)] in
theorem actual_coordinates (F : Feature ω) (lo : ℕ → ∀ i, V i) (n i : ℕ) (x : V i) :
    value F lo (Nat.pair n 0) i x = (polynomialValue (F.polynomial n i) x).re ∧
    value F lo (Nat.pair n 1) i x = (polynomialValue (F.polynomial n i) x).im ∧
    value F lo (Nat.pair n 2) i x = ⟪lo n i,x⟫ := by
  refine ⟨?_,?_,?_⟩
  · simp [value,polynomials,projection]
  · simp [value,polynomials,projection]
  · have h := BKLMLowFrequencyPolynomial.eval (lo n i) x.ofLp
    change BKLMHermiteKernelMatrix.evalR (lowPoly (lo n i)) x.ofLp = (⟪lo n i,x⟫ : ℂ) at h
    have h' := congrArg Complex.re h
    simpa [value,polynomials,projection,polynomialValue] using h'

theorem extract_polynomials (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (T : ∀ i, V i ≃ₗᵢ[ℝ] V i) (F : Feature ω) (lo : ℕ → ∀ i, V i)
    (hlo : ∀ n, ∃ B : ℝ, ∀ i, energy (lowPoly (lo n i)) ≤ B) :
    ∃ q : ℕ → Label ω,
      (∀ j ε, 0 < ε → ∀ᶠ i in (U : Filter ℕ),
        BKLMActualSplitSpan.FlatGood (q j).1 ((q j).2.val i).val ε) ∧
      ∀ j, (∀ i, Measurable (value F lo j i)) ∧ Tight (U : Filter ℕ) γ (value F lo j) ∧
        Approx (U : Filter ℕ) γ (blockSeq U T q) (value F lo j) := by
  classical
  have hp (j i : ℕ) : degreeWitness (degree F j) (polynomials F lo j i) := by
    unfold degree polynomials
    by_cases h : j.unpair.2 < 2
    · simpa only [if_pos h] using F.degree_bound j.unpair.1 i
    · simpa only [if_neg h] using of_total_degree 1 _ (BKLMLowFrequencyPolynomial.degree (lo j.unpair.1 i))
  have hB (j : ℕ) : ∃ B : ℝ, ∀ i, energy (polynomials F lo j i) ≤ B := by
    unfold polynomials
    split
    · exact F.energy_bound _
    · exact hlo _
  choose B hB using hB
  obtain ⟨q,hq,hApprox⟩ := approximate_polynomials U hU T (polynomials F lo) (degree F)
    B hp hB projection projection_norm
  refine ⟨q,hq,fun j => ⟨?_,?_,hApprox j⟩⟩
  · intro i
    apply (projection j).continuous_of_finiteDimensional.measurable.comp
    exact (BKLMWeightedMidpointApprox.measurable_eval _).comp
      (MeasurableEquiv.toLp 2 (ω i → ℝ)).symm.measurable
  · have hpLp (i : ℕ) : MemLp (polynomialValue (polynomials F lo j i)) 2 (γ i) := by
      obtain ⟨c,hc⟩ := hp j i
      have hh : MemLp (BKLMHermiteKernelMatrix.evalR (polynomials F lo j i)) 2
          (BKLMHermiteTensor.law (ω i)) := by
        rw [funext hc]
        exact memLp_finsetSum _ fun a _ => (BKLMHermiteKernelGram.memLp_φ a).const_mul _
      let e := MeasurableEquiv.toLp 2 (ω i → ℝ)
      have mp : MeasurePreserving e (BKLMHermiteTensor.law (ω i)) (γ i) :=
        ⟨e.measurable,map_pi_eq_stdGaussian⟩
      exact hh.comp_measurePreserving mp.symm
    have hMp (i : ℕ) : MemLp (value F lo j i) 2 (γ i) :=
      (projection j).toContinuousLinearMap.comp_memLp' (hpLp i)
    refine tight_of_sq (fun i => (projection j).continuous_of_finiteDimensional.measurable.comp
      ((BKLMWeightedMidpointApprox.measurable_eval _).comp (MeasurableEquiv.toLp 2 (ω i → ℝ)).symm.measurable))
      (fun i => (hMp i).integrable_sq) (le_max_right (B j) 0) (Eventually.of_forall ?_)
    intro i
    refine (integral_mono (hMp i).integrable_sq ((memLp_two_iff_integrable_sq_norm (hpLp i).aestronglyMeasurable).mp (hpLp i)) ?_).trans
      ((hB j i).trans (le_max_left _ _))
    intro x
    change (value F lo j i x)^2 ≤ ‖polynomialValue (polynomials F lo j i) x‖^2
    rw [← sq_abs (value F lo j i x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (projection_norm j _) _

#print axioms extract_polynomials
end BKLMOriginalScalarApprox
