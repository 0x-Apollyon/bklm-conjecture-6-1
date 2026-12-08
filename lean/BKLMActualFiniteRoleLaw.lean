module

public import BKLMSecondMomentTight
public import BKLMPrimitiveProbeInputs
public import BKLMWickRoleWeakLimit

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMActualFiniteRoleLaw
open BKLMActualTensorRead BKLMApproximantParts BKLMActualSplitSpan
open BKLMRolePolynomialPhase BKLMWickRoleCLT BKLMPrimitiveProbeInputs
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable {J : Type*} [Fintype J]
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "W" => fun i => WithLp 2 (V i × V i)
local notation "E" => EuclideanSpace ℝ J

variable (d : J → ℕ) (A : (j : J) → Seq (ω := ω) (d j+1))
variable (Q : ∀ i : ℕ, J → EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))

abbrev idx (i : ℕ) (j : J) := ↥(A j i).support

def law (i : ℕ) : ProbabilityMeasure E :=
  BKLMWickRoleWeakLimit.jointLaw ω (idx d A) d (fun i j => (A j i).coeff)
    (fun i j => (A j i).basis) Q i

omit [∀ i, DecidableEq (ω i)] in
theorem law_moment (hu : ∀ j, Uniform (A j)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ i, Integrable (fun z => ‖z‖^2) (law d A Q i).toMeasure) ∧
      ∀ i, (∫ z, ‖z‖^2 ∂(law d A Q i).toMeasure) ≤ C := by
  classical
  choose M hM hm using fun j => moment (A j) (hu j)
  let X (i : ℕ) (j : J) (x : W i) := (A j i).eval (roleMap (Q i j) x)
  let G (i : ℕ) := BKLMWickRoleWeakLimit.observe ω (idx d A) d (fun i j => (A j i).coeff)
    (fun i j => (A j i).basis) Q i
  have hG (i : ℕ) : Measurable (G i) :=
    BKLMWickRoleWeakLimit.observe_measurable ω (idx d A) d _ _ _ i
  have hmap (i : ℕ) (j : J) :
      MeasurePreserving (roleMap (Q i j)) (stdGaussian (W i)) (stdGaussian (V i)) :=
    ⟨(roleMap (Q i j)).measurable, role_map_law _⟩
  have hX (i : ℕ) (j : J) : Integrable (fun x => (X i j x)^2) (stdGaussian (W i)) := by
    have h := sq_read (A j) i
    change Integrable (fun x : V i => ((A j i).eval x)^2) (stdGaussian (V i)) at h
    rw [← (hmap i j).map_eq] at h
    exact h.comp_measurable (hmap i j).measurable
  have hEq (i : ℕ) (x : W i) : ‖G i x‖^2 = ∑ j, (X i j x)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hc : Continuous (fun z : E => ‖z‖^2) := continuous_norm.pow 2
  have hInt (i : ℕ) : Integrable (fun z => ‖z‖^2) (law d A Q i).toMeasure := by
    change Integrable (fun z : E => ‖z‖^2) ((stdGaussian (W i)).map (G i))
    apply (integrable_map_measure (hc.measurable.aestronglyMeasurable)
      (hG i).aemeasurable).2
    change Integrable (fun x => ‖G i x‖^2) (stdGaussian (W i))
    simp_rw [hEq]
    exact integrable_finsetSum _ (fun j _ => hX i j)
  refine ⟨∑ j, M j, Finset.sum_nonneg fun j _ => hM j, hInt, fun i => ?_⟩
  change (∫ z : E, ‖z‖^2 ∂(stdGaussian (W i)).map (G i)) ≤ _
  rw [integral_map (hG i).aemeasurable (hc.measurable.aestronglyMeasurable)]
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun j _ => hX i j)]
  apply Finset.sum_le_sum
  intro j _
  have h := sq_read (A j) i
  change Integrable (fun x : V i => ((A j i).eval x)^2) (stdGaussian (V i)) at h
  have hmap' : AEStronglyMeasurable (fun x : V i => ((A j i).eval x)^2)
      (Measure.map (roleMap (Q i j)) (stdGaussian (W i))) := by
    rw [(hmap i j).map_eq]
    exact h.aestronglyMeasurable
  have eq := integral_map (hmap i j).measurable.aemeasurable hmap'
  rw [(hmap i j).map_eq] at eq
  exact eq.symm.trans_le (hm j i)

omit [∀ i, DecidableEq (ω i)] in
theorem actual_weak (U : Ultrafilter ℕ) (hu : ∀ j, Uniform (A j)) :
    ∃ ν : ProbabilityMeasure E, Tendsto (law d A Q) (U : Filter ℕ) (𝓝 ν) := by
  obtain ⟨C,hC,hI,hB⟩ := law_moment d A Q hu
  exact BKLMSecondMomentTight.exists_ultrafilter_weak U _ hC hI hB

/-- The given finite Gaussian law is the actual weak limit on the original
ultrafilter if its covariance matches the primitive probe variances. -/
theorem actual_weak_gaussian (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hu : ∀ j, Uniform (A j))
    (hA : ∀ j ε, 0 < ε → ∀ᶠ i in (U : Filter ℕ), FlatGood (d j+1) (A j i).val ε)
    (G : ProbabilityMeasure E) (v : StrongDual ℝ E → ℝ)
    (hG : ∀ q, charFunDual G.toMeasure q = (Real.exp (-(v q / 2)) : ℂ))
    (hv : ∀ q, Tendsto (fun i => ∫ x, (roleProbe d (fun j => (A j i).coeff)
        (fun j => (A j i).basis) (Q i) (BKLMWickWeakLimit.weights q) x)^2
        ∂stdGaussian (W i)) (U : Filter ℕ) (𝓝 (v q))) :
    Tendsto (law d A Q) (U : Filter ℕ) (𝓝 G) := by
  obtain ⟨ν,hν⟩ := actual_weak d A Q U hu
  obtain ⟨κ,B,hκ,hB,hf,hn⟩ := finite_probe_inputs U hU d A hu hA
  have he := BKLMWickRoleWeakLimit.identify_role_joint_law ω (idx d A) d
    (fun i j => (A j i).coeff) (fun i j => (A j i).basis) Q ν G hν v hG hv κ hκ B hB hf hn
  exact he ▸ hν

#print axioms law_moment
#print axioms actual_weak
#print axioms actual_weak_gaussian
end BKLMActualFiniteRoleLaw
