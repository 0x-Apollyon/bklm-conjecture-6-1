module

public import BKLMCompat
public import BKLMWickRoleCLT
public import BKLMWickWeakLimit

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMWickRoleWeakLimit
open BKLMWickRoleCLT BKLMRolePolynomialPhase BKLMWickPureTensor BKLMWickProbeMean
open BKLMGradientProperFlattening BKLMWickIsometryMatrix

variable {I K : Type*} [Fintype K] (ι : I → Type*) [∀ i, Fintype (ι i)]
variable [∀ i, DecidableEq (ι i)] (A : I → K → Type*) [∀ i j, Fintype (A i j)]
local notation "V" => fun i => Euc (ι i)
local notation "W" => fun i => WithLp 2 (V i × V i)
local notation "S" => fun i => Euc (ι i ⊕ ι i)
local notation "E" => Euc K

def observe (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i)
    (Q : ∀ i, K → V i ≃ₗᵢ[ℝ] V i) (i : I) (x : W i) : E :=
  WithLp.toLp 2 (fun j => wick (p j+1) (c i j) (u i j) (roleMap (Q i j) x))

omit [Fintype K] [∀ i, DecidableEq (ι i)] in
theorem observe_merge (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i)
    (Q : ∀ i, K → V i ≃ₗᵢ[ℝ] V i) (i : I) (x : W i) :
    BKLMWickWeakLimit.observe (fun n => ι n ⊕ ι n) A p c
      (fun i j k => mergeLift (Q i j) (u i j k)) i (mergeSeeds x) = observe ι A p c u Q i x := by
  ext j
  simp only [BKLMWickWeakLimit.observe, observe, WithLp.ofLp_toLp, wick, direction_merge]

omit [∀ i, DecidableEq (ι i)] in
theorem observe_measurable (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i)
    (Q : ∀ i, K → V i ≃ₗᵢ[ℝ] V i) (i : I) : Measurable (observe ι A p c u Q i) := by
  have hh : (BKLMWickWeakLimit.observe (fun n => ι n ⊕ ι n) A p c
    (fun i j k => mergeLift (Q i j) (u i j k)) i) ∘ (mergeSeeds (ι := ι i)) =
    observe ι A p c u Q i := funext (observe_merge ι A p c u Q i)
  rw [← hh]
  exact (BKLMWickWeakLimit.observe_measurable (fun n => ι n ⊕ ι n) A p c
    (fun i j k => mergeLift (Q i j) (u i j k)) i).comp mergeSeeds.continuous.measurable

def jointLaw (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i)
    (Q : ∀ i, K → V i ≃ₗᵢ[ℝ] V i) (i : I) : ProbabilityMeasure E :=
  ProbabilityMeasure.map (⟨stdGaussian (W i), inferInstance⟩ : ProbabilityMeasure (W i))
    (observe_measurable ι A p c u Q i).fn

omit [∀ i, DecidableEq (ι i)] in
theorem jointLaw_merge (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i)
    (Q : ∀ i, K → V i ≃ₗᵢ[ℝ] V i) (i : I) :
    BKLMWickWeakLimit.jointLaw (fun n => ι n ⊕ ι n) A p c
      (fun i j k => mergeLift (Q i j) (u i j k)) i = jointLaw ι A p c u Q i := by
  apply Subtype.ext
  let O := BKLMWickWeakLimit.observe (fun n => ι n ⊕ ι n) A p c
    (fun i j k => mergeLift (Q i j) (u i j k)) i
  change (stdGaussian (S i)).map O = (stdGaussian (W i)).map (observe ι A p c u Q i)
  rw [← (merge_preserving (ι := ι i)).map_eq,
    Measure.map_map (BKLMWickWeakLimit.observe_measurable (fun n => ι n ⊕ ι n) A p c
      (fun i j k => mergeLift (Q i j) (u i j k)) i)
      (mergeSeeds (ι := ι i)).continuous.measurable]
  congr 1
  funext x
  exact observe_merge ι A p c u Q i x

/-- Identify any already existing finite primitive weak marginal with the
matching Gaussian law. The source measure is the actual Hilbert pair of
Gaussian seeds with the chosen role readout for every coordinate. -/
theorem identify_role_joint_law (p : K → ℕ) (c : ∀ i j, A i j → ℝ)
    (u : ∀ i j, A i j → V i) (Q : ∀ i, K → V i ≃ₗᵢ[ℝ] V i)
    {F : Filter I} [F.NeBot] (ν G : ProbabilityMeasure E)
    (hlim : Tendsto (jointLaw ι A p c u Q) F (𝓝 ν)) (v : StrongDual ℝ E → ℝ)
    (hG : ∀ q, charFunDual G.toMeasure q = (Real.exp (-(v q / 2)) : ℂ))
    (hv : ∀ q, Tendsto (fun i =>
      ∫ x, (roleProbe p (c i) (u i) (Q i) (BKLMWickWeakLimit.weights q) x)^2
        ∂stdGaussian (W i)) F (𝓝 (v q)))
    (κ : I → ℝ) (hκ : Tendsto κ F (𝓝 0)) (B : ℝ) (hB : 0 ≤ B)
    (hflat : ∀ i j a r, p j=a+r → 0<a →
      operatorBound a (r+1) (tensor (a+(r+1)) (c i j) (u i j)) (κ i))
    (hnorm : ∀ i j a r, p j=a+r → ∑ z, (tensor (a+(r+1)) (c i j) (u i j) z)^2 ≤ B) :
    ν = G := by
  let u' (i : I) (j : K) (k : A i j) := mergeLift (Q i j) (u i j k)
  refine BKLMWickWeakLimit.identify_joint_law (fun i => ι i ⊕ ι i) A p c u' ν G ?_ v hG ?_ κ hκ B hB ?_ ?_
  · have hm (i : I) :
        BKLMWickWeakLimit.jointLaw (fun i => ι i ⊕ ι i) A p c u' i = jointLaw ι A p c u Q i :=
      jointLaw_merge ι A p c u Q i
    exact hlim.congr fun i => (hm i).symm
  · intro q
    refine (hv q).congr' (Eventually.of_forall fun i => ?_)
    have h := integral_merge (ι := ι i) (fun x => (probe p (c i) (u' i)
      (BKLMWickWeakLimit.weights q) x)^2)
    simpa only [u',probe_merge] using h
  · intro i j a r hpr ha
    exact proper_bound_lift a (r+1) (mergeLift (Q i j)) (c i j) (u i j) (κ i)
      (hflat i j a r hpr ha)
  · intro i j a r hpr
    simp only [u', tensor_sq_merge]
    exact hnorm i j a r hpr

#print axioms identify_role_joint_law
end BKLMWickRoleWeakLimit
