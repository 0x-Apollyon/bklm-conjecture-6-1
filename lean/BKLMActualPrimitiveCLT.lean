module

public import BKLMPrimitiveProbeInputs
public import BKLMWickRoleCLT

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMActualPrimitiveCLT
open BKLMActualTensorRead BKLMApproximantParts BKLMActualSplitSpan
open BKLMWickRoleCLT BKLMRolePolynomialPhase BKLMPlaneWaveStein
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)]
variable {J : Type*} [Fintype J]
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "W" => fun i => WithLp 2 (V i × V i)

theorem exists_variance_limit (U : Ultrafilter ℕ) (d : J → ℕ)
    (A : (j : J) → Seq (ω := ω) (d j+1)) (hu : ∀ j, Uniform (A j))
    (Q : ∀ i, J → V i ≃ₗᵢ[ℝ] V i) (θ : J → ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧
      Tendsto (fun i => ∫ x, (roleProbe d (fun j => (A j i).coeff)
        (fun j => (A j i).basis) (Q i) θ x)^2 ∂stdGaussian (W i)) (U : Filter ℕ) (𝓝 v) := by
  choose L hL hL' using fun j => moment (A j) (hu j)
  let X (i : ℕ) (j : J) (x : W i) := (A j i).eval (roleMap (Q i j) x)
  have hmap (i : ℕ) (j : J) :
      MeasurePreserving (roleMap (Q i j)) (stdGaussian (W i)) (stdGaussian (V i)) :=
    ⟨(roleMap (Q i j)).measurable, role_map_law _⟩
  have hL'' (i : ℕ) (j : J) :
      (∫ x, (X i j x)^2 ∂stdGaussian (W i)) ≤ L j := by
    have hs : AEStronglyMeasurable (fun x => (BKLMApproximantParts.read (A j) i x)^2)
        (Measure.map (roleMap (Q i j)) (stdGaussian (W i))) := by
      rw [(hmap i j).map_eq]
      exact (sq_read (A j) i).aestronglyMeasurable
    have hh := integral_map (hmap i j).measurable.aemeasurable hs
    rw [(hmap i j).map_eq] at hh
    exact hh.symm.trans_le (hL' j i)
  let F (i : ℕ) := ∫ x, (roleProbe d (fun j => (A j i).coeff)
        (fun j => (A j i).basis) (Q i) θ x)^2 ∂stdGaussian (W i)
  let B : ℝ := (Fintype.card J : ℝ) * ∑ j, (θ j)^2 * L j
  have hF (i : ℕ) : F i ∈ Set.Icc 0 B := by
    refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
    have hX (j : J) : Integrable (fun x => (X i j x)^2) (stdGaussian (W i)) := by
      have hi := sq_read (A j) i
      change Integrable (fun x : V i => ((A j i).eval x)^2) (stdGaussian (V i)) at hi
      rw [← (hmap i j).map_eq] at hi
      exact hi.comp_measurable (hmap i j).measurable
    have hXX (j : J) : Integrable (fun x => (θ j)^2 * (X i j x)^2) (stdGaussian (W i)) :=
      (hX j).const_mul _
    have hP (j : J) : MemLp (fun x => θ j * X i j x) 2 (stdGaussian (W i)) :=
      (((A j i).memLp_eval).comp_measurePreserving (hmap i j)).const_mul _
    have hp : MemLp (fun x => ∑ j, θ j * X i j x) 2 (stdGaussian (W i)) :=
      memLp_finsetSum _ (fun j _ => hP j)
    have hsq : Integrable (fun x => (roleProbe d (fun j => (A j i).coeff)
        (fun j => (A j i).basis) (Q i) θ x)^2) (stdGaussian (W i)) := by
      apply (hp.integrable_mul hp).congr
      exact ae_of_all _ (fun x => (pow_two _).symm)
    calc
      F i ≤ ∫ x, (Fintype.card J : ℝ) * ∑ j, (θ j)^2 * (X i j x)^2 ∂stdGaussian (W i) := by
        apply integral_mono hsq ((integrable_finsetSum _ (fun j _ => hXX j)).const_mul _)
        intro x
        let f : J → ℝ := fun _ => 1
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun j => θ j * X i j x)
        simpa [F, f, roleProbe, X, ST.eval, mul_pow] using h
      _ ≤ B := by
        unfold B
        rw [integral_const_mul, integral_finsetSum _ (fun j _ => hXX j)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro j _
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hL'' i j) (sq_nonneg _)
  have he : ∀ᶠ z in (U.map F : Filter ℝ), z ∈ Set.Icc 0 B := by
    change ∀ᶠ i in (U : Filter ℕ), F i ∈ Set.Icc 0 B
    exact Eventually.of_forall hF
  obtain ⟨v, hv, ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map F) he
  exact ⟨v, hv.1, ht⟩

theorem actual_role_limit (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (d : J → ℕ) (A : (j : J) → Seq (ω := ω) (d j+1))
    (hu : ∀ j, Uniform (A j))
    (hA : ∀ j ε, 0 < ε → ∀ᶠ i in (U : Filter ℕ), FlatGood (d j+1) (A j i).val ε)
    (Q : ∀ i, J → V i ≃ₗᵢ[ℝ] V i) (θ : J → ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧ ∀ t : ℝ, 0 ≤ t → Tendsto (fun i =>
      characteristic (stdGaussian (W i)) (roleProbe d (fun j => (A j i).coeff)
        (fun j => (A j i).basis) (Q i) θ) t)
      (U : Filter ℕ) (𝓝 (Real.exp (-(v*t^2/2)) : ℂ)) := by
  classical
  obtain ⟨κ, B, hκ, hB, hf, hn⟩ := BKLMPrimitiveProbeInputs.finite_probe_inputs U hU d A hu hA
  obtain ⟨v, hv, hlim⟩ := exists_variance_limit U d A hu Q θ
  refine ⟨v,hv, fun t ht => ?_⟩
  let D (i : ℕ) (j : J) := ↥(A j i).support
  exact role_characteristic_limit ω D d (fun i j => (A j i).coeff) (fun i j => (A j i).basis)
    Q θ v t ht hlim κ hκ B hB hf hn

#print axioms actual_role_limit
end BKLMActualPrimitiveCLT
