module

public import BKLMWickProperCLT
public import BKLMWickIsometryMatrix
public import BKLMWickRoleCovariance

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace BKLMWickRoleCLT

open BKLMWickRoleLift BKLMRolePolynomialPhase BKLMWickJetLeibniz
open BKLMWickPureTensor BKLMWickProbeMean BKLMPlaneWaveStein
open BKLMGradientProperFlattening BKLMWickIsometryMatrix

variable {ι : Type*} [Fintype ι]
local notation "V" => Euc ι
local notation "W" => WithLp 2 (V × V)
local notation "S" => Euc (ι ⊕ ι)

def mergeSeeds : W ≃ₗᵢ[ℝ] S :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : ι ⊕ ι => ℝ)).symm

def mergeLift (Q : V ≃ₗᵢ[ℝ] V) : V →ₗᵢ[ℝ] S :=
  (mergeSeeds (ι := ι)).toLinearIsometry.comp (roleLift Q)

theorem merge_preserving :
    MeasurePreserving (mergeSeeds (ι := ι)) (stdGaussian W) (stdGaussian S) :=
  ⟨mergeSeeds.continuous.measurable, stdGaussian_map (mergeSeeds (ι := ι))⟩

theorem integral_merge {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : S → G) : (∫ x : W, g (mergeSeeds x) ∂stdGaussian W) = ∫ x : S, g x ∂stdGaussian S :=
  merge_preserving.integral_comp mergeSeeds.toHomeomorph.toMeasurableEquiv.measurableEmbedding g

theorem direction_merge (Q : V ≃ₗᵢ[ℝ] V) (p : ℕ) (u : V) (x : W) :
    direction p (mergeLift Q u) (mergeSeeds x) = direction p u (roleMap Q x) := by
  rw [← direction_role Q]
  unfold direction
  change BKLMGaussianQuadraticJet.jet p ⟪mergeSeeds (roleLift Q u), mergeSeeds x⟫
      (-‖mergeSeeds (roleLift Q u)‖^2/2) = _
  rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]

theorem tensor_sq_merge {J : Type*} [Fintype J] (Q : V ≃ₗᵢ[ℝ] V) (p : ℕ)
    (c : J → ℝ) (u : J → V) :
    (∑ z, (tensor p c (fun j => mergeLift Q (u j)) z)^2) =
      ∑ z, (tensor p c u z)^2 := by
  simp only [pow_two, tensor_gram, LinearIsometry.inner_map_map]

variable {K : Type*} [Fintype K] {A : K → Type*} [∀ j, Fintype (A j)]

def roleProbe (p : K → ℕ) (c : ∀ j, A j → ℝ) (u : ∀ j, A j → V)
    (Q : K → V ≃ₗᵢ[ℝ] V) (θ : K → ℝ) (x : W) : ℝ :=
  ∑ j, θ j * wick (p j+1) (c j) (u j) (roleMap (Q j) x)

theorem probe_merge (p : K → ℕ) (c : ∀ j, A j → ℝ) (u : ∀ j, A j → V)
    (Q : K → V ≃ₗᵢ[ℝ] V) (θ : K → ℝ) (x : W) :
    probe p c (fun j k => mergeLift (Q j) (u j k)) θ (mergeSeeds x) =
      roleProbe p c u Q θ x := by
  simp only [probe, roleProbe, wick, direction_merge]

/-- The actual finite common-role Wick probes inherit the checked
Euclidean Stein characteristic limit, without replacing roles by
independent marginals. -/
theorem role_characteristic_limit {I : Type*} (ι : I → Type*)
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (A : I → K → Type*) [∀ i j, Fintype (A i j)]
    (p : K → ℕ)
    (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → Euc (ι i))
    (Q : ∀ i, K → Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (θ : K → ℝ) {F : Filter I} (v t : ℝ) (ht : 0 ≤ t)
    (hv : Tendsto (fun i => ∫ x, (roleProbe p (c i) (u i) (Q i) θ x)^2
      ∂stdGaussian (WithLp 2 (Euc (ι i) × Euc (ι i)))) F (𝓝 v))
    (κ : I → ℝ) (hκ : Tendsto κ F (𝓝 0)) (B : ℝ) (hB : 0 ≤ B)
    (hflat : ∀ i j a r, p j=a+r → 0<a →
      operatorBound a (r+1) (tensor (a+(r+1)) (c i j) (u i j)) (κ i))
    (hnorm : ∀ i j a r, p j=a+r → ∑ z, (tensor (a+(r+1)) (c i j) (u i j) z)^2 ≤ B) :
    Tendsto (fun i => characteristic (stdGaussian (WithLp 2 (Euc (ι i) × Euc (ι i))))
      (roleProbe p (c i) (u i) (Q i) θ) t) F (𝓝 (Real.exp (-(v*t^2/2)) : ℂ)) := by
  let u' (i : I) (j : K) (k : A i j) := mergeLift (Q i j) (u i j k)
  have hvar (i : I) :
      (∫ x, (probe p (c i) (u' i) θ x)^2 ∂stdGaussian (Euc (ι i ⊕ ι i))) =
      ∫ x, (roleProbe p (c i) (u i) (Q i) θ x)^2 ∂stdGaussian (WithLp 2 (Euc (ι i) × Euc (ι i))) := by
    rw [← integral_merge]
    simp only [u',probe_merge]
  have hchar (i : I) :
      characteristic (stdGaussian (Euc (ι i ⊕ ι i))) (probe p (c i) (u' i) θ) t =
      characteristic (stdGaussian (WithLp 2 (Euc (ι i) × Euc (ι i)))) (roleProbe p (c i) (u i) (Q i) θ) t := by
    unfold characteristic
    rw [← integral_merge]
    simp only [u',probe_merge]
  have h := BKLMWickProperCLT.proper_characteristic_limit (fun i => ι i ⊕ ι i) A p c u' θ v t ht
    (by simpa only [hvar] using hv) κ hκ B hB
    (fun i j a r hpr ha => proper_bound_lift a (r+1) (mergeLift (Q i j)) (c i j) (u i j) (κ i)
      (hflat i j a r hpr ha))
    (fun i j a r hpr => by
      simp only [u', tensor_sq_merge]
      exact hnorm i j a r hpr)
  simpa only [hchar] using h

#print axioms role_characteristic_limit
end BKLMWickRoleCLT
