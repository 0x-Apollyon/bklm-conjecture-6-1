module

public import BKLMWickProbeGaussianLimit

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace BKLMWickProperCLT
open BKLMWickPureTensor BKLMWickProbeMean BKLMPlaneWaveStein
open BKLMGradientProperFlattening BKLMGradientProperL1 BKLMWickProbeGaussianLimit
variable {L K : Type*} [Fintype K] (δ : L → Type*) [∀ i, Fintype (δ i)]
variable [∀ i, DecidableEq (δ i)] (A : L → K → Type*) [∀ i j, Fintype (A i j)]
local notation "V" => fun i => EuclideanSpace ℝ (δ i)
local notation "γ" => fun i => stdGaussian (V i)

/-- A fixed finite real probe of actual Wick tensors on a shared Gaussian
seed converges to the predicted Gaussian characteristic function if its
second moments converge and all feature tensors have vanishing proper
flattening bounds and bounded squared Frobenius norms. Both the feature
ranks and seed dimensions may vary. There is no nonsingularity requirement. -/
theorem proper_characteristic_limit
    (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i)
    (θ : K → ℝ) {F : Filter L} (v t : ℝ) (ht : 0 ≤ t)
    (hv : Tendsto (fun i => ∫ x, (probe p (c i) (u i) θ x)^2 ∂γ i) F (𝓝 v))
    (κ : L → ℝ) (hκ : Tendsto κ F (𝓝 0)) (B : ℝ) (hB : 0 ≤ B)
    (hflat : ∀ i j a r, p j=a+r → 0<a →
      operatorBound a (r+1) (tensor (a+(r+1)) (c i j) (u i j)) (κ i))
    (hnorm : ∀ i j a r, p j=a+r → ∑ z, (tensor (a+(r+1)) (c i j) (u i j) z)^2 ≤ B) :
    Tendsto (fun i => characteristic (γ i) (probe p (c i) (u i) θ) t)
      F (𝓝 (Real.exp (-(v*t^2/2)) : ℂ)) := by
  apply characteristic_limit δ A p c u θ v t ht hv
  intro j k
  exact proper_gradient_L1_limit δ (fun i => A i j) (fun i => A i k)
    (p j) (p k) (fun i => c i j) (fun i => c i k) (fun i => u i j) (fun i => u i k) κ hκ B hB
    (fun i r a _ h₁ _ ha => hflat i j a r (by omega) ha)
    (fun i r _ b _ h₂ hb => hflat i k b r (by omega) hb)
    (fun i r a h₁ => hnorm i j a r (by omega))
    (fun i r b h₂ => hnorm i k b r (by omega))

#print axioms proper_characteristic_limit
end BKLMWickProperCLT
