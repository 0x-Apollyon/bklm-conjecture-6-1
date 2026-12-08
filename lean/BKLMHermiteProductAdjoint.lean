module

public import BKLMHermiteAdjoint
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace BKLMHermiteProductAdjoint
open BKLMHermiteMehler BKLMHermiteAdjoint
variable {X : Type*} [MeasurableSpace X]
local notation "γ" => gaussianReal 0 1

/-- Average the single-coordinate adjoint over arbitrary remaining coordinates.
No bound on their dimension and no regularity in their directions is used. -/
theorem adjoint_prod (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (f f' : X × ℝ → ℂ)
    (hd : ∀ᵐ z ∂μ, ∀ x, HasDerivAt (fun y => f (z,y)) (f' (z,x)) x)
    (h0 : Integrable (fun p => (H n p.2 : ℂ) * f p) (μ.prod γ))
    (h1 : Integrable (fun p => (H (n+1) p.2 : ℂ) * f p) (μ.prod γ))
    (h2 : Integrable (fun p => (H n p.2 : ℂ) * f' p) (μ.prod γ)) :
    (∫ p, (H (n+1) p.2 : ℂ) * f p ∂μ.prod γ) =
      ∫ p, (H n p.2 : ℂ) * f' p ∂μ.prod γ := by
  rw [integral_prod _ h1, integral_prod _ h2]
  apply integral_congr_ae
  filter_upwards [hd, h0.prod_right_ae, h1.prod_right_ae, h2.prod_right_ae] with z hz h₀ h₁ h₂
  exact hermite_adjoint n (fun x => f (z,x)) (fun x => f' (z,x)) hz h₀ h₁ h₂

#print axioms adjoint_prod
end BKLMHermiteProductAdjoint
