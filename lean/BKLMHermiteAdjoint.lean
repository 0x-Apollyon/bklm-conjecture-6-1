module

public import Mathlib.Analysis.Calculus.Deriv.Linear
public import BKLMHermiteOrthogonal
public import BKLMHermiteLadder
public import Mathlib.Analysis.Complex.RealDeriv
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory Polynomial Complex
open scoped NNReal

noncomputable section
namespace BKLMHermiteAdjoint
open BKLMHermiteMehler BKLMHermiteLadder

local notation "γ" => gaussianReal 0 1
def pdf : ℝ → ℝ := gaussianPDFReal 0 1

theorem pdf_hasDerivAt (x : ℝ) :
    HasDerivAt pdf (-x * pdf x) x := by
  have hh : pdf = fun y : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(y^2/2)) := by
    ext y
    simp [pdf, gaussianPDFReal, div_eq_mul_inv]
  rw [hh]
  have h := (((hasDerivAt_pow 2 x).div_const 2).neg.exp).const_mul (√(2*Real.pi))⁻¹
  apply h.congr_deriv
  dsimp only [Pi.neg_apply]
  push_cast
  ring

theorem H_pdf_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => H n y * pdf y) (- (H (n+1) x * pdf x)) x := by
  apply ((H_hasDerivAt n x).mul (pdf_hasDerivAt x)).congr_deriv
  have hs := H_step n x
  linear_combination -(pdf x) * hs

theorem pdf_mul_integrable {f : ℝ → ℂ} (hf : Integrable f γ) :
    Integrable (fun x => (pdf x : ℂ) * f x) := by
  rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)] at hf
  have h := (integrable_withDensity_iff_integrable_smul'
    (μ := (volume : Measure ℝ)) (measurable_gaussianPDF 0 1)
    (ae_of_all _ (fun x => gaussianPDF_lt_top (μ := 0) (v := 1) (x := x)))).mp hf
  simpa [pdf, Complex.real_smul] using h

/-- Single-coordinate Hermite adjoint identity with a differentiable complex
test, not merely a polynomial. Integrability is measured in the actual
standard normal law. In particular it applies to a plane wave of a polynomial
when the displayed Hermite products are integrable. -/
theorem hermite_adjoint (n : ℕ) (f f' : ℝ → ℂ)
    (hd : ∀ x, HasDerivAt f (f' x) x)
    (h0 : Integrable (fun x => (H n x : ℂ) * f x) γ)
    (h1 : Integrable (fun x => (H (n+1) x : ℂ) * f x) γ)
    (h2 : Integrable (fun x => (H n x : ℂ) * f' x) γ) :
    (∫ x, (H (n+1) x : ℂ) * f x ∂γ) = ∫ x, (H n x : ℂ) * f' x ∂γ := by
  let u : ℝ → ℂ := fun x => ((H n x * pdf x : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun x => -((H (n+1) x * pdf x : ℝ) : ℂ)
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    simpa [u,u', Function.comp_def] using (Complex.ofRealCLM.hasDerivAt.scomp x (H_pdf_deriv n x))
  have huf' : Integrable (u * f') := by
    apply (pdf_mul_integrable h2).congr
    exact ae_of_all _ fun x => by simp [u, Pi.mul_apply]; ring
  have hu'f : Integrable (u' * f) := by
    apply (pdf_mul_integrable h1).neg.congr
    exact ae_of_all _ fun x => by simp [u', Pi.mul_apply]; ring
  have huf : Integrable (u * f) := by
    apply (pdf_mul_integrable h0).congr
    exact ae_of_all _ fun x => by simp [u, Pi.mul_apply]; ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => hu x) (fun x _ => hd x) huf' hu'f huf
  have he₁ : (∫ x, u x * f' x) = ∫ x, (H n x : ℂ) * f' x ∂γ := by
    rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [u, pdf, Complex.real_smul]; ring)
  have he₂ : (∫ x, u' x * f x) = -(∫ x, (H (n+1) x : ℂ) * f x ∂γ) := by
    rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0), ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [u', pdf, Complex.real_smul]; ring)
  rw [he₁, he₂, neg_neg] at h
  exact h.symm

#print axioms hermite_adjoint
end BKLMHermiteAdjoint
