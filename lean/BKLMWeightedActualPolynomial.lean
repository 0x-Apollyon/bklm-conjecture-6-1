module

public import BKLMWeightedPolynomialApprox
public import BKLMHermiteKernelMatrix
public import Mathlib.Algebra.MvPolynomial.Monad
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace BKLMWeightedActualPolynomial
open BKLMHermiteTensor BKLMHermiteOrthogonal BKLMHermiteMehler
open BKLMGaussianWeighted BKLMWeightedPolynomialApprox BKLMHermiteKernelMatrix

variable {ι : Type*} [Fintype ι]

def coordinateMode (i : ι) (n : ℕ) (r : ℝ) : MvPolynomial ι ℂ :=
  Polynomial.eval₂ ((MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ).comp Complex.ofRealHom)
    (MvPolynomial.C (r : ℂ) * MvPolynomial.X i) (hpoly n)

omit [Fintype ι] in
theorem coordinateMode_eval (i : ι) (n : ℕ) (r : ℝ) (x : ι → ℝ) :
    evalR (coordinateMode i n r) x = (H n (r * x i) : ℂ) := by
  unfold evalR coordinateMode
  rw [Polynomial.hom_eval₂]
  have he : ((MvPolynomial.eval (fun j => (x j : ℂ))).comp
      ((MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ).comp Complex.ofRealHom)) = Complex.ofRealHom := by
    ext z
    simp
  rw [he, show MvPolynomial.eval (fun j => (x j : ℂ))
    (MvPolynomial.C (r : ℂ) * MvPolynomial.X i) = ((r*x i : ℝ) : ℂ) by simp]
  change Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom (r*x i)) (hpoly n) = _
  rw [Polynomial.eval₂_at_apply, eval_hpoly]
  rfl

def actualSeries (t : Finset (Multi ι)) (a : Multi ι → ℂ) (r : ℝ) : MvPolynomial ι ℂ :=
  ∑ m ∈ t, MvPolynomial.C (a m) * ∏ i, coordinateMode i (m i) r

theorem actualSeries_eval (t : Finset (Multi ι)) (a : Multi ι → ℂ) (r : ℝ) (x : ι → ℝ) :
    evalR (actualSeries t a r) x = BKLMHermiteCorrelation.series t a (fun i => r*x i) := by
  unfold actualSeries BKLMHermiteCorrelation.series
  change MvPolynomial.eval (fun i => (x i : ℂ)) _ = _
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, mode, Complex.ofReal_prod]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact coordinateMode_eval i (m i) r x

/-- Weighted approximation produces a concrete multivariate polynomial in
the exact same representation as the finite kernel-matrix bridge. -/
theorem weighted_actual_approx (f : (ι → ℝ) → ℂ) (hf : Measurable f)
    (hf2 : MemLp f 2 (law2 ι)) (η : ℝ) (hη : 0 < η) :
    ∃ q : MvPolynomial ι ℂ,
      (∫⁻ x, weight ι x * ‖f x - evalR q x‖ₑ ^ (2:ℕ) ∂law ι) < ENNReal.ofReal η := by
  obtain ⟨t,a,ha⟩ := weighted_approx f hf hf2 η hη
  refine ⟨actualSeries t a (Real.sqrt 2)⁻¹, ?_⟩
  simpa only [actualSeries_eval, rescaled] using ha

#print axioms coordinateMode_eval
#print axioms weighted_actual_approx
end BKLMWeightedActualPolynomial
