module

public import BKLMHermiteAdjoint
public import Mathlib.MeasureTheory.Integral.Prod
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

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
