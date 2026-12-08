module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory Set

namespace BKLMCharacteristicODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrating-factor estimate used for the joint characteristic function of
a finite probe of the graded Gaussian polynomials. The variance may be zero. -/
theorem compare (φ φ' r : ℝ → E) (a ε t : ℝ)
    (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hder : ∀ x, HasDerivAt φ (φ' x) x)
    (hode : ∀ x, φ' x = -(a*x) • φ x + r x)
    (hr : Continuous r)
    (hbound : ∀ x, 0 ≤ x → ‖r x‖ ≤ x * ε) :
    ‖φ t - Real.exp (-(a*t^2/2)) • φ 0‖ ≤ t^2/2*ε := by
  let g : ℝ → ℝ := fun x => Real.exp (a*x^2/2 - a*t^2/2)
  have hg (x : ℝ) : HasDerivAt g (g x * (a*x)) x := by
    unfold g
    have h := (((hasDerivAt_pow 2 x).const_mul a).div_const 2).sub_const (a*t^2/2)
    exact h.exp.congr_deriv (by dsimp [g]; ring)
  have hd (x : ℝ) : HasDerivAt (fun y => g y • φ y) (g x • r x) x := by
    have hh := (hg x).smul (hder x)
    change HasDerivAt (fun y => g y • φ y) _ x at hh
    convert hh using 1
    rw [hode, smul_add, smul_smul, mul_neg, neg_smul]
    abel
  have hcont : Continuous (fun x => g x • r x) := by
    exact (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt).smul hr
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hcont.intervalIntegrable 0 t)
  have hg0 : g 0 = Real.exp (-(a*t^2/2)) := by simp [g]
  have hgt : g t = 1 := by simp [g]
  rw [hg0, hgt, one_smul] at hf
  rw [← hf]
  trans ∫ x in 0..t, x * ε
  · refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ ?_
    · filter_upwards with x hx
      have h0 : 0 ≤ x := (le_of_lt hx.1)
      have hxt : x ≤ t := hx.2
      have hle : g x ≤ 1 := by
        change Real.exp (a*x^2/2 - a*t^2/2) ≤ 1
        rw [Real.exp_le_one_iff]
        have hs : x^2 ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxt) (add_nonneg ht h0)]
        linarith [mul_le_mul_of_nonneg_left hs ha]
      have hgpos : 0 ≤ g x := Real.exp_nonneg _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgpos]
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (by simpa using hbound x h0)
    · exact ((continuous_id.mul continuous_const).intervalIntegrable 0 t)
  · have hi (x : ℝ) : HasDerivAt (fun y : ℝ => y^2/2*ε) (x*ε) x := by
      have h := (((hasDerivAt_pow 2 x).div_const 2).mul_const ε)
      exact h.congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hi x)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 t)]
    simp

#print axioms compare
end BKLMCharacteristicODE
