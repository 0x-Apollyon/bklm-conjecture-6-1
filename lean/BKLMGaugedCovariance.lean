module

public import Mathlib.Analysis.InnerProductSpace.Basic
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
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open scoped RealInnerProductSpace

namespace BKLMGaugedCovariance

variable {E : Type*} [NormedAddCommGroup E]

theorem three_norm_sum (x y z : E) : ‖x + y + z‖^2 ≤ 3*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have hu : ‖x+y+z‖ ≤ ‖x‖+‖y‖+‖z‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hu 2
  nlinarith only [hs, sq_nonneg (‖x‖-‖y‖), sq_nonneg (‖x‖-‖z‖), sq_nonneg (‖y‖-‖z‖)]

/-- A constant off-diagonal covariance block has a 3/4 spectral lower
bound throughout the relevant range, without finite matrices. -/
theorem uniform_lower (c : ℝ) (h₁ : -(1/8:ℝ) ≤ c) (h₂ : c ≤ (1/4:ℝ))
    (x y z : E) :
    (3/4:ℝ)*(‖x‖^2+‖y‖^2+‖z‖^2) ≤
      (1-c)*(‖x‖^2+‖y‖^2+‖z‖^2) + c*‖x+y+z‖^2 := by
  let S := ‖x‖^2+‖y‖^2+‖z‖^2
  have hS : 0 ≤ S := by unfold S; positivity
  change (3/4:ℝ)*S ≤ (1-c)*S+c*‖x+y+z‖^2
  by_cases h : 0 ≤ c
  · have hL := mul_le_mul_of_nonneg_right (show (3/4:ℝ) ≤ 1-c by linarith) hS
    linarith [mul_nonneg h (sq_nonneg ‖x+y+z‖)]
  · have hh : c*‖x+y+z‖^2 ≥ c*(3*S) :=
      mul_le_mul_of_nonpos_left (three_norm_sum x y z) (le_of_not_ge h)
    have hL := mul_le_mul_of_nonneg_right (show (3/4:ℝ) ≤ 1+2*c by linarith) hS
    nlinarith only [hL, hh]

theorem grade_coeff_range (k : ℕ) (hk : 2 ≤ k) :
    -(1/8:ℝ) ≤ (-(1/2:ℝ))^k ∧ (-(1/2:ℝ))^k ≤ 1/4 := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · norm_num
  have hb : |(-(1/2:ℝ))^k| ≤ 1/8 := by
    rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    exact (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num) (show 3 ≤ k by omega)).trans (by norm_num)
  obtain ⟨h₁, h₂⟩ := abs_le.mp hb
  exact ⟨h₁, by linarith⟩

/-- Even after undoing the unitary gauge and subtracting the original
shared diagonal of variance 1/12, the residual has a 1/2 lower bound. -/
theorem residual_lower [NormedSpace ℝ E] (k : ℕ) (hk : 2 ≤ k)
    (U V W : E ≃ₗᵢ[ℝ] E) (x y z : E) :
    (1/2:ℝ)*(‖x‖^2+‖y‖^2+‖z‖^2) ≤
      (1-(-(1/2:ℝ))^k)*(‖x‖^2+‖y‖^2+‖z‖^2) +
      (-(1/2:ℝ))^k*‖U x+V y+W z‖^2 - (1/12:ℝ)*‖x+y+z‖^2 := by
  obtain ⟨h₁,h₂⟩ := grade_coeff_range k hk
  have h := uniform_lower _ h₁ h₂ (U x) (V y) (W z)
  simp only [LinearIsometryEquiv.norm_map] at h
  linarith only [h, three_norm_sum x y z]

/-- Expanding the gauge on three actual vectors produces the constant
off-diagonal form, with the original coordinate norms unchanged. -/
theorem gauge_form [InnerProductSpace ℝ E] (c : ℝ) (U V W : E ≃ₗᵢ[ℝ] E) (x y z : E) :
    ‖x‖^2+‖y‖^2+‖z‖^2 +
        2*c*(⟪U x,V y⟫ + ⟪U x,W z⟫ + ⟪V y,W z⟫) =
      (1-c)*(‖x‖^2+‖y‖^2+‖z‖^2) + c*‖U x+V y+W z‖^2 := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, U.norm_map, V.norm_map, W.norm_map]
  ring

#print axioms gauge_form
#print axioms three_norm_sum
#print axioms uniform_lower
#print axioms grade_coeff_range
#print axioms residual_lower
end BKLMGaugedCovariance
