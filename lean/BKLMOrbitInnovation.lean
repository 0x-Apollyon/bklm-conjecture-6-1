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
noncomputable section
namespace BKLMOrbitInnovation
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

def fixed (R : V →ₗ[ℝ] V) (x : V) : V := (1/3 : ℝ) • (x + R x + R (R x))
def moving (R : V →ₗ[ℝ] V) (x : V) : V := x - fixed R x

theorem fixed_rotate (R : V →ₗ[ℝ] V) (hR : ∀ v, R (R (R v)) = v) (x : V) :
    R (fixed R x) = fixed R x := by
  unfold fixed
  simp only [map_smul, map_add, hR]
  congr 1
  abel

theorem moving_cycle (R : V →ₗ[ℝ] V) (hR : ∀ v, R (R (R v)) = v) (x : V) :
    moving R x + R (moving R x) + R (R (moving R x)) = 0 := by
  have hF := fixed_rotate R hR x
  unfold moving
  simp only [map_sub, hF]
  have eq : x + R x + R (R x) = (3 : ℝ) • fixed R x := by
    rw [fixed, smul_smul]
    norm_num
  have ag : x - fixed R x + (R x - fixed R x) + (R (R x) - fixed R x) =
      x + R x + R (R x) - (fixed R x + fixed R x + fixed R x) := by abel
  rw [ag, eq]
  module

theorem fixed_moving_ortho (R : V →ₗ[ℝ] V) (hR : ∀ v, R (R (R v)) = v)
    (hI : ∀ v w, ⟪R v, R w⟫ = ⟪v,w⟫) (x : V) : ⟪fixed R x, moving R x⟫ = 0 := by
  let s := fixed R x
  let u := moving R x
  have hs : R s = s := fixed_rotate R hR x
  have h₁ : ⟪s,R u⟫ = ⟪s,u⟫ := by simpa only [hs] using hI s u
  have h₂ : ⟪s,R (R u)⟫ = ⟪s,u⟫ := by
    have h := hI s (R u)
    rw [hs,h₁] at h
    exact h
  have h := congrArg (fun w => ⟪s,w⟫) (moving_cycle R hR x)
  simp only [← show u = moving R x from rfl, inner_add_right, inner_zero_right, h₁, h₂] at h
  linarith

theorem cycle_pair (R : V →ₗ[ℝ] V) (hI : ∀ v w, ⟪R v, R w⟫ = ⟪v,w⟫)
    (u : V) (hcycle : u + R u + R (R u) = 0) :
    ⟪u,R u⟫ = -⟪u,u⟫/2 := by
  have he : R (R u) = -(u+R u) := eq_neg_of_add_eq_zero_right hcycle
  have h := hI (R u) (R u)
  rw [he, inner_neg_left, inner_neg_right, neg_neg, hI] at h
  simp only [inner_add_left, inner_add_right, hI] at h
  have hh : ⟪R u,u⟫ = ⟪u,R u⟫ := real_inner_comm ..
  linarith

def first (u : V) : V := ‖u‖⁻¹ • u
def second (R : V →ₗ[ℝ] V) (u : V) : V :=
  (Real.sqrt 3 * ‖u‖)⁻¹ • ((2 : ℝ) • R u + u)

theorem plane_gram (R : V →ₗ[ℝ] V) (hI : ∀ v w, ⟪R v, R w⟫ = ⟪v,w⟫)
    (u : V) (hcycle : u + R u + R (R u) = 0) (hu : 0 < ‖u‖) :
    ⟪first u,first u⟫ = 1 ∧ ⟪first u,second R u⟫ = 0 ∧
    ⟪second R u,second R u⟫ = 1 := by
  have h := cycle_pair R hI u hcycle
  have h' : ⟪R u,u⟫ = -⟪u,u⟫/2 := by rwa [real_inner_comm]
  have hroot : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  constructor
  · rw [first, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  constructor
  · rw [first, second, real_inner_smul_left, real_inner_smul_right,
      inner_add_right, real_inner_smul_right, h]
    ring
  · have hq : ⟪(2 : ℝ) • R u + u,(2 : ℝ) • R u + u⟫ = 3 * ‖u‖^2 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hI, h, h']
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [second, real_inner_smul_left, real_inner_smul_right, hq]
    field_simp
    exact hroot.symm

theorem plane_rotate (R : V →ₗ[ℝ] V) (u : V)
    (hcycle : u + R u + R (R u) = 0) :
    R (first u) = (-1/2 : ℝ) • first u + (Real.sqrt 3 / 2) • second R u ∧
    R (second R u) = (-Real.sqrt 3 / 2) • first u + (-1/2 : ℝ) • second R u := by
  have he : R (R u) = -(u + R u) := eq_neg_of_add_eq_zero_right hcycle
  have hroot : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have h₁ : (Real.sqrt 3 / 2) * (Real.sqrt 3 * ‖u‖)⁻¹ = 1/2 * ‖u‖⁻¹ := by
    rw [mul_inv_rev]
    field_simp [hne]
  have h₂ : (-Real.sqrt 3 / 2) * ‖u‖⁻¹ =
      (-3/2) * (Real.sqrt 3 * ‖u‖)⁻¹ := by
    rw [mul_inv_rev]
    field_simp [hne]
    rw [hroot]
  constructor
  · simp only [first, second, map_smul, smul_smul, h₁]
    module
  · simp only [first, second, map_smul, map_add, he, smul_smul, h₂]
    module

#print axioms fixed_rotate
#print axioms moving_cycle
#print axioms fixed_moving_ortho
#print axioms plane_gram
#print axioms plane_rotate
end BKLMOrbitInnovation
