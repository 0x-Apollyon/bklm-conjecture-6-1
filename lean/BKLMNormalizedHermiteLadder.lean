module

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
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open scoped BigOperators Matrix
noncomputable section
namespace BKLMNormalizedHermiteLadder
open BKLMHermiteMehler BKLMHermiteLadder

def normFactor (m : ℕ) : ℝ := (Real.sqrt (m.factorial : ℝ))⁻¹

theorem normFactor_pos (m : ℕ) : 0 < normFactor m := by
  unfold normFactor
  positivity

theorem normFactor_square (m : ℕ) : (normFactor m)^2 * (m.factorial : ℝ) = 1 := by
  unfold normFactor
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

theorem raise_ratio (m : ℕ) :
    normFactor m / normFactor (m+1) =
      normFactor (m+1) * (m+1 : ℕ) / normFactor m := by
  have h1 := normFactor_square m
  have h2 := normFactor_square (m+1)
  rw [Nat.factorial_succ, Nat.cast_mul] at h2
  have h3 : (normFactor m)^2 = (normFactor (m+1))^2 * ((m+1 : ℕ) : ℝ) := by
    apply mul_right_cancel₀ (b := (m.factorial : ℝ)) (by positivity)
    rw [h1, mul_assoc, h2]
  apply (div_eq_div_iff (normFactor_pos _).ne' (normFactor_pos _).ne').2
  rw [← pow_two, h3]
  ring

def phi1 (m : ℕ) (x : ℝ) : ℂ := (normFactor m : ℂ) * (H m x : ℂ)

def coefficient (m : ℕ) : ℂ := ((normFactor m : ℂ) * (m : ℂ)) / (normFactor (m-1) : ℂ)

theorem coefficient_real (m : ℕ) : star (coefficient m) = coefficient m := by
  simp [coefficient]

theorem coefficient_mul (m : ℕ) (x : ℝ) :
    coefficient m * phi1 (m-1) x = ((normFactor m : ℂ) * (m : ℂ)) * (H (m-1) x : ℂ) := by
  unfold coefficient phi1
  have he : (normFactor (m-1) : ℂ) ≠ 0 := by exact_mod_cast (normFactor_pos (m-1)).ne'
  field_simp

theorem phi1_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (phi1 m) (coefficient m * phi1 (m-1) x) x := by
  rw [coefficient_mul]
  have h := (H_hasDerivAt m x).ofReal_comp.const_mul (normFactor m : ℂ)
  have he : ((normFactor m : ℂ) * (m : ℂ)) * (H (m-1) x : ℂ) =
      (normFactor m : ℂ) * (((m : ℝ) * H (m-1) x : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [he]
  exact h

theorem phi1_position (m : ℕ) (x : ℝ) :
    (x : ℂ) * phi1 m x =
      coefficient (m+1) * phi1 (m+1) x + coefficient m * phi1 (m-1) x := by
  rw [coefficient_mul]
  have hC : coefficient (m+1) = (normFactor m : ℂ) / (normFactor (m+1) : ℂ) := by
    unfold coefficient
    rw [Nat.add_one_sub_one]
    exact_mod_cast (raise_ratio m).symm
  rw [hC]
  have he : (normFactor (m+1) : ℂ) ≠ 0 := by exact_mod_cast (normFactor_pos (m+1)).ne'
  unfold phi1
  have hX : (x : ℂ) * (H m x : ℂ) = (H (m+1) x : ℂ) + (m : ℂ) * (H (m-1) x : ℂ) := by
    exact_mod_cast H_step m x
  field_simp
  linear_combination (normFactor m : ℂ) * hX

#print axioms raise_ratio
#print axioms phi1_deriv
#print axioms phi1_position
end BKLMNormalizedHermiteLadder
