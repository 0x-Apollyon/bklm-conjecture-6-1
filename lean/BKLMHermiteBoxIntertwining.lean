module

public import BKLMHermiteBoxMomentum
public import BKLMHermiteKernelDerivative
public import Mathlib.Analysis.Calculus.Deriv.Shift
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open scoped BigOperators Matrix
noncomputable section
namespace BKLMHermiteBoxIntertwining
open BKLMHermiteBoxMomentum BKLMHermiteKernelDerivative BKLMHermiteKernelGram BKLMHermiteKernelMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)

def modes (a : ι → Fin n) : Multi ι := fun i => (a i).val

omit [Fintype ι] [DecidableEq ι] in
theorem modes_injective : Function.Injective (modes (ι := ι) n) := by
  intro a b h
  funext i
  exact Fin.ext (congrFun h i)

theorem shifted_derivative (a : ι → Fin n) (i : ι) (x : ι → ℝ) :
    HasDerivAt (fun t => φ (modes n a) (shift x i t))
      (∑ k, deriv n i k a * φ (modes n k) x) 0 := by
  have hh := derivative_action n a i x
  have h0 : x i + (0:ℝ) = x i := add_zero _
  rw [← h0] at hh
  have h := hh.comp_const_add (x i) (0 : ℝ)
  simp_rw [evalBox_eq] at h
  exact h

/-- The actually commuting tensor-box operators can be used for the exact
midpoint intertwining, once the midpoint coefficient matrix is embedded in
that box. This statement concerns the actual Hermite evaluation, including
the upper padding where the kernel can be zero. -/
theorem box_midpoint_intertwining (r : ℝ) (q : MvPolynomial ι ℂ)
    (A : Matrix (ι → Fin n) (ι → Fin n) ℂ)
    (hA : ∀ x y : ι → ℝ, evalR q (midpoint r x y) = kernel (modes n) A x y) (i : ι) :
    deriv n i * A = A * (deriv n i)ᵀ := by
  apply kernel_injective (modes n) (modes_injective n)
  funext x y
  have hl := deriv_left (modes n) i (deriv n i) A x y (fun a => shifted_derivative n a i x)
  have hr := deriv_right (modes n) i (deriv n i) A x y (fun a => shifted_derivative n a i y)
  have he : (fun t : ℝ => kernel (modes n) A (shift x i t) y) =
      (fun t : ℝ => kernel (modes n) A x (shift y i t)) := by
    funext t
    rw [← hA, ← hA, shift_midpoint]
  rw [he] at hl
  exact hl.unique hr

#print axioms box_midpoint_intertwining
end BKLMHermiteBoxIntertwining
