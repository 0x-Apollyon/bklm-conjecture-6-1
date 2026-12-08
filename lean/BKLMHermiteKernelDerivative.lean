module

public import BKLMHermiteKernelGram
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
namespace BKLMHermiteKernelDerivative

open BKLMHermiteTensor BKLMHermiteBasis BKLMHermiteLadder BKLMHermiteKernelMatrix BKLMHermiteKernelGram
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shift (x : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ := Function.update x i (x i + t)

variable (s : Finset (Multi ι))
variable (hs : ∀ (a : s) i n, n ≤ a.val i → Function.update a.val i n ∈ s)

def lower (i : ι) (a : s) : s :=
  ⟨Function.update a.val i (a.val i - 1), hs a i _ (Nat.sub_le ..)⟩

def derivativeMatrix (i : ι) : Matrix s s ℂ :=
  fun l a => if l = lower s hs i a then
    ((scal a.val : ℂ) * (a.val i : ℂ)) / (scal l.val : ℂ) else 0

theorem φ_deriv (i : ι) (a : s) (x : ι → ℝ) :
    HasDerivAt (fun t : ℝ => φ a.val (shift x i t))
      (∑ l : s, derivativeMatrix s hs i l a * φ l.val x) 0 := by
  classical
  let j := lower s hs i a
  rw [Finset.sum_eq_single j]
  · have hshift : HasDerivAt (fun t : ℝ => x i + t) 1 0 := (hasDerivAt_id 0).const_add _
    have hh := mode_hasDerivAt a.val x i
    have h0 : (fun t : ℝ => x i + t) (0 : ℝ) = x i := add_zero _
    rw [← h0] at hh
    have hh' := hh.comp (0 : ℝ) hshift
    simp only [mul_one] at hh'
    have hφ := hh'.ofReal_comp.const_mul (scal a.val : ℂ)
    refine hφ.congr_deriv ?_
    simp only [derivativeMatrix, j, if_true, φ, Complex.ofReal_mul]
    have hn : (scal (lower s hs i a).val : ℂ) ≠ 0 := by
      exact_mod_cast (scal_pos (lower s hs i a).val).ne'
    -- Clear the normalization denominator; the remaining equality is definitional.
    field_simp [hn]
    simp only [lower, Complex.ofReal_natCast]
  · intro l _ hl
    simp [derivativeMatrix, j, hl]
  · simp

theorem deriv_left {σ : Type*} [Fintype σ] (a : σ → Multi ι) (i : ι)
    (D A : Matrix σ σ ℂ) (x y : ι → ℝ)
    (hd : ∀ j, HasDerivAt (fun t : ℝ => φ (a j) (shift x i t))
      (∑ k, D k j * φ (a k) x) 0) :
    HasDerivAt (fun t : ℝ => kernel a A (shift x i t) y) (kernel a (D * A) x y) 0 := by
  unfold kernel
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => ((hd j).const_mul (A j l)).mul_const (φ (a l) y)))
  refine h.congr_deriv ?_
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ j, ∑ k, ∑ l, A j l * (D k j * φ (a k) x) * φ (a l) y := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ j, ∑ l, A j l * (D k j * φ (a k) x) * φ (a l) y := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem deriv_right {σ : Type*} [Fintype σ] (a : σ → Multi ι) (i : ι)
    (D A : Matrix σ σ ℂ) (x y : ι → ℝ)
    (hd : ∀ j, HasDerivAt (fun t : ℝ => φ (a j) (shift y i t))
      (∑ k, D k j * φ (a k) y) 0) :
    HasDerivAt (fun t : ℝ => kernel a A x (shift y i t)) (kernel a (A * Dᵀ) x y) 0 := by
  unfold kernel
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (hd l).const_mul (A j l * φ (a j) x)))
  refine h.congr_deriv ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

omit [Fintype ι] in
theorem shift_midpoint (r : ℝ) (x y : ι → ℝ) (i : ι) (t : ℝ) :
    midpoint r (shift x i t) y = midpoint r x (shift y i t) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [BKLMHermiteKernelMatrix.midpoint, shift, Function.update_self]
    ring
  · simp [BKLMHermiteKernelMatrix.midpoint, shift, Function.update_of_ne hj]

/-- An actual symmetric midpoint kernel yields the exact finite derivative
matrix intertwining. The formulas include the downward-closed zero padding. -/
theorem midpoint_intertwining (r : ℝ) (q : MvPolynomial ι ℂ) (A : Matrix s s ℂ)
    (hA : ∀ x y : ι → ℝ, evalR q (midpoint r x y) = kernel Subtype.val A x y) (i : ι) :
    derivativeMatrix s hs i * A = A * (derivativeMatrix s hs i)ᵀ := by
  classical
  apply kernel_injective (fun a : s => a.val) Subtype.val_injective
  funext x y
  have hl := deriv_left (fun a : s => a.val) i (derivativeMatrix s hs i) A x y
    (fun a => φ_deriv s hs i a x)
  have hr := deriv_right (fun a : s => a.val) i (derivativeMatrix s hs i) A x y
    (fun a => φ_deriv s hs i a y)
  have he : (fun t : ℝ => kernel Subtype.val A (shift x i t) y) =
      (fun t : ℝ => kernel Subtype.val A x (shift y i t)) := by
    funext t
    rw [← hA, ← hA, shift_midpoint]
  rw [he] at hl
  exact hl.unique hr

#print axioms φ_deriv
#print axioms midpoint_intertwining
end BKLMHermiteKernelDerivative
