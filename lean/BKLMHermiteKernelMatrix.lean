module

public import BKLMHermiteDegreeSpan
public import BKLMHermiteBasis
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
open scoped BigOperators Matrix
noncomputable section
namespace BKLMHermiteKernelMatrix

open BKLMHermiteTensor BKLMHermiteBasis BKLMHermiteCorrelation BKLMHermiteDegreeSpan
variable {ι : Type*} [Fintype ι]

abbrev Multi (ι : Type*) := ι → ℕ

def φ (a : Multi ι) (x : ι → ℝ) : ℂ := (scal a : ℂ) * (mode a x : ℂ)

def midpoint (r : ℝ) (x y : ι → ℝ) : ι → ℝ := fun i => r*(x i+y i)

def evalR (q : MvPolynomial ι ℂ) (x : ι → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => (x i : ℂ)) q

def model (r : ℝ) (q : MvPolynomial ι ℂ) : MvPolynomial (ι ⊕ ι) ℂ :=
  MvPolynomial.bind₁
    (fun i => MvPolynomial.C (r : ℂ) * (MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i))) q

omit [Fintype ι] in
theorem model_eval (r : ℝ) (q : MvPolynomial ι ℂ) (x y : ι → ℝ) :
    evalR (model r q) (Sum.elim x y) = evalR q (midpoint r x y) := by
  unfold evalR model midpoint
  change MvPolynomial.aeval _ (MvPolynomial.bind₁ _ _) = MvPolynomial.aeval _ _
  rw [MvPolynomial.aeval_bind₁]
  apply congrArg (fun f : ι → ℂ => MvPolynomial.aeval f q)
  funext i
  simp

def leftMode (k : Multi (ι ⊕ ι)) : Multi ι := fun i => k (Sum.inl i)
def rightMode (k : Multi (ι ⊕ ι)) : Multi ι := fun i => k (Sum.inr i)

def splitMode (k : Multi (ι ⊕ ι)) : Multi ι × Multi ι := (leftMode k, rightMode k)

omit [Fintype ι] in
theorem join_split (k : Multi (ι ⊕ ι)) :
    Sum.elim (splitMode k).1 (splitMode k).2 = k := by
  funext i
  cases i <;> rfl

omit [Fintype ι] in
theorem split_injective : Function.Injective (splitMode (ι := ι)) := by
  intro a b h
  rw [← join_split a, ← join_split b, h]

theorem mode_split (k : Multi (ι ⊕ ι)) (x y : ι → ℝ) :
    mode k (Sum.elim x y) = (mode (leftMode k) x) * mode (rightMode k) y := by
  unfold mode leftMode rightMode
  rw [Fintype.prod_sum_type]
  rfl

variable [DecidableEq ι]

def kernel {σ : Type*} [Fintype σ] (a : σ → Multi ι)
    (A : Matrix σ σ ℂ) (x y : ι → ℝ) : ℂ :=
  ∑ i, ∑ j, A i j * φ (a i) x * φ (a j) y

/-- An actual, pointwise finite matrix model of the Gaussian polynomial kernel.
The finite index is a set of genuine Hermite modes, without repeated indices. -/
theorem exists_kernel_matrix (r : ℝ) (q : MvPolynomial ι ℂ) :
    ∃ (s : Finset (Multi ι)) (A : Matrix s s ℂ), Aᵀ = A ∧
      (∀ (a : s) i n, n ≤ a.val i → Function.update a.val i n ∈ s) ∧
      ∀ x y : ι → ℝ, evalR q (midpoint r x y) = kernel Subtype.val A x y := by
  classical
  let p := model r q
  obtain ⟨t, c, hdeg, hc⟩ := polynomial_expansion p p.totalDegree le_rfl
  let s : Finset (Multi ι) := Fintype.piFinset (fun _ : ι => Finset.range (p.totalDegree+1))
  let c' (a b : Multi ι) := if Sum.elim a b ∈ t then c (Sum.elim a b) else 0
  let R : Matrix s s ℂ := fun a b => c' a.val b.val / ((scal a.val : ℂ) * (scal b.val : ℂ))
  have hex (x y : ι → ℝ) : evalR q (midpoint r x y) = kernel Subtype.val R x y := by
    rw [← model_eval]
    calc
      _ = ∑ k ∈ t, c k * (mode (leftMode k) x : ℂ) * (mode (rightMode k) y : ℂ) := by
        rw [show evalR (model r q) (Sum.elim x y) = series t c (Sum.elim x y) from hc _]
        unfold series
        simp only [mode_split, Complex.ofReal_mul, mul_assoc]
      _ = ∑ ab ∈ t.image splitMode, c' ab.1 ab.2 * (mode ab.1 x : ℂ) * (mode ab.2 y : ℂ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => split_injective h)]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [c', join_split, if_pos hk]
        rfl
      _ = ∑ a ∈ s, ∑ b ∈ s, c' a b * (mode a x : ℂ) * (mode b y : ℂ) := by
        rw [← Finset.sum_product s s (fun ab : Multi ι × Multi ι => c' ab.1 ab.2 * (mode ab.1 x : ℂ) * (mode ab.2 y : ℂ))]
        apply Finset.sum_subset
        · intro ab hab
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hab
          have hcoord (i : ι ⊕ ι) : k i ≤ p.totalDegree :=
            (Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)).trans (hdeg k hk)
          exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
            Finset.mem_range_succ_iff.mpr (hcoord (Sum.inl i)), Fintype.mem_piFinset.mpr fun i =>
            Finset.mem_range_succ_iff.mpr (hcoord (Sum.inr i))⟩
        · intro ab _ hab
          have h : Sum.elim ab.1 ab.2 ∉ t := by
            intro ht
            apply hab
            refine Finset.mem_image.mpr ⟨_,ht,?_⟩
            cases ab
            rfl
          simp [c', h]
      _ = _ := by
        unfold kernel
        simp only [← Finset.sum_attach s]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        have ha : (scal a.val : ℂ) ≠ 0 := by exact_mod_cast (scal_pos a.val).ne'
        have hb : (scal b.val : ℂ) ≠ 0 := by exact_mod_cast (scal_pos b.val).ne'
        simp only [R, φ]
        field_simp
  let A : Matrix s s ℂ := fun a b => (R a b + R b a) / 2
  refine ⟨s,A,?_,?_,?_⟩
  · ext a b
    change (R b a + R a b) / 2 = (R a b + R b a) / 2
    rw [add_comm]
  · intro a i n h
    apply Fintype.mem_piFinset.mpr
    intro j
    have ha := Fintype.mem_piFinset.mp a.property
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact Finset.mem_range_succ_iff.mpr (h.trans (Finset.mem_range_succ_iff.mp (ha i)))
    · rw [Function.update_of_ne hj]
      exact ha j
  · intro x y
    have hswap : evalR q (midpoint r y x) = evalR q (midpoint r x y) := by
      congr 1
      funext i
      simp [midpoint, add_comm]
    have ht : kernel Subtype.val Rᵀ x y = kernel Subtype.val R y x := by
      unfold kernel
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [Matrix.transpose_apply]
      ring
    have havg : kernel Subtype.val A x y =
        (kernel Subtype.val R x y + kernel Subtype.val Rᵀ x y) / 2 := by
      unfold kernel A
      simp only [Matrix.transpose_apply, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [havg, ht, ← hex x y, ← hex y x, hswap]
    ring

#print axioms model_eval
#print axioms exists_kernel_matrix
end BKLMHermiteKernelMatrix
