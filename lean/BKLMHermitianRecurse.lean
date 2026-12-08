module

public import BKLMHermitianSplit
public import Mathlib.Analysis.Matrix.Normed
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.Frobenius

namespace BKLMHermitianRecurse

open BKLMHermitianSplit

variable {ι J m n p : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  [Fintype m] [Fintype n] [Fintype p]

def principal (P : Finset ι) (A : Matrix ι ι ℂ) : Matrix P P ℂ :=
  A.submatrix Subtype.val Subtype.val

def crossing (P : Finset ι) (A : Matrix ι ι ℂ) : Matrix ↥(Pᶜ) P ℂ :=
  A.submatrix Subtype.val Subtype.val

theorem frobSq_nonneg (A : Matrix m n ℂ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

theorem frobSq_eq_sq_norm (A : Matrix m n ℂ) : frobSq A = ‖A‖^2 := by
  have he : (∑ i : m, ∑ j : n, ‖A i j‖^(2:ℝ)) = frobSq A := by
    simp [frobSq, Complex.sq_norm]
  rw [Matrix.frobenius_norm_def, he]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (frobSq_nonneg A)]

theorem frobSq_mul_le (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    frobSq (A*B) ≤ frobSq A * frobSq B := by
  rw [frobSq_eq_sq_norm, frobSq_eq_sq_norm, frobSq_eq_sq_norm, ← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  exact Matrix.frobenius_norm_mul A B

theorem frobSq_conjTranspose (A : Matrix m n ℂ) : frobSq Aᴴ = frobSq A := by
  simp [frobSq_eq_sq_norm]

omit [DecidableEq ι] in
theorem frobSq_principal_le (P : Finset ι) (A : Matrix ι ι ℂ) :
    frobSq (principal P A) ≤ frobSq A := by
  have hEq : frobSq (principal P A) = ∑ i ∈ P, ∑ j ∈ P, Complex.normSq (A i j) := by
    unfold frobSq
    simp only [principal, Matrix.submatrix_apply]
    calc
      _ = ∑ i : P, ∑ j ∈ P, Complex.normSq (A i.val j) := by
        exact Finset.sum_congr rfl (fun i _ =>
          (Finset.sum_subtype P (fun _ => Iff.rfl) (fun j => Complex.normSq (A i.val j))).symm)
      _ = _ := (Finset.sum_subtype P (fun _ => Iff.rfl)
        (fun i => ∑ j ∈ P, Complex.normSq (A i j))).symm
  rw [hEq]
  exact (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_univ_sum_of_nonneg (fun j => Complex.normSq_nonneg (A i j)))).trans
    (Finset.sum_le_univ_sum_of_nonneg (fun i => Finset.sum_nonneg (fun j _ =>
      Complex.normSq_nonneg (A i j))))

theorem frobSq_crossing_eq (P : Finset ι) (A : Matrix ι ι ℂ) :
    frobSq (crossing P A) = offBlockSq P A := by
  unfold frobSq offBlockSq
  simp only [crossing, Matrix.submatrix_apply]
  calc
    _ = ∑ i : ↥(Pᶜ), ∑ j ∈ P, Complex.normSq (A i.val j) := by
      exact Finset.sum_congr rfl (fun i _ =>
        (Finset.sum_subtype P (fun _ => Iff.rfl) (fun j => Complex.normSq (A i.val j))).symm)
    _ = _ := (Finset.sum_subtype Pᶜ (fun _ => Iff.rfl)
      (fun i => ∑ j ∈ P, Complex.normSq (A i j))).symm

/-- Exact principal corner of a product of Hermitian matrices. Only the left matrix
needs to be Hermitian (to express the upper crossing in terms of the lower one). -/
theorem principal_mul (P : Finset ι) (A B : Matrix ι ι ℂ) (ha : A.IsHermitian) :
    principal P (A*B) =
      principal P A * principal P B + (crossing P A)ᴴ * crossing P B := by
  ext i j
  simp only [principal, crossing, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hs (k : ↥(Pᶜ)) : conj (A k.val i.val) = A i.val k.val := by
    exact congrFun (congrFun ha.eq i.val) k.val
  have hCross : (∑ k : ↥(Pᶜ), conj (A k.val i.val) * B k.val j.val) =
      ∑ k ∈ Pᶜ, A i.val k * B k j.val := by
    calc
      _ = ∑ k : ↥(Pᶜ), A i.val k.val * B k.val j.val := by
        exact Finset.sum_congr rfl (fun k _ => congrArg (fun z => z * B k.val j.val) (hs k))
      _ = _ := (Finset.sum_subtype Pᶜ (fun _ => Iff.rfl) (fun k => A i.val k * B k j.val)).symm
  have hPrincipal : (∑ k : P, A i.val k.val * B k.val j.val) =
      ∑ k ∈ P, A i.val k * B k j.val :=
    (Finset.sum_subtype P (fun _ => Iff.rfl) (fun k => A i.val k * B k j.val)).symm
  exact (Finset.sum_add_sum_compl P (fun k => A i.val k * B k j.val)).symm.trans
    (congrArg₂ (· + ·) hPrincipal.symm hCross.symm)

/-- The compressed commutator differs from the principal block of the original
commutator by exactly the two products of crossing matrices. -/
theorem principal_comm (P : Finset ι) (A B : Matrix ι ι ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    BKLMHermitianSplit.comm (principal P A) (principal P B) =
      principal P (BKLMHermitianSplit.comm A B) + (crossing P B)ᴴ * crossing P A -
        (crossing P A)ᴴ * crossing P B := by
  have h : principal P (BKLMHermitianSplit.comm A B) = principal P (A*B) - principal P (B*A) := rfl
  rw [h, principal_mul P A B ha, principal_mul P B A hb]
  unfold BKLMHermitianSplit.comm
  abel

/-- Flatten the two family indices and the row index, so the ordinary
Frobenius triangle inequality acts on the entire family at once. -/
def stack (A : J → J → Matrix m n ℂ) : Matrix (J × J × m) n ℂ :=
  fun i j => A i.1 i.2.1 i.2.2 j

def familySq (A : J → J → Matrix m n ℂ) : ℝ := ∑ j, ∑ k, frobSq (A j k)

theorem familySq_eq_stack (A : J → J → Matrix m n ℂ) :
    familySq A = ‖stack A‖^2 := by
  rw [← frobSq_eq_sq_norm]
  simp [familySq, stack, frobSq, Fintype.sum_prod_type]

theorem stack_norm_le (A : J → J → Matrix m n ℂ) (s : ℝ) (hs : 0 ≤ s)
    (h : familySq A ≤ s^2) : ‖stack A‖ ≤ s := by
  rw [familySq_eq_stack] at h
  exact (sq_le_sq₀ (norm_nonneg _) hs).1 h

theorem familySq_correctors_le (P : Finset ι) (A : J → Matrix ι ι ℂ) :
    familySq (fun j k => (crossing P (A j))ᴴ * crossing P (A k)) ≤
      (∑ j, offBlockSq P (A j))^2 := by
  unfold familySq
  calc
    _ ≤ ∑ j, ∑ k, offBlockSq P (A j) * offBlockSq P (A k) := by
      refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => ?_))
      simpa only [frobSq_conjTranspose, frobSq_crossing_eq] using
        frobSq_mul_le (crossing P (A j))ᴴ (crossing P (A k))
    _ = _ := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

/-- Correctors have the same family norm in the swapped order. -/
theorem familySq_swap (A : J → J → Matrix m n ℂ) :
    familySq (fun j k => A k j) = familySq A := by
  unfold familySq
  exact Finset.sum_comm

/-- Dimension-free squared commutator budget for the compressed family.
The exact bound is (s + 2L)^2, where L is the total squared crossing size. -/
theorem compressed_comm_budget (P : Finset ι) (A : J → Matrix ι ι ℂ)
    (ha : ∀ j, (A j).IsHermitian) (s : ℝ) (hs : 0 ≤ s)
    (hBudget : (∑ j, ∑ k, frobSq (BKLMHermitianSplit.comm (A j) (A k))) ≤ s^2) :
    (∑ j, ∑ k, frobSq (BKLMHermitianSplit.comm (principal P (A j)) (principal P (A k)))) ≤
      (s + 2 * ∑ j, offBlockSq P (A j))^2 := by
  let L := ∑ j, offBlockSq P (A j)
  let X := fun j k : J => principal P (BKLMHermitianSplit.comm (A j) (A k))
  let Y := fun j k : J => (crossing P (A k))ᴴ * crossing P (A j)
  let Z := fun j k : J => (crossing P (A j))ᴴ * crossing P (A k)
  have hL : 0 ≤ L := by
    unfold L
    simp_rw [← frobSq_crossing_eq]
    exact Finset.sum_nonneg (fun _ _ => frobSq_nonneg _)
  have hx : ‖stack X‖ ≤ s := by
    apply stack_norm_le X s hs
    exact (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ =>
      frobSq_principal_le P (BKLMHermitianSplit.comm (A j) (A k))))).trans hBudget
  have hz : ‖stack Z‖ ≤ L := stack_norm_le Z L hL (familySq_correctors_le P A)
  have hy : ‖stack Y‖ ≤ L := by
    apply stack_norm_le Y L hL
    exact (familySq_swap Z).trans_le (familySq_correctors_le P A)
  have hEq : stack (fun j k : J => BKLMHermitianSplit.comm (principal P (A j)) (principal P (A k))) =
      stack X + stack Y - stack Z := by
    ext i j
    exact congrFun (congrFun (principal_comm P _ _ (ha i.1) (ha i.2.1)) i.2.2) j
  change familySq (fun j k => BKLMHermitianSplit.comm (principal P (A j)) (principal P (A k))) ≤ (s+2*L)^2
  rw [familySq_eq_stack, hEq]
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ s+2*L)).2
  have hTri := norm_sub_le (stack X + stack Y) (stack Z)
  have hTri' := norm_add_le (stack X) (stack Y)
  linarith

def vecSq (v : m → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

omit [DecidableEq ι] in
theorem vecSq_eq_column (v : m → ℂ) :
    vecSq v = frobSq (Matrix.replicateCol Unit v) := by simp [vecSq, frobSq]

theorem vecSq_mulVec_le_frob (A : Matrix m n ℂ) (v : n → ℂ) :
    vecSq (A *ᵥ v) ≤ frobSq A * vecSq v := by
  rw [vecSq_eq_column, vecSq_eq_column, Matrix.replicateCol_mulVec]
  exact frobSq_mul_le A _

def extendZero (P : Finset ι) (v : P → ℂ) (i : ι) : ℂ :=
  if hi : i ∈ P then v ⟨i, hi⟩ else 0

theorem vecSq_extendZero (P : Finset ι) (v : P → ℂ) :
    vecSq (extendZero P v) = vecSq v := by
  unfold vecSq
  have hsum : (∑ i ∈ P, Complex.normSq (extendZero P v i)) =
      ∑ i : ι, Complex.normSq (extendZero P v i) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [extendZero, hi]
  rw [← hsum, Finset.sum_subtype P (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl (fun i _ => by simp [extendZero])

omit [Fintype m] in
/-- On a vector supported in the retained block, a matrix product sees only
columns from that block. -/
theorem mulVec_extendZero (P : Finset ι) (A : Matrix m ι ℂ) (v : P → ℂ) (i : m) :
    (A *ᵥ extendZero P v) i = ∑ j : P, A i j.val * v j := by
  change (∑ j : ι, A i j * extendZero P v j) = _
  have hr : (∑ j ∈ P, A i j * extendZero P v j) = ∑ j : ι, A i j * extendZero P v j :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [extendZero, hj])
  rw [← hr, Finset.sum_subtype P (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl (fun j _ => by simp [extendZero])

def residual (A : Matrix m m ℂ) (ξ : ℝ) (v : m → ℂ) : m → ℂ :=
  A *ᵥ v - (ξ : ℂ) • v

theorem residual_extendZero_sq (P : Finset ι) (A : Matrix ι ι ℂ) (ξ : ℝ) (v : P → ℂ) :
    vecSq (residual A ξ (extendZero P v)) =
      vecSq (residual (principal P A) ξ v) + vecSq (crossing P A *ᵥ v) := by
  let u := residual A ξ (extendZero P v)
  have h₁ (i : P) : u i.val = residual (principal P A) ξ v i := by
    change (A *ᵥ extendZero P v) i.val - (ξ : ℂ) * extendZero P v i.val =
      (principal P A *ᵥ v) i - (ξ : ℂ) * v i
    rw [mulVec_extendZero]
    simp only [extendZero, i.property, ↓reduceDIte]
    rfl
  have h₂ (i : ↥(Pᶜ)) : u i.val = (crossing P A *ᵥ v) i := by
    have hi : i.val ∉ P := Finset.mem_compl.mp i.property
    change (A *ᵥ extendZero P v) i.val - (ξ : ℂ) * extendZero P v i.val =
      (crossing P A *ᵥ v) i
    rw [mulVec_extendZero]
    simp only [extendZero, hi, ↓reduceDIte, mul_zero, sub_zero]
    rfl
  change vecSq u = _
  unfold vecSq
  rw [← Finset.sum_add_sum_compl P (fun i => Complex.normSq (u i)),
    Finset.sum_subtype P (fun _ => Iff.rfl), Finset.sum_subtype Pᶜ (fun _ => Iff.rfl)]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => congrArg Complex.normSq (h₁ i))
  · exact Finset.sum_congr rfl (fun i _ => congrArg Complex.normSq (h₂ i))

/-- Lifting a unit vector from the principal compression adds at most the
squared crossing size to its approximate common eigenvector error. -/
theorem sum_residual_extendZero_le (P : Finset ι) (A : J → Matrix ι ι ℂ)
    (ξ : J → ℝ) (v : P → ℂ) (hv : vecSq v = 1) :
    (∑ j, vecSq (residual (A j) (ξ j) (extendZero P v))) ≤
      (∑ j, vecSq (residual (principal P (A j)) (ξ j) v)) +
        ∑ j, offBlockSq P (A j) := by
  simp_rw [residual_extendZero_sq, Finset.sum_add_distrib]
  apply add_le_add_right
  refine Finset.sum_le_sum (fun j _ => ?_)
  simpa only [hv, mul_one, frobSq_crossing_eq] using vecSq_mulVec_le_frob (crossing P (A j)) v

#print axioms frobSq_eq_sq_norm
#print axioms frobSq_mul_le
#print axioms frobSq_principal_le
#print axioms frobSq_crossing_eq
#print axioms principal_mul
#print axioms principal_comm
#print axioms familySq_eq_stack
#print axioms familySq_correctors_le
#print axioms compressed_comm_budget
#print axioms vecSq_extendZero
#print axioms sum_residual_extendZero_le

end BKLMHermitianRecurse
