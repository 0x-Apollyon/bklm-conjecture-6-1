module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section


open Matrix
open scoped ComplexConjugate

namespace BKLMRealTakagi

variable {ι : Type*}

def realify (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (A.map Complex.re) (A.map Complex.im)
    (A.map Complex.im) (-(A.map Complex.re))

def coordinates (x : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i => (x i).re) (fun i => (x i).im)

/-- Finite realification of the anti-linear operator associated to A. -/
theorem realify_mulVec [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    realify A *ᵥ coordinates x = coordinates (A *ᵥ fun i => conj (x i)) := by
  classical
  funext i
  cases i with
  | inl i =>
    simp [realify, coordinates, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Complex.re_sum, Complex.mul_re, ← Finset.sum_add_distrib]
  | inr i =>
    simp [realify, coordinates, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Complex.im_sum, Complex.mul_im]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)

theorem realify_symmetric (A : Matrix ι ι ℂ) (hA : Aᵀ = A) :
    (realify A)ᵀ = realify A := by
  have hh (i j : ι) : A j i = A i j := congrFun (congrFun hA i) j
  ext i j
  cases i <;> cases j <;> simp [realify, hh]

theorem realify_anticommutes [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    realify A *ᵥ coordinates (fun i => Complex.I * x i) =
      coordinates (fun i => -Complex.I * (A *ᵥ fun i => conj (x i)) i) := by
  rw [realify_mulVec]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, map_mul, Complex.conj_I, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

#print axioms realify_mulVec
#print axioms realify_symmetric
#print axioms realify_anticommutes

end BKLMRealTakagi
