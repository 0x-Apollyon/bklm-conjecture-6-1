module

public import BKLMRealTakagi
public import Mathlib.Analysis.Matrix.Spectrum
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
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

@[expose] public section


open Matrix
open scoped ComplexConjugate
namespace BKLMPositiveTakagi
open BKLMRealTakagi
variable {ι : Type*}

def decode (x : ι ⊕ ι → ℝ) (i : ι) : ℂ :=
  ⟨x (Sum.inl i), x (Sum.inr i)⟩

@[simp] theorem coordinates_decode (x : ι ⊕ ι → ℝ) : coordinates (decode x) = x := by
  funext j; cases j <;> rfl

@[simp] theorem decode_coordinates (x : ι → ℂ) : decode (coordinates x) = x := by
  funext j; apply Complex.ext <;> rfl

theorem coordinates_smul (t : ℝ) (x : ι → ℂ) :
    coordinates (fun i => (t : ℂ) * x i) = t • coordinates x := by
  funext j; cases j <;> simp [coordinates, Complex.mul_re, Complex.mul_im]

/-- This is multiplication by i in real coordinates. -/
def quarter (x : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ :=
  coordinates (fun i => Complex.I * decode x i)

@[simp] theorem quarter_quarter (x : ι ⊕ ι → ℝ) : quarter (quarter x) = -x := by
  unfold quarter
  rw [decode_coordinates]
  funext j
  cases j <;> simp [coordinates, decode, Complex.mul_re, Complex.mul_im]

theorem quarter_smul (t : ℝ) (x : ι ⊕ ι → ℝ) : quarter (t • x) = t • quarter x := by
  funext j
  cases j <;> simp [quarter, coordinates, decode, Complex.mul_re, Complex.mul_im]

variable [Fintype ι]
theorem neg_eigen (A : Matrix ι ι ℂ) (t : ℝ) (x : ι ⊕ ι → ℝ)
    (hx : realify A *ᵥ x = t • x) :
    realify A *ᵥ quarter x = (-t) • quarter x := by
  have e : A *ᵥ (fun i => conj (decode x i)) = fun i => (t : ℂ) * decode x i := by
    apply_fun decode at hx
    rw [← coordinates_decode x, realify_mulVec, decode_coordinates,
      coordinates_decode] at hx
    rw [← decode_coordinates (fun i => (t : ℂ) * decode x i), coordinates_smul,
      coordinates_decode]
    exact hx
  rw [quarter, realify_anticommutes, e]
  rw [← coordinates_smul]
  congr 1
  funext i
  push_cast
  ring

theorem dot_mulVec_sym (B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hB : Bᵀ = B)
    (x y : ι ⊕ ι → ℝ) : dotProduct x (B *ᵥ y) = dotProduct (B *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB]

theorem eig_dot_eq_zero (B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hB : Bᵀ = B)
    (x y : ι ⊕ ι → ℝ) (s t : ℝ) (hne : s ≠ t)
    (hx : B *ᵥ x = s • x) (hy : B *ᵥ y = t • y) : dotProduct x y = 0 := by
  have h := dot_mulVec_sym B hB x y
  rw [hx, hy, dotProduct_smul, smul_dotProduct] at h
  change t * dotProduct x y = s * dotProduct x y at h
  by_contra hh
  exact hne ((mul_right_cancel₀ hh h).symm)

theorem complex_dot_re (x y : ι ⊕ ι → ℝ) :
    (dotProduct (fun i => conj (decode x i)) (decode y)).re = dotProduct x y := by
  simp [dotProduct, Complex.re_sum, Complex.mul_re, decode,
    Fintype.sum_sum_type, Finset.sum_add_distrib]

theorem complex_dot_im (x y : ι ⊕ ι → ℝ) :
    (dotProduct (fun i => conj (decode x i)) (decode y)).im = dotProduct (quarter x) y := by
  simp [dotProduct, Complex.im_sum, Complex.mul_im, decode, quarter, coordinates,
    Complex.mul_re, Fintype.sum_sum_type, Finset.sum_add_distrib, add_comm]

/-- Positive real eigenvectors have Hermitian inner product equal to their real one. -/
theorem positive_dot (A : Matrix ι ι ℂ) (hA : Aᵀ = A)
    (x y : ι ⊕ ι → ℝ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hx : realify A *ᵥ x = s • x) (hy : realify A *ᵥ y = t • y) :
    dotProduct (fun i => conj (decode x i)) (decode y) = ((dotProduct x y : ℝ) : ℂ) := by
  apply Complex.ext
  · simpa using complex_dot_re x y
  · simp only [complex_dot_im, Complex.ofReal_im]
    exact eig_dot_eq_zero _ (realify_symmetric A hA) _ _ _ _
      (by linarith) (neg_eigen A s x hx) hy

#print axioms positive_dot

open scoped InnerProductSpace

omit [Fintype ι] in
theorem decode_sum {κ : Type*} (S : Finset κ) (f : κ → ι ⊕ ι → ℝ) :
    decode (∑ k ∈ S, f k) = ∑ k ∈ S, decode (f k) := by
  funext i
  apply Complex.ext <;>
    simp [decode, Finset.sum_apply, Complex.re_sum, Complex.im_sum]

omit [Fintype ι] in
theorem decode_smul (t : ℝ) (x : ι ⊕ ι → ℝ) :
    decode (t • x) = fun i => (t : ℂ) * decode x i := by
  rw [← coordinates_decode x, ← coordinates_smul, decode_coordinates, coordinates_decode]

noncomputable def rebuild {κ : Type*} [Fintype κ] (L : κ → ℝ) (v : κ → (ι ⊕ ι → ℝ)) :
    Matrix ι ι ℂ :=
  fun i j => ∑ k with 0 < L k, (L k : ℂ) * decode (v k) i * decode (v k) j

theorem rebuild_apply {κ : Type*} [Fintype κ] (L : κ → ℝ) (v : κ → (ι ⊕ ι → ℝ))
    (x : ι ⊕ ι → ℝ) (i : ι) :
    (rebuild L v *ᵥ (fun j => conj (decode x j))) i =
    ∑ k with 0 < L k, (L k : ℂ) *
      conj (dotProduct (fun j => conj (decode (v k) j)) (decode x)) * decode (v k) i := by
  classical
  unfold rebuild
  simp only [Matrix.mulVec, dotProduct]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring


section Spectral
variable {κ : Type*} [Fintype κ]
variable (A : Matrix ι ι ℂ) (hA : Aᵀ = A)
variable (L : κ → ℝ) (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ (ι ⊕ ι)))
variable (hv : ∀ k, realify A *ᵥ (b k).ofLp = L k • (b k).ofLp)

include hA hv in
theorem rebuild_nonnegative (s : ℝ) (hs : 0 ≤ s) (x : ι ⊕ ι → ℝ)
    (hx : realify A *ᵥ x = s • x) :
    realify (rebuild L (fun k => (b k).ofLp)) *ᵥ x = s • x := by
  classical
  have hRe (k : κ) (hp : 0 < L k) :
      dotProduct (fun j => conj (decode ((b k).ofLp) j)) (decode x) =
        ((dotProduct ((b k).ofLp) x : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [complex_dot_re]
    · simp only [complex_dot_im, Complex.ofReal_im]
      exact eig_dot_eq_zero _ (realify_symmetric A hA) _ _ _ _
        (by linarith) (neg_eigen A _ _ (hv k)) hx
  have hspectral : (∑ k, (s * dotProduct ((b k).ofLp) x) • (b k).ofLp) = s • x := by
    have h := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 x))
    have hb : (∑ k, dotProduct ((b k).ofLp) x • (b k).ofLp) = x := by
      funext i
      have hi := congrFun h i
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Finset.sum_apply,
        WithLp.ofLp_sum] using hi
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hb]
  have hreal : (∑ k with 0 < L k, (L k * dotProduct ((b k).ofLp) x) • (b k).ofLp) = s • x := by
    rw [← hspectral, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases he : L k = s
    · by_cases hp : 0 < L k
      · rw [if_pos hp, he]
      · have hz : s = 0 := by linarith
        simp [hp, hz]
    · have hd := eig_dot_eq_zero _ (realify_symmetric A hA) (b k).ofLp x (L k) s he (hv k) hx
      change dotProduct (b k).ofLp x = 0 at hd
      simp [hd]
  have hc := congrArg decode hreal
  rw [decode_sum, decode_smul] at hc
  have hc' : rebuild L (fun k => (b k).ofLp) *ᵥ (fun i => conj (decode x i)) =
      fun i => (s : ℂ) * decode x i := by
    funext i
    rw [rebuild_apply]
    rw [← congrFun hc i]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hRe k (Finset.mem_filter.mp hk).2, Complex.conj_ofReal, decode_smul]
    push_cast
    ring
  rw [← coordinates_decode x, realify_mulVec, hc', coordinates_smul, coordinates_decode]


include hA hv in
theorem rebuild_eigen (s : ℝ) (x : ι ⊕ ι → ℝ) (hx : realify A *ᵥ x = s • x) :
    realify (rebuild L (fun k => (b k).ofLp)) *ᵥ x = s • x := by
  by_cases hs : 0 ≤ s
  · exact rebuild_nonnegative A hA L b hv s hs x hx
  · have e := rebuild_nonnegative A hA L b hv (-s) (by linarith) (quarter x)
      (neg_eigen A s x hx)
    have e' := neg_eigen (rebuild L (fun k => (b k).ofLp)) (-s) (quarter x) e
    simpa [Matrix.mulVec_neg] using e'

include hA hv in
theorem rebuild_eq : rebuild L (fun k => (b k).ofLp) = A := by
  classical
  have hm : realify (rebuild L (fun k => (b k).ofLp)) = realify A := by
    apply (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι ⊕ ι) (n := ι ⊕ ι)).injective
    apply b.toBasis.ext
    intro k
    rw [OrthonormalBasis.coe_toBasis]
    simp only [Matrix.toLpLin_apply]
    rw [rebuild_eigen A hA L b hv (L k) ((b k).ofLp) (hv k), hv k]
  ext i j
  apply Complex.ext
  · simpa [realify] using congrFun (congrFun hm (Sum.inl i)) (Sum.inl j)
  · simpa [realify] using congrFun (congrFun hm (Sum.inl i)) (Sum.inr j)

end Spectral

/-- Finite Takagi factorization with only positive coefficients and no zero-mode basis choice. -/
theorem takagi [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : Aᵀ = A) :
    ∃ (L : ι ⊕ ι → ℝ) (z : (ι ⊕ ι) → ι → ℂ),
      (∀ k l, 0 < L k → 0 < L l →
        dotProduct (fun i => conj (z k i)) (z l) = if k = l then 1 else 0) ∧
      ∀ i j, A i j = ∑ k with 0 < L k, (L k : ℂ) * z k i * z k j := by
  classical
  have hB : (realify A).IsHermitian := by
    exact Matrix.isHermitian_iff_isSymm.mpr (realify_symmetric A hA)
  let L := hB.eigenvalues
  let b := hB.eigenvectorBasis
  let v : (ι ⊕ ι) → ι ⊕ ι → ℝ := fun k => (b k).ofLp
  have hv (k : ι ⊕ ι) : realify A *ᵥ v k = L k • v k := hB.mulVec_eigenvectorBasis k
  refine ⟨L, fun k => decode (v k), ?_, ?_⟩
  · intro k l hk hl
    rw [positive_dot A hA (v k) (v l) (L k) (L l) hk hl (hv k) (hv l)]
    have h := (orthonormal_iff_ite.mp b.orthonormal) k l
    have h' : dotProduct (v k) (v l) = if k = l then 1 else 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, v] using h
    rw [h']
    split <;> simp
  · intro i j
    exact congrFun (congrFun (rebuild_eq A hA L b hv).symm i) j

#print axioms neg_eigen
#print axioms rebuild_eigen
#print axioms rebuild_eq
#print axioms takagi

end BKLMPositiveTakagi
