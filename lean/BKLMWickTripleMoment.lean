module

public import BKLMWickMomentCoeff
public import BKLMWickPairPower
public import Mathlib.Data.Nat.Choose.Cast
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace BKLMWickTripleMoment
open BKLMWickJetLeibniz BKLMWickMomentCoeff BKLMWickMonomial BKLMWickPairPower
open MvPolynomial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The exact three directional Wick moment with fixed pair counts, including
zero variances and vanishing or negative pair covariances. -/
theorem tripleMoment_matches (i j k : ℕ) (u v w : E) :
    tripleMoment (i+j) (i+k) (j+k) u v w =
      (((i+j).factorial : ℝ) * ((i+k).factorial : ℝ) * ((j+k).factorial : ℝ)) /
        ((i.factorial : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ)) *
        ⟪u,v⟫^i * ⟪u,w⟫^j * ⟪v,w⟫^k := by
  let p := i+j
  let q := i+k
  let r := j+k
  let n := i+j+k
  have hs : p+q+r = 2*n := by dsimp [p,q,r,n]; omega
  have hm := coeff_momentPoly p q r u v w
  nth_rw 1 [hs] at hm
  rw [momentPoly_even, coeff_C_mul] at hm
  change (((2*n).factorial : ℝ) / (n.factorial : ℝ)) *
    (pair ⟪u,v⟫ ⟪u,w⟫ ⟪v,w⟫ ^ (i+j+k)).coeff (exponents (i+j) (i+k) (j+k)) = _ at hm
  rw [coeff_pair_pow_of_matches] at hm
  have hp : (p.factorial : ℝ) ≠ 0 := by positivity
  have hq : (q.factorial : ℝ) ≠ 0 := by positivity
  have hr : (r.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hi : (i.factorial : ℝ) ≠ 0 := by positivity
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have ht : ((p+q+r).factorial : ℝ) ≠ 0 := by positivity
  have hc₁ : ((p+q+r).choose (p+q) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hc₂ : ((p+q).choose p : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  change tripleMoment p q r u v w =
    ((p.factorial : ℝ) * (q.factorial : ℝ) * (r.factorial : ℝ)) /
      ((i.factorial : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ)) *
      ⟪u,v⟫^i * ⟪u,w⟫^j * ⟪v,w⟫^k
  apply mul_left_cancel₀ (mul_ne_zero hc₁ hc₂)
  rw [← hm, ← hs, Nat.cast_add_choose ℝ, Nat.cast_add_choose ℝ,
    Nat.cast_add_choose ℝ, Nat.cast_add_choose ℝ]
  change ((p+q+r).factorial : ℝ) / (n.factorial : ℝ) *
      ((n.factorial : ℝ) / (((i+j).factorial : ℝ) * (k.factorial : ℝ)) *
        (((i+j).factorial : ℝ) / ((i.factorial : ℝ) * (j.factorial : ℝ))) *
        ⟪u,v⟫^i * ⟪u,w⟫^j * ⟪v,w⟫^k) = _
  have hg : ((p+q).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hp,hq,hr,hn,hi,hj,hk,ht,hg]

theorem tripleMoment_of_none (p q r : ℕ) (u v w : E)
    (h : ¬ ∃ i j k : ℕ, p=i+j ∧ q=i+k ∧ r=j+k) :
    tripleMoment p q r u v w = 0 := by
  by_cases he : ∃ n, p+q+r=2*n
  · obtain ⟨n,hn⟩ := he
    have hm := coeff_momentPoly p q r u v w
    nth_rw 1 [hn] at hm
    rw [momentPoly_even, coeff_C_mul] at hm
    change _ * (pair ⟪u,v⟫ ⟪u,w⟫ ⟪v,w⟫ ^ n).coeff (exponents p q r) = _ at hm
    rw [coeff_pair_pow_of_none _ _ _ _ _ _ _ h, mul_zero] at hm
    have h₁ : ((p+q+r).choose (p+q) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h₂ : ((p+q).choose p : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    exact (mul_eq_zero.mp hm.symm).resolve_left (mul_ne_zero h₁ h₂)
  · apply tripleMoment_odd
    refine ⟨(p+q+r)/2, ?_⟩
    have hh : p+q+r ≠ 2*((p+q+r)/2) := fun hq => he ⟨_,hq⟩
    omega

#print axioms tripleMoment_matches
#print axioms tripleMoment_of_none
end BKLMWickTripleMoment
