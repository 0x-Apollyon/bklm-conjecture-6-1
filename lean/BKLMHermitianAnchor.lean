module

public import Mathlib.Analysis.Matrix.Spectrum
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
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

@[expose] public section


open Matrix
namespace BKLMHermitianAnchor

/-- Selecting one heavy coordinate, without a change of basis in the family index. -/
theorem heavy_coordinate {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (x : κ → ι → ℝ) :
    ∃ i : ι, (∑ j, ∑ k, (x j k)^2) ≤ (Fintype.card ι : ℝ) * ∑ j, (x j i)^2 := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i => ∑ j, (x j i)^2) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun k hk => hi k hk)

theorem scalar_gap (r s a : ℝ) (hr : 2 ≤ r) (hs : 0 < s) (ha : r^4*s < a) :
    r*a*s < a^2/(r*(r-1)^2) := by
  have hr' : 0 < r := by linarith
  have hminus : 0 < r - 1 := by linarith
  have hp : 0 < r*(r-1)^2 := by positivity
  have h1 : 0 < a := lt_trans (by positivity) ha
  rw [lt_div_iff₀ hp]
  have hh : (r-1)^2 < r^2 := by nlinarith
  have h2 := mul_lt_mul_of_pos_left hh (show 0 < r^2 * s by positivity)
  have h3 := mul_lt_mul_of_pos_right (lt_trans (show r^2*s*(r-1)^2 < r^4*s by
    calc
      _ < r^2*s*r^2 := h2
      _ = r^4*s := by ring) ha) h1
  convert h3 using 1 <;> ring

/-- Exact dimension-free recursion after compression to a proper spectral block. -/
theorem scalar_budget (r s : ℝ) (hr : 2 ≤ r) (hs : 0 ≤ s) :
    2*(r-1)^6*(1+2/r)*s+s/r ≤ 2*r^6*s := by
  have hr' : 0 < r := by linarith
  have hg : 0 ≤ r-1 := by linarith
  have h4 : (r-1)^4 ≤ r^4 := by gcongr; linarith
  have h2 : (1+2/r)*(r-1)^2 ≤ r^2-2 := by
    have ht : 2/r ≤ 1 := (div_le_iff₀ hr').mpr (by linarith)
    have he : (1+2/r)*(r-1)^2 = r^2-3+2/r := by field_simp; ring
    linarith
  have hsq : 0 ≤ r^2-2 := by nlinarith
  have hmul := mul_le_mul h2 h4 (by positivity : 0 ≤ (r-1)^4) hsq
  have hsmall : s/r ≤ 4*r^4*s := by
    rw [div_le_iff₀ hr']
    have hr5 : 1 ≤ r^5 := one_le_pow₀ (by linarith : 1 ≤ r)
    have hh := mul_le_mul_of_nonneg_right hr5 hs
    nlinarith
  have hmul' := mul_le_mul_of_nonneg_right hmul (show 0 ≤ 2*s by positivity)
  nlinarith only [hmul', hsmall]

#print axioms heavy_coordinate
#print axioms scalar_gap
#print axioms scalar_budget

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise commutator formula in the chosen anchor eigenbasis. -/
theorem diagonal_commutator (eig : ι → ℝ) (B : Matrix ι ι ℂ) (i j : ι) :
    (diagonal (fun k => (eig k : ℂ)) * B - B * diagonal (fun k => (eig k : ℂ))) i j =
    ((eig i : ℂ) - (eig j : ℂ)) * B i j := by
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Squared off-block leakage is at most the squared commutator divided by the squared gap. -/
theorem leakage (eig : ι → ℝ) (B : Matrix ι ι ℂ) (P Q : Finset ι) (g : ℝ)
    (hg : 0 < g) (hgap : ∀ i ∈ Q, ∀ j ∈ P, g ≤ (eig i-eig j)^2) :
    (∑ i ∈ Q, ∑ j ∈ P, Complex.normSq (B i j)) ≤
      (∑ i, ∑ j, Complex.normSq
        ((diagonal (fun k => (eig k : ℂ)) * B - B * diagonal (fun k => (eig k : ℂ))) i j))/g := by
  rw [le_div_iff₀ hg, Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ Q, ∑ j ∈ P, Complex.normSq
        ((diagonal (fun k => (eig k : ℂ)) * B - B * diagonal (fun k => (eig k : ℂ))) i j) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [diagonal_commutator, map_mul, ← Complex.ofReal_sub, Complex.normSq_ofReal]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa only [pow_two] using hgap i hi j hj) (Complex.normSq_nonneg _)
    _ ≤ _ := by
      apply le_trans
        (Finset.sum_le_sum (fun i _ =>
          Finset.sum_le_univ_sum_of_nonneg (fun j => Complex.normSq_nonneg _)))
      exact Finset.sum_le_univ_sum_of_nonneg (fun i =>
        Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))

#print axioms diagonal_commutator
#print axioms leakage
end BKLMHermitianAnchor
