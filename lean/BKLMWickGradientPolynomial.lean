module

public import BKLMWickJetLeibniz
public import BKLMWickTensorProjection
public import Mathlib.Algebra.MvPolynomial.Degrees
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


open MvPolynomial
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickGradientPolynomial
open BKLMGaussianQuadraticJet BKLMWickJetLeibniz BKLMWickTensorProjection
open BKLMWickDirectionalGradient
variable {ι J K : Type*} [Fintype ι] [Fintype J] [Fintype K]
local notation "V" => EuclideanSpace ℝ ι
local notation "R" => MvPolynomial ι ℝ

def linear (u : V) : R := ∑ i, C (u i) * X i

theorem linear_degree (u : V) : (linear u).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

theorem linear_eval (u x : V) : eval x.ofLp (linear u) = ⟪u,x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [linear, map_sum, map_mul, eval_C, eval_X, dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

def jetPolynomial (n : ℕ) (u : V) : R :=
  ∑ i ∈ Finset.range (n+1),
    C ((n.choose i : ℝ) *
      iteratedDeriv i (fun t : ℝ => Real.exp ((-‖u‖^2/2)*t^2)) 0) *
    linear u ^ (n-i)

theorem jetPolynomial_degree (n : ℕ) (u : V) : (jetPolynomial n u).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (linear_degree u)).trans (by simp))

theorem jetPolynomial_eval (n : ℕ) (u x : V) :
    eval x.ofLp (jetPolynomial n u) = direction n u x := by
  simp only [direction, jet_eq_sum, jetPolynomial, map_sum, map_mul, map_pow, eval_C, linear_eval]

def gradientProduct (p q : ℕ) (c : J → ℝ) (d : K → ℝ)
    (u : J → V) (v : K → V) : R :=
  ∑ j, ∑ k,
    C (c j * d k * ((p+1 : ℕ) : ℝ) * ((q+1 : ℕ) : ℝ) * ⟪u j,v k⟫) *
      (jetPolynomial p (u j) * jetPolynomial q (v k))

theorem gradientProduct_degree (p q : ℕ) (c : J → ℝ) (d : K → ℝ)
    (u : J → V) (v : K → V) : (gradientProduct p q c d u v).totalDegree ≤ p+q := by
  apply totalDegree_finsetSum_le
  intro j _
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact (totalDegree_mul _ _).trans
    (Nat.add_le_add (jetPolynomial_degree p (u j)) (jetPolynomial_degree q (v k)))

/-- The dot product of the actual gradients of two Wick sums has exactly
the polynomial degree bound needed for finite Hermite grade extraction. -/
theorem gradientProduct_eval (p q : ℕ) (c : J → ℝ) (d : K → ℝ)
    (u : J → V) (v : K → V) (x : V) :
    eval x.ofLp (gradientProduct p q c d u v) =
    ⟪wickGradient p c u x,wickGradient q d v x⟫ := by
  simp only [gradientProduct, map_sum, map_mul, eval_C, jetPolynomial_eval, wickGradient,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  -- Match the two finite sums after expanding the inner product.
  rw [Finset.sum_comm (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset J))]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [gradient, real_inner_smul_left, real_inner_smul_right]
  ring

#print axioms gradientProduct_degree
#print axioms gradientProduct_eval
end BKLMWickGradientPolynomial
