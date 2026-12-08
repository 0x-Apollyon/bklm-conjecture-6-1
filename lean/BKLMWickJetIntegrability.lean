module

public import BKLMThreeWickJet
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace BKLMWickJetIntegrability
open BKLMGaussianQuadraticJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem power_memLp_four (u : E) (n : ℕ) :
    MemLp (fun x : E => ⟪u,x⟫ ^ n) 4 (stdGaussian E) := by
  let L := InnerProductSpace.toDual ℝ E u
  change MemLp (fun x => (L x)^n) 4 (stdGaussian E)
  apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).mp
  have hi := (IsGaussian.memLp_dual (stdGaussian E) L
      ((4*n : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)).integrable_norm_pow'
  convert hi using 1
  funext x
  rw [norm_pow]
  rw [show ENNReal.toReal 4 = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm n 4]

theorem directional_memLp_four (u : E) (n : ℕ) (c : ℝ) :
    MemLp (fun x : E => jet n ⟪u,x⟫ c) 4 (stdGaussian E) := by
  simp_rw [jet_eq_sum]
  exact memLp_finsetSum _ fun i _ => (power_memLp_four u (n-i)).const_mul _

theorem triple_integrable (u v w : E) (p q r : ℕ) (a b c : ℝ) :
    Integrable (fun x : E => jet p ⟪u,x⟫ a * jet q ⟪v,x⟫ b * jet r ⟪w,x⟫ c)
      (stdGaussian E) := by
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    have he : (4:ℝ≥0∞)⁻¹ = ENNReal.ofReal ((4:ℝ)⁻¹) := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    have he' : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2:ℝ)⁻¹) := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [he, he', ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have h := (directional_memLp_four u p a).mul
    (directional_memLp_four v q b) (r := 2)
  have h₂ : MemLp (fun x : E => jet r ⟪w,x⟫ c) 2 (stdGaussian E) :=
    (directional_memLp_four w r c).mono_exponent (by norm_num)
  exact h.integrable_mul h₂

#print axioms directional_memLp_four
#print axioms triple_integrable
end BKLMWickJetIntegrability
