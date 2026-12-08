module

public import BKLMCylinderTests
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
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
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.WithTopology

@[expose] public section


open BoundedContinuousFunction Filter MeasureTheory
open scoped BoundedContinuousFunction Topology

noncomputable section
namespace BKLMPhaseWeakLimit

open BKLMCompactPhases BKLMPhasePair BKLMCylinderTests
variable {A G I : Type*} [Group G] [Countable G] [Countable A]
local notation "H" => Phase G
local notation "Z" => (H × H) × (A → ℂ)

/-- Decay of finite-polynomial mixed probes passes through weak convergence
to factorization of the full countable primitive law from the two phases. -/
theorem haar_factor_of_weak_limit {L : Filter I} [L.NeBot]
    (ξs : I → ProbabilityMeasure Z) (ξ : ProbabilityMeasure Z) (hlim : Tendsto ξs L (𝓝 ξ))
    (hd : ∀ g : G × G, g ≠ 1 → ∀ (n : ℕ) (j : Fin n → A)
      (f : (Fin n → ℂ) →ᵇ ℂ), (∃ K, LipschitzWith K f) →
      Tendsto (fun i => ∫ p, evalPair g p.1 * f (fun k => p.2 (j k)) ∂(ξs i : Measure Z))
        L (𝓝 0)) :
    let ν := (ξ : Measure Z).map (fun p => p.1.1)
    ν.IsHaarMeasure ∧ (ξ : Measure Z) = (ν.prod ν).prod ((ξ : Measure Z).map Prod.snd) := by
  apply haar_factor_of_cylinders
  intro g hg n j f hf
  let F : Z →ᵇ ℂ :=
    (evalPair g).compContinuous ⟨Prod.fst,continuous_fst⟩ *
      (f.compContinuous ((read j).comp ⟨Prod.snd,continuous_snd⟩))
  have hconv :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim F
  exact tendsto_nhds_unique hconv (hd g hg n j f hf)

#print axioms haar_factor_of_weak_limit
end BKLMPhaseWeakLimit
