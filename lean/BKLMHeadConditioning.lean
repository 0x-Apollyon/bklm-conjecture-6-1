module

public import BKLMHeadMartingale
public import Mathlib.MeasureTheory.Integral.Prod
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
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace BKLMHeadMartingale

variable {Ω P T : Type*} [mo : MeasurableSpace Ω] [mp : MeasurableSpace P]
    [MeasurableSpace T]
variable {μ : Measure Ω} {ρ : Measure P} {τ : Measure T}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]

/-- Integrating out an independent tail really is conditioning on the whole head. -/
theorem condExp_comap_of_product
    {head : Ω → P} {tail : Ω → T}
    (hh : Measurable head) (ht : Measurable tail)
    (hmap : μ.map (fun ω => (head ω, tail ω)) = ρ.prod τ)
    {f : P × T → ℝ} (hf : StronglyMeasurable f) (hi : Integrable f (ρ.prod τ)) :
    μ[(fun ω => f (head ω, tail ω)) | mp.comap head] =ᵐ[μ]
      fun ω => ∫ y, f (head ω, y) ∂τ := by
  let u : Ω → P × T := fun ω => (head ω, tail ω)
  have hu : MeasurePreserving u μ (ρ.prod τ) := ⟨hh.prodMk ht, hmap⟩
  have hp : MeasurePreserving head μ ρ := by
    simpa [u, Function.comp_def] using (measurePreserving_fst (μ := ρ) (ν := τ)).comp hu
  let g : P → ℝ := fun p => ∫ y, f (p, y) ∂τ
  have hgi : Integrable g ρ := hi.integral_prod_left
  have hgs : StronglyMeasurable g := hf.integral_prod_right'
  have hhead : Measurable[mp.comap head, mp] head := fun _ hs => ⟨_, hs, rfl⟩
  change μ[f ∘ u | mp.comap head] =ᵐ[μ] g ∘ head
  refine (ae_eq_condExp_of_forall_setIntegral_eq (f := f ∘ u) (g := g ∘ head)
    hh.comap_le (hu.integrable_comp_of_integrable hi) ?_ ?_ ?_).symm
  · intro s _ _
    exact (hp.integrable_comp_of_integrable hgi).integrableOn
  · intro s hs _
    obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have hprod : MeasurableSet (S ×ˢ (univ : Set T)) := hS.prod MeasurableSet.univ
    have he : head ⁻¹' S = u ⁻¹' (S ×ˢ (univ : Set T)) := by
      ext ω
      simp [u]
    change (∫ ω in head ⁻¹' S, g (head ω) ∂μ) = ∫ ω in head ⁻¹' S, f (u ω) ∂μ
    conv_lhs =>
      rw [← setIntegral_map hS (show AEStronglyMeasurable g (μ.map head) by rw [hp.map_eq]; exact hgs.aestronglyMeasurable) hh.aemeasurable, hp.map_eq]
    rw [he, ← setIntegral_map hprod (show AEStronglyMeasurable f (μ.map u) by rw [hu.map_eq]; exact hf.aestronglyMeasurable) hu.measurable.aemeasurable,
      hu.map_eq, setIntegral_prod f hi.integrableOn]
    simp [g]
  · exact (hgs.comp_measurable hhead).aestronglyMeasurable

#print axioms condExp_comap_of_product

end BKLMHeadMartingale
