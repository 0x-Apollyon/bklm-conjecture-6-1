module

public import BKLMPhaseHaar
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


open BoundedContinuousFunction MeasureTheory
open scoped BoundedContinuousFunction

noncomputable section
namespace BKLMPhaseJointLaw

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [PolishSpace X] [PolishSpace Y] [Group G]

def test (χ : G →* (X →ᵇ ℂ)) (g : G) (f : Y →ᵇ ℂ) : (X × Y) →ᵇ ℂ :=
  (χ g).compContinuous ⟨Prod.fst, continuous_fst⟩ *
    f.compContinuous ⟨Prod.snd, continuous_snd⟩

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [PolishSpace X] [PolishSpace Y] in
@[simp] theorem test_apply (χ : G →* (X →ᵇ ℂ)) (g : G) (f : Y →ᵇ ℂ) (p : X × Y) :
    test χ g f p = χ g p.1 * f p.2 := rfl

/-- All character-by-observable tests determine the full *joint* law,
not merely its individual phase and observation marginals. -/
theorem ext_of_mixed_monoid (χ : G →* (X →ᵇ ℂ)) (hstar : ∀ g, star (χ g) = χ g⁻¹)
    (hx : ∀ x y : X, x ≠ y → ∃ g, χ g x ≠ χ g y)
    (F : Submonoid (Y →ᵇ ℂ)) (hF : ∀ f ∈ F, star f ∈ F)
    (hy : ∀ x y : Y, x ≠ y → ∃ f ∈ F, f x ≠ f y)
    (μ ν : Measure (X × Y)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g (f : Y →ᵇ ℂ), f ∈ F →
      (∫ p, χ g p.1 * f p.2 ∂μ) = ∫ p, χ g p.1 * f p.2 ∂ν) : μ = ν := by
  let S : Submonoid ((X × Y) →ᵇ ℂ) :=
    { carrier := { t | ∃ g f, f ∈ F ∧ t = test χ g f }
      one_mem' := by
        change ∃ g f, f ∈ F ∧ 1 = test χ g f
        refine ⟨1, 1, F.one_mem, ?_⟩
        ext p
        simp
      mul_mem' := by
        intro a b ha hb
        obtain ⟨g,f,hf,rfl⟩ := ha
        obtain ⟨k,w,hw,rfl⟩ := hb
        change ∃ l u, u ∈ F ∧ test χ g f * test χ k w = test χ l u
        refine ⟨g*k, f*w, F.mul_mem hf hw, ?_⟩
        ext p
        simp only [mul_apply, test_apply, map_mul]
        ring }
  refine BKLMPhaseHaar.ext_of_testMonoid S ?_ ?_ μ ν ?_
  · intro u hu
    obtain ⟨g,f,hf,rfl⟩ := (show ∃ g f, f ∈ F ∧ u = test χ g f from hu)
    change ∃ g' f', f' ∈ F ∧ star (test χ g f) = test χ g' f'
    refine ⟨g⁻¹, star f, hF f hf, ?_⟩
    ext p
    simp only [star_apply, test_apply, star_mul, ← hstar g, mul_comm]
  · intro p q hpq
    by_cases h₁ : p.1 = q.1
    · have h₂ : p.2 ≠ q.2 := fun he => hpq (Prod.ext h₁ he)
      obtain ⟨f,hff,hf⟩ := hy _ _ h₂
      refine ⟨test χ 1 f, ?_, ?_⟩
      · exact ⟨1,f,hff,rfl⟩
      · simpa using hf
    · obtain ⟨g,hg⟩ := hx _ _ h₁
      refine ⟨test χ g 1, ?_, ?_⟩
      · exact ⟨g,1,F.one_mem,rfl⟩
      · simpa using hg
  · intro u hu
    obtain ⟨g,f,hf,rfl⟩ := (show ∃ g f, f ∈ F ∧ u = test χ g f from hu)
    exact h g f hf

theorem ext_of_mixed (χ : G →* (X →ᵇ ℂ)) (hstar : ∀ g, star (χ g) = χ g⁻¹)
    (hx : ∀ x y : X, x ≠ y → ∃ g, χ g x ≠ χ g y)
    (hy : ∀ x y : Y, x ≠ y → ∃ f : Y →ᵇ ℂ, f x ≠ f y)
    (μ ν : Measure (X × Y)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g (f : Y →ᵇ ℂ),
      (∫ p, χ g p.1 * f p.2 ∂μ) = ∫ p, χ g p.1 * f p.2 ∂ν) : μ = ν := by
  refine ext_of_mixed_monoid χ hstar hx (⊤ : Submonoid (Y →ᵇ ℂ))
    (fun _ _ => Submonoid.mem_top _) ?_ μ ν ?_
  · simpa using hy
  · exact fun g f _ => h g f

/-- If every nontrivial phase test vanishes even after weighting by
arbitrary observation tests, the joint law is the product with the
observation marginal, not merely a law with matching marginals. -/
theorem factor_of_mixed_zero_monoid (χ : G →* (X →ᵇ ℂ))
    (hstar : ∀ g, star (χ g) = χ g⁻¹)
    (hx : ∀ x y : X, x ≠ y → ∃ g, χ g x ≠ χ g y)
    (F : Submonoid (Y →ᵇ ℂ)) (hF : ∀ f ∈ F, star f ∈ F)
    (hy : ∀ x y : Y, x ≠ y → ∃ f ∈ F, f x ≠ f y)
    (μ : Measure X) (ξ : Measure (X × Y))
    [IsProbabilityMeasure μ] [IsFiniteMeasure ξ]
    (hμ : ∀ g ≠ 1, ∫ x, χ g x ∂μ = 0)
    (hξ : ∀ g ≠ 1, ∀ f : Y →ᵇ ℂ, f ∈ F → ∫ p, χ g p.1 * f p.2 ∂ξ = 0) :
    ξ = μ.prod (ξ.map Prod.snd) := by
  apply ext_of_mixed_monoid χ hstar hx F hF hy
  intro g f hf
  rw [integral_prod_mul]
  by_cases h : g = 1
  · subst g
    rw [map_one]
    change (∫ p : X × Y, (1:ℂ) * f p.2 ∂ξ) =
      (∫ x : X, (1:ℂ) ∂μ) * (∫ y, f y ∂ξ.map Prod.snd)
    simp only [one_mul, integral_const, probReal_univ, one_smul]
    rw [integral_map measurable_snd.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  · rw [hμ g h, hξ g h f hf, zero_mul]

/-- If every nontrivial phase test vanishes even after weighting by
arbitrary observation tests, the joint law is the product with the
observation marginal, not merely a law with matching marginals. -/
theorem factor_of_mixed_zero (χ : G →* (X →ᵇ ℂ))
    (hstar : ∀ g, star (χ g) = χ g⁻¹)
    (hx : ∀ x y : X, x ≠ y → ∃ g, χ g x ≠ χ g y)
    (hy : ∀ x y : Y, x ≠ y → ∃ f : Y →ᵇ ℂ, f x ≠ f y)
    (μ : Measure X) (ξ : Measure (X × Y))
    [IsProbabilityMeasure μ] [IsFiniteMeasure ξ]
    (hμ : ∀ g ≠ 1, ∫ x, χ g x ∂μ = 0)
    (hξ : ∀ g ≠ 1, ∀ f : Y →ᵇ ℂ, ∫ p, χ g p.1 * f p.2 ∂ξ = 0) :
    ξ = μ.prod (ξ.map Prod.snd) := by
  apply ext_of_mixed χ hstar hx hy
  intro g f
  rw [integral_prod_mul]
  by_cases h : g = 1
  · subst g
    rw [map_one]
    change (∫ p : X × Y, (1:ℂ) * f p.2 ∂ξ) =
      (∫ x : X, (1:ℂ) ∂μ) * (∫ y, f y ∂ξ.map Prod.snd)
    simp only [one_mul, integral_const, probReal_univ, one_smul]
    rw [integral_map measurable_snd.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  · rw [hμ g h, hξ g h, zero_mul]

#print axioms ext_of_mixed_monoid
#print axioms factor_of_mixed_zero_monoid
#print axioms ext_of_mixed
#print axioms factor_of_mixed_zero
end BKLMPhaseJointLaw
