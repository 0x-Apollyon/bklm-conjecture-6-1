module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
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
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.RCLike.BoundedContinuous
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.RCLike
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Star.Real
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory BoundedContinuousFunction
open scoped BoundedContinuousFunction ComplexConjugate

noncomputable section
namespace BKLMPhaseHaar

variable {X G : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [PolishSpace X] [Group G]

/-- Equal integrals on a separating, conjugation-closed monoid of bounded
continuous tests imply equality of finite measures. -/
theorem ext_of_testMonoid (S : Submonoid (X →ᵇ ℂ))
    (hstar : ∀ f ∈ S, star f ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : ∀ f ∈ S, ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  let B := StarAlgebra.adjoin ℂ (S : Set (X →ᵇ ℂ))
  have hspan : B.toSubalgebra.toSubmodule = Submodule.span ℂ (S : Set (X →ᵇ ℂ)) := by
    unfold B
    rw [StarAlgebra.adjoin_eq_span]
    have hu : (S : Set (X →ᵇ ℂ)) ∪ star (S : Set (X →ᵇ ℂ)) = S := by
      apply Set.union_eq_left.mpr
      intro f hf
      have hf' : star f ∈ S := hf
      change f ∈ S
      simpa only [star_star] using hstar _ hf'
    rw [hu, Submonoid.closure_eq]
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (A := B) (P := μ) (P' := ν)
  · intro x y hxy
    obtain ⟨f, hf, hfxy⟩ := hsep x y hxy
    have hin : f ∈ B := StarAlgebra.subset_adjoin _ _ hf
    use f
    simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
      SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
    exact ⟨⟨f, hin, rfl⟩, hfxy⟩
  · intro f hf
    have he : f ∈ Submodule.span ℂ (S : Set (X →ᵇ ℂ)) := hspan ▸ (show f ∈ B.toSubalgebra.toSubmodule from hf)
    clear hf
    induction he using Submodule.span_induction with
    | mem f hf => exact hμν f hf
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [BoundedContinuousFunction.add_apply]
      rw [integral_add (f.integrable μ) (g.integrable μ), integral_add (f.integrable ν) (g.integrable ν), hf, hg]
    | smul z f _ hf =>
      simp only [BoundedContinuousFunction.smul_apply, integral_smul, hf]

/-- A complete family of bounded continuous characters determines a law
on any Polish carrier. No abstract group-dual theorem is required. -/
theorem ext_of_characters (χ : G →* (X →ᵇ ℂ)) (hstar : ∀ g, star (χ g) = χ g⁻¹)
    (hsep : ∀ x y : X, x ≠ y → ∃ g, χ g x ≠ χ g y)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g, ∫ x, χ g x ∂μ = ∫ x, χ g x ∂ν) : μ = ν := by
  let S : Submonoid (X →ᵇ ℂ) :=
    { carrier := Set.range χ
      one_mem' := ⟨1, map_one χ⟩
      mul_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨x*y, map_mul χ x y⟩ }
  refine ext_of_testMonoid S ?_ ?_ μ ν ?_
  · intro f hf
    obtain ⟨g,rfl⟩ := (show f ∈ Set.range χ from hf)
    change star (χ g) ∈ Set.range χ
    refine ⟨g⁻¹, ?_⟩
    exact (hstar g).symm
  · intro x y hxy
    obtain ⟨g,hg⟩ := hsep x y hxy
    exact ⟨χ g, (show χ g ∈ Set.range χ from ⟨g,rfl⟩), hg⟩
  · intro f hf
    obtain ⟨g,rfl⟩ := (show f ∈ Set.range χ from hf)
    exact h g

section Invariance
variable [Group X] [IsTopologicalGroup X]

/-- From vanishing nontrivial Fourier coefficients alone one obtains
translation invariance of this very limit measure, not an imported Haar model. -/
theorem invariant_of_vanishing (χ : G →* (X →ᵇ ℂ))
    (hstar : ∀ g, star (χ g) = χ g⁻¹)
    (hsep : ∀ x y : X, x ≠ y → ∃ g, χ g x ≠ χ g y)
    (hmul : ∀ g x y, χ g (x*y) = χ g x * χ g y)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : ∀ g, g ≠ 1 → (∫ x, χ g x ∂μ) = 0) :
    μ.IsMulLeftInvariant := by
  constructor
  intro a
  have hmeas : Measurable (fun x : X => a*x) := (continuous_const.mul continuous_id).measurable
  apply ext_of_characters χ hstar hsep
  intro g
  rw [integral_map hmeas.aemeasurable (χ g).continuous.measurable.aestronglyMeasurable]
  by_cases hg : g = 1
  · subst g
    simp
  · simp_rw [hmul, integral_const_mul, h g hg, mul_zero]

end Invariance

#print axioms ext_of_testMonoid
#print axioms ext_of_characters
#print axioms invariant_of_vanishing
end BKLMPhaseHaar
