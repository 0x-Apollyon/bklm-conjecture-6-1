module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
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
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Star.Real
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory
open scoped ENNReal

namespace BKLMFiniteCoordinateTests

variable {ι : Type*} {A : ι → Type*} [∀ i, MetricSpace (A i)]

/-- Real continuous functions on a dependent product determined by finitely many coordinates. -/
noncomputable def cylinderAlgebra : Subalgebra ℝ C((∀ i, A i), ℝ) where
  carrier := { f | ∃ s : Finset ι, ∀ x y : ∀ i, A i,
    (∀ i ∈ s, x i = y i) → f x = f y }
  mul_mem' := by
    classical
    rintro f g ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun x y h => ?_⟩
    change f x * g x = f y * g y
    rw [hs x y (fun i hi => h i (Finset.mem_union_left _ hi)),
      ht x y (fun i hi => h i (Finset.mem_union_right _ hi))]
  add_mem' := by
    classical
    rintro f g ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun x y h => ?_⟩
    change f x + g x = f y + g y
    rw [hs x y (fun i hi => h i (Finset.mem_union_left _ hi)),
      ht x y (fun i hi => h i (Finset.mem_union_right _ hi))]
  algebraMap_mem' r := ⟨∅, fun _ _ _ => rfl⟩
  zero_mem' := ⟨∅, fun _ _ _ => rfl⟩
  one_mem' := ⟨∅, fun _ _ _ => rfl⟩

/-- Single-coordinate distance testers already separate points. -/
theorem cylinderAlgebra_separates :
    (cylinderAlgebra (A := A)).SeparatesPoints := by
  classical
  intro x y hxy
  have hn : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨i, hi⟩ := hn
  let g : C((∀ j, A j), ℝ) :=
    ⟨fun z => dist (x i) (z i), continuous_const.dist (continuous_apply i)⟩
  have hg : g ∈ cylinderAlgebra (A := A) :=
    ⟨{i}, fun u v huv => congrArg (dist (x i)) (huv i (Finset.mem_singleton_self i))⟩
  refine ⟨(g : (∀ j, A j) → ℝ), ⟨g, hg, rfl⟩, ?_⟩
  change dist (x i) (x i) ≠ dist (x i) (y i)
  rw [dist_self]
  exact (dist_pos.mpr hi).ne

/-- On a compact product, continuous functions are uniformly approximable by finite testers. -/
theorem exists_cylinder_uniform [∀ i, CompactSpace (A i)]
    (f : C((∀ i, A i), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C((∀ i, A i), ℝ), g ∈ cylinderAlgebra (A := A) ∧ ‖g - f‖ < ε := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (cylinderAlgebra (A := A)) cylinderAlgebra_separates f ε hε
  exact ⟨g, g.property, hg⟩

section Factoring

variable [∀ i, Inhabited (A i)]

/-- Cylinder dependence gives a genuine continuous test on the finite projection,
not merely a statement of pointwise invariance. -/
theorem exists_finite_factor (f : C((∀ i, A i), ℝ)) (hf : f ∈ cylinderAlgebra (A := A)) :
    ∃ (s : Finset ι) (g : C((∀ i : s, A i), ℝ)), ∀ x : ∀ i, A i,
      f x = g (fun i : s => x i) := by
  classical
  obtain ⟨s, hs⟩ := hf
  let e : (∀ i : s, A i) → (∀ i, A i) := fun x i =>
    if hi : i ∈ s then x ⟨i, hi⟩ else default
  have he : Continuous e := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simpa [e, hi] using (continuous_apply (⟨i, hi⟩ : s) :
        Continuous (fun x : ∀ j : s, A j => x ⟨i, hi⟩))
    · simpa [e, hi] using (continuous_const :
        Continuous (fun _ : ∀ j : s, A j => (default : A i)))
  refine ⟨s, ⟨fun t => f (e t), f.continuous.comp he⟩, fun x => ?_⟩
  apply hs
  intro i hi
  simp [e, hi]

end Factoring

/-- Scalar truncation to the unit interval. -/
def unitClip (x : ℝ) : ℝ := max 0 (min 1 x)

theorem unitClip_error (x y : ℝ) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    ‖unitClip x - y‖ ≤ ‖x - y‖ := by
  simp only [Real.norm_eq_abs]
  by_cases hx₀ : x < 0
  · have hx₁ : x ≤ 1 := by linarith
    rw [unitClip, min_eq_right hx₁, max_eq_left hx₀.le,
      abs_of_nonpos (by linarith : 0 - y ≤ 0), abs_of_nonpos (by linarith : x - y ≤ 0)]
    linarith
  · have hx₀' : 0 ≤ x := le_of_not_gt hx₀
    by_cases hx₁ : x ≤ 1
    · simp [unitClip, min_eq_right hx₁, max_eq_right hx₀']
    · have hx₁' : 1 ≤ x := le_of_not_ge hx₁
      rw [unitClip, min_eq_left hx₁', max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        abs_of_nonneg (by linarith : 0 ≤ 1 - y), abs_of_nonneg (by linarith : 0 ≤ x - y)]
      linarith

section Lp

variable [∀ i, CompactSpace (A i)] [MeasurableSpace (∀ i, A i)]
variable [BorelSpace (∀ i, A i)] (μ : Measure (∀ i, A i))
variable [IsProbabilityMeasure μ] [μ.WeaklyRegular]

/-- Actual (L^2) density for compact weak laws, not just uniform approximation of continuous functions. -/
theorem exists_cylinder_L2 (f : Lp ℝ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C((∀ i, A i), ℝ), g ∈ cylinderAlgebra (A := A) ∧
      ‖ContinuousMap.toLp 2 μ ℝ g - f‖ < ε := by
  let L : C((∀ i, A i), ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  have hd : DenseRange L := ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num)
  obtain ⟨F, hF⟩ := hd.exists_dist_lt f (show 0 < ε / 2 by positivity)
  rw [dist_comm, dist_eq_norm] at hF
  obtain ⟨g, hg, hclose⟩ := exists_cylinder_uniform F (show 0 < ε / 2 by positivity)
  have hnorm : ‖L‖ ≤ 1 := by
    simpa [L, measureUnivNNReal] using (ContinuousMap.toLp_norm_le (𝕜 := ℝ) (E := ℝ) (p := 2) μ)
  have he : ‖L g - L F‖ ≤ ‖g - F‖ := by
    rw [← map_sub]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)
  refine ⟨g, hg, ?_⟩
  have ht := norm_add_le (L g - L F) (L F - f)
  rw [sub_add_sub_cancel] at ht
  change ‖L g - f‖ < ε
  linarith

/-- An \(L^2\) approximant can be clipped to [0,1] at no cost, while retaining finite dependence. -/
theorem exists_bounded_cylinder_L2 (f : Lp ℝ 2 μ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C((∀ i, A i), ℝ), g ∈ cylinderAlgebra (A := A) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ ‖ContinuousMap.toLp 2 μ ℝ g - f‖ < ε := by
  obtain ⟨F, hF, hclose⟩ := exists_cylinder_L2 μ f hε
  let G : C((∀ i, A i), ℝ) := ⟨fun x => unitClip (F x),
    continuous_const.max (continuous_const.min F.continuous)⟩
  have hG : G ∈ cylinderAlgebra (A := A) := by
    obtain ⟨s, hs⟩ := hF
    exact ⟨s, fun x y h => congrArg unitClip (hs x y h)⟩
  refine ⟨G, hG, fun x => ?_, ?_⟩
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · have hcmp : ‖ContinuousMap.toLp 2 μ ℝ G - f‖ ≤ ‖ContinuousMap.toLp 2 μ ℝ F - f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hf, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ G,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ F,
        Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℝ G) f,
        Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℝ F) f] with x hx hGx hFx hxG hxF
      rw [hxG, hxF, Pi.sub_apply, Pi.sub_apply, hGx, hFx]
      exact unitClip_error (F x) (f x) hx.1 hx.2
    exact hcmp.trans_lt hclose

end Lp

end BKLMFiniteCoordinateTests

#print axioms BKLMFiniteCoordinateTests.cylinderAlgebra_separates
#print axioms BKLMFiniteCoordinateTests.exists_cylinder_uniform
#print axioms BKLMFiniteCoordinateTests.exists_cylinder_L2

#print axioms BKLMFiniteCoordinateTests.exists_finite_factor
#print axioms BKLMFiniteCoordinateTests.unitClip_error
#print axioms BKLMFiniteCoordinateTests.exists_bounded_cylinder_L2
