module

public import BKLMHermiteComplete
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
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace BKLMGaussianWeighted
open BKLMHermiteTensor

def c : ℝ := (√(2 * Real.pi))⁻¹ / (√(2 * Real.pi * 2))⁻¹

theorem c_pos : 0 < c := by unfold c; positivity

def tilt (x : ℝ) : ℝ := c * Real.exp (-(x^2/4))

theorem tilt_nonneg (x : ℝ) : 0 ≤ tilt x := mul_nonneg c_pos.le (Real.exp_pos _).le

theorem continuous_tilt : Continuous tilt := by unfold tilt; fun_prop

theorem pdf_tilt (x : ℝ) :
    gaussianPDFReal 0 2 x * tilt x = gaussianPDFReal 0 1 x := by
  have hb : (√(2 * Real.pi * 2))⁻¹ ≠ 0 := ne_of_gt (by positivity)
  simp only [gaussianPDFReal, NNReal.coe_ofNat, NNReal.coe_one, sub_zero, mul_one, tilt]
  calc
    _ = ((√(2 * Real.pi * 2))⁻¹ * c) *
        (Real.exp (-(x^2/(2*2))) * Real.exp (-(x^2/4))) := by ring
    _ = _ := by
      rw [← Real.exp_add, show (√(2 * Real.pi * 2))⁻¹ * c = (√(2 * Real.pi))⁻¹ by
        unfold c; field_simp]
      congr 1
      ring

/-- Variance-one Gaussian density relative to variance two. -/
theorem variance_one_withDensity :
    gaussianReal 0 1 = (gaussianReal 0 2).withDensity (fun x => ENNReal.ofReal (tilt x)) := by
  rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    gaussianReal_of_var_ne_zero 0 (by norm_num : (2 : ℝ≥0) ≠ 0),
    ← withDensity_mul _ (measurable_gaussianPDF 0 2) continuous_tilt.measurable.ennreal_ofReal]
  congr 1
  ext x
  simp only [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), pdf_tilt]

theorem tilt_integrable :
    Integrable tilt (gaussianReal 0 2) := by
  have hu : Integrable (fun _ : ℝ => (1:ℝ))
      ((gaussianReal 0 2).withDensity (fun x => ENNReal.ofReal (tilt x))) := by
    rw [← variance_one_withDensity]
    exact integrable_const 1
  have hv := (integrable_withDensity_iff_integrable_smul'
    continuous_tilt.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hu
  simpa [ENNReal.toReal_ofReal (tilt_nonneg _)] using hv

variable (ι : Type*) [Fintype ι]

def law2 : Measure (ι → ℝ) := Measure.pi (fun _ : ι => gaussianReal 0 2)

def density (x : ι → ℝ) : ℝ := ∏ i, tilt (x i)

theorem continuous_density : Continuous (density ι) := by
  unfold density
  exact continuous_finsetProd _ (fun i _ => continuous_tilt.comp (continuous_apply i))

/-- Exact Radon–Nikodym formula for finite Gaussian products on the coordinate space. -/
theorem law_withDensity :
    law ι = (law2 ι).withDensity (fun x => ENNReal.ofReal (density ι x)) := by
  classical
  apply Measure.pi_eq
  intro S hS
  have hm : MeasurableSet (Set.pi Set.univ S) := MeasurableSet.pi Set.countable_univ (fun i _ => hS i)
  rw [withDensity_apply _ hm]
  have ht (i : ι) : Integrable ((S i).indicator tilt) (gaussianReal 0 2) :=
    tilt_integrable.indicator (hS i)
  have hNN (x : ι → ℝ) : 0 ≤ ∏ i, (S i).indicator tilt (x i) := by
    exact Finset.prod_nonneg (fun i _ => Set.indicator_nonneg (fun x _ => tilt_nonneg x) _)
  have hi : ((Set.pi Set.univ S).indicator
      (fun x => ENNReal.ofReal (density ι x))) =
      fun x => ENNReal.ofReal (∏ i, (S i).indicator tilt (x i)) := by
    funext x
    by_cases hx : x ∈ Set.pi Set.univ S
    · rw [Set.indicator_of_mem hx]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      have hm' : ∃ i, x i ∉ S i := by
        by_contra! h
        exact hx (fun i _ => h i)
      obtain ⟨i, hi⟩ := hm'
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), ENNReal.ofReal_zero]
  unfold law2
  rw [← lintegral_indicator hm, hi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod ht) (ae_of_all _ hNN),
    integral_fintype_prod_eq_prod (fun i => (S i).indicator tilt)]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [ofReal_integral_eq_lintegral_ofReal (ht i)
      (ae_of_all _ (fun x => Set.indicator_nonneg (fun r _ => tilt_nonneg r) x))]
    rw [show (fun x => ENNReal.ofReal ((S i).indicator tilt x)) =
          (S i).indicator (fun x => ENNReal.ofReal (tilt x)) by
      funext x; by_cases hx : x ∈ S i <;> simp [Set.indicator, hx],
      lintegral_indicator (hS i), ← withDensity_apply _ (hS i), ← variance_one_withDensity]
  · intro i _
    exact integral_nonneg (Set.indicator_nonneg (fun r _ => tilt_nonneg r))

def energy (x : ι → ℝ) : ℝ := ∑ i, (x i)^2

theorem weight_density_le (x : ι → ℝ) :
    (1+energy ι x) * density ι x ≤ 4*c^(Fintype.card ι) := by
  have hn : 0 ≤ energy ι x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : density ι x = c^(Fintype.card ι) * Real.exp (-(energy ι x/4)) := by
    simp only [density, tilt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Real.exp_sum, energy, Finset.sum_neg_distrib, Finset.sum_div]
  have hu : 1+energy ι x ≤ 4 * Real.exp (energy ι x/4) := by
    linarith [Real.add_one_le_exp (energy ι x/4)]
  rw [he, ← mul_assoc, mul_comm (1+energy ι x) _, mul_assoc]
  have ht := mul_le_mul_of_nonneg_right hu (Real.exp_pos (-(energy ι x/4))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at ht
  simpa [mul_comm] using mul_le_mul_of_nonneg_left ht (pow_nonneg c_pos.le (Fintype.card ι))

def weight (x : ι → ℝ) : ℝ≥0∞ := ENNReal.ofReal (1+energy ι x)

theorem measurable_weight : Measurable (weight ι) := by
  unfold weight energy
  fun_prop

/-- The weighted variance-one measure is bounded by a finite multiple of
the variance-two measure. The constant may depend on the finite dimension;
density only requires approximation to arbitrarily small error. -/
theorem weighted_measure_le :
    (law ι).withDensity (weight ι) ≤
      ENNReal.ofReal (4*c^(Fintype.card ι)) • law2 ι := by
  rw [law_withDensity, ← withDensity_mul _ (continuous_density ι).measurable.ennreal_ofReal
    (measurable_weight ι), ← withDensity_const]
  apply withDensity_mono
  filter_upwards [] with x
  change ENNReal.ofReal (density ι x) * ENNReal.ofReal (1+energy ι x) ≤ _
  have hd : 0 ≤ density ι x := Finset.prod_nonneg (fun _ _ => tilt_nonneg _)
  rw [← ENNReal.ofReal_mul hd, mul_comm (density ι x)]
  exact ENNReal.ofReal_le_ofReal (weight_density_le ι x)

/-- Weighted error bound for any measurable nonnegative error integrand. -/
theorem weighted_error_le (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, weight ι x * f x ∂law ι) ≤
      ENNReal.ofReal (4*c^(Fintype.card ι)) * (∫⁻ x, f x ∂law2 ι) := by
  change (∫⁻ x, (weight ι * f) x ∂law ι) ≤ _
  rw [← lintegral_withDensity_eq_lintegral_mul _ (measurable_weight ι) hf]
  have h := lintegral_mono' (weighted_measure_le ι) (le_refl f)
  rw [lintegral_smul_measure] at h
  exact h

theorem law2_eq_map :
    law2 ι = (law ι).map (fun x i => Real.sqrt 2 * x i) := by
  unfold law2 law
  have hm (i : ι) : AEMeasurable (fun z : ℝ => Real.sqrt 2 * z) (gaussianReal 0 1) :=
    (measurable_const.mul measurable_id).aemeasurable
  rw [Measure.pi_map_pi hm]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply Subtype.ext
    simp only [mul_one]
    exact (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).symm

instance isGaussian_law2 : IsGaussian (law2 ι) := by
  let T : (ι → ℝ) →L[ℝ] (ι → ℝ) := Real.sqrt 2 • ContinuousLinearMap.id ℝ (ι → ℝ)
  rw [law2_eq_map]
  change IsGaussian ((law ι).map T)
  infer_instance

#print axioms weighted_measure_le
#print axioms weighted_error_le
#print axioms law2_eq_map
#print axioms variance_one_withDensity
#print axioms law_withDensity
#print axioms weight_density_le
end BKLMGaussianWeighted
