module

public import BKLMFeatureLimitL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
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
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Data.Fintype.Order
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
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace BKLMTripleLpContinuity

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure X} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem integral_norm_le_L2 (u : Lp ℝ 2 μ) : (∫ x, ‖u x‖ ∂μ) ≤ ‖u‖ := by
  rw [← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable u), ← toReal_eLpNorm,
    Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

def read (π : Fin 3 → Ω → X) (u : X → ℝ) (p : Ω) : ℝ :=
  u (π 0 p) * u (π 1 p) * u (π 2 p)

omit [IsProbabilityMeasure μ] in
theorem integrable_read (π : Fin 3 → Ω → X) (hπ : ∀ j, MeasurePreserving (π j) ν μ)
    {u : X → ℝ} (hu : Measurable u) (hb : ∀ᵐ p ∂μ, u p ∈ Set.Icc 0 1) :
    Integrable (read π u) ν := by
  apply Integrable.of_bound (((hu.comp (hπ 0).measurable).mul
    (hu.comp (hπ 1).measurable)).mul (hu.comp (hπ 2).measurable)).aestronglyMeasurable 1
  filter_upwards [(hπ 0).quasiMeasurePreserving.ae hb,
    (hπ 1).quasiMeasurePreserving.ae hb,(hπ 2).quasiMeasurePreserving.ae hb] with p h0 h1 h2
  have hi (j : Fin 3) (h : u (π j p) ∈ Set.Icc 0 1) : |u (π j p)| ≤ 1 :=
    (abs_of_nonneg h.1).trans_le h.2
  change ‖read π u p‖ ≤ 1
  rw [read,norm_mul,norm_mul]
  simp only [Real.norm_eq_abs]
  have h := mul_le_one₀ (mul_le_one₀ (hi 0 h0) (abs_nonneg _) (hi 1 h1))
    (abs_nonneg _) (hi 2 h2)
  exact h

theorem triple_control (π : Fin 3 → Ω → X) (hπ : ∀ j, MeasurePreserving (π j) ν μ)
    (u v : Lp ℝ 2 μ) (hu : ∀ᵐ p ∂μ, u p ∈ Set.Icc 0 1)
    (hv : ∀ᵐ p ∂μ, v p ∈ Set.Icc 0 1) :
    |(∫ p, read π u p ∂ν)-(∫ p, read π v p ∂ν)| ≤ 3 * ‖u-v‖ := by
  let w := u-v
  have he (j : Fin 3) : ∀ᵐ p ∂ν, w (π j p) = u (π j p) - v (π j p) :=
    (hπ j).quasiMeasurePreserving.ae (Lp.coeFn_sub u v)
  have hw (j : Fin 3) : Integrable (fun p => ‖w (π j p)‖) ν :=
    by
      have hi := ((Lp.memLp w).integrable (by norm_num)).norm
      have hs : Integrable (fun x => ‖w x‖) (ν.map (π j)) :=
        (congrArg (fun ρ => Integrable (fun x => ‖w x‖) ρ) (hπ j).map_eq).mpr hi
      exact hs.comp_measurable (hπ j).measurable
  have hIu := integrable_read π hπ (Lp.stronglyMeasurable u).measurable hu
  have hIv := integrable_read π hπ (Lp.stronglyMeasurable v).measurable hv
  rw [← integral_sub hIu hIv, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ p, ‖w (π 0 p)‖+‖w (π 1 p)‖+‖w (π 2 p)‖ ∂ν := by
      apply integral_mono_ae (hIu.sub hIv).norm ((hw 0 |>.add (hw 1)).add (hw 2))
      filter_upwards [he 0,he 1,he 2,
        (hπ 0).quasiMeasurePreserving.ae hu,(hπ 1).quasiMeasurePreserving.ae hu,
        (hπ 2).quasiMeasurePreserving.ae hu,(hπ 0).quasiMeasurePreserving.ae hv,
        (hπ 1).quasiMeasurePreserving.ae hv,(hπ 2).quasiMeasurePreserving.ae hv]
        with p he0 he1 he2 hu0 hu1 hu2 hv0 hv1 hv2
      simp only [Pi.sub_apply,read]
      change _ ≤ ‖w (π 0 p)‖+‖w (π 1 p)‖+‖w (π 2 p)‖
      rw [he0,he1,he2]
      have hU (j : Fin 3) (h : u (π j p) ∈ Set.Icc 0 1) : ‖u (π j p)‖ ≤ 1 :=
        (Real.norm_eq_abs _).trans_le ((abs_of_nonneg h.1).trans_le h.2)
      have hV (j : Fin 3) (h : v (π j p) ∈ Set.Icc 0 1) : ‖v (π j p)‖ ≤ 1 :=
        (Real.norm_eq_abs _).trans_le ((abs_of_nonneg h.1).trans_le h.2)
      rw [show u (π 0 p)*u (π 1 p)*u (π 2 p)-v (π 0 p)*v (π 1 p)*v (π 2 p) =
        (u (π 0 p)-v (π 0 p))*(u (π 1 p)*u (π 2 p)) +
        (u (π 1 p)-v (π 1 p))*(v (π 0 p)*u (π 2 p)) +
        (u (π 2 p)-v (π 2 p))*(v (π 0 p)*v (π 1 p)) by ring]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · simp only [norm_mul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _)
          (mul_le_one₀ (hU 1 hu1) (norm_nonneg _) (hU 2 hu2)))
          (mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (hV 0 hv0) (norm_nonneg _) (hU 2 hu2)))
      · simp only [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (mul_le_one₀ (hV 0 hv0) (norm_nonneg _) (hV 1 hv1))
    _ = 3 * (∫ x, ‖w x‖ ∂μ) := by
      have h₁ := integral_add ((hw 0).add (hw 1)) (hw 2)
      have h₂ := integral_add (hw 0) (hw 1)
      simp only [Pi.add_apply] at h₁
      rw [h₁,h₂]
      have hi (j : Fin 3) : (∫ p, ‖w (π j p)‖ ∂ν) = ∫ x, ‖w x‖ ∂μ := by
        exact (integral_map (hπ j).measurable.aemeasurable
          (Lp.stronglyMeasurable w).measurable.norm.aestronglyMeasurable).symm.trans
          (congrArg (fun ρ => ∫ x, ‖w x‖ ∂ρ) (hπ j).map_eq)
      rw [hi,hi,hi]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_le_L2 w) (by norm_num)

#print axioms triple_control
end BKLMTripleLpContinuity
