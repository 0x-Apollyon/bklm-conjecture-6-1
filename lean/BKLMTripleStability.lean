module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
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
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory Filter
open scoped Topology

namespace BKLMTripleStability

/-- Trilinear telescoping for 1-bounded inputs. -/
theorem product_difference_le {𝕜 : Type*} [RCLike 𝕜]
    (a b c u v w : 𝕜) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖a * b * c - u * v * w‖ ≤ ‖a-u‖ + ‖b-v‖ + ‖c-w‖ := by
  have h₁ : ‖(a-u) * b * c‖ ≤ ‖a-u‖ := by
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc).trans
      (mul_le_of_le_one_right (norm_nonneg _) hb)
  have h₂ : ‖u * (b-v) * c‖ ≤ ‖b-v‖ := by
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc).trans
      (mul_le_of_le_one_left (norm_nonneg _) hu)
  have h₃ : ‖u * v * (c-w)‖ ≤ ‖c-w‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hu (norm_nonneg _) hv)
  calc
    ‖a * b * c - u * v * w‖ =
      ‖(a-u) * b * c + u * (b-v) * c + u * v * (c-w)‖ := by congr 1; ring
    _ ≤ ‖(a-u) * b * c + u * (b-v) * c‖ + ‖u * v * (c-w)‖ := norm_add_le _ _
    _ ≤ (‖(a-u) * b * c‖ + ‖u * (b-v) * c‖) + ‖u * v * (c-w)‖ :=
      by gcongr; apply norm_add_le
    _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃

variable {X Ω 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] [MeasurableSub₂ 𝕜] [MeasurableMul₂ 𝕜]

/-- Integrals of same-observable triples differ by at most three marginal L¹ errors.
No independence of the three roles is used. -/
theorem triple_integral_difference_le
    {μ : Measure X} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p q r : Ω → X} (hp : MeasurePreserving p ν μ) (hq : MeasurePreserving q ν μ)
    (hr : MeasurePreserving r ν μ) {f g : X → 𝕜}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) (hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1) :
    ‖(∫ z, f (p z) * f (q z) * f (r z) ∂ν) -
      (∫ z, g (p z) * g (q z) * g (r z) ∂ν)‖ ≤
      3 * ∫ x, ‖f x - g x‖ ∂μ := by
  let F : Ω → 𝕜 := fun z => f (p z) * f (q z) * f (r z)
  let G : Ω → 𝕜 := fun z => g (p z) * g (q z) * g (r z)
  let e : X → ℝ := fun x => ‖f x - g x‖
  have hem : Measurable e := (hf.sub hg).norm
  have he : Integrable e μ := Integrable.of_bound hem.aestronglyMeasurable 2 (by
    filter_upwards [hfb, hgb] with x hx hy
    have h := norm_sub_le (f x) (g x)
    simp only [e, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    linarith)
  have hcomp {s : Ω → X} (hs : MeasurePreserving s ν μ) : Integrable (fun z => e (s z)) ν :=
    hs.integrable_comp_of_integrable he
  have hmap {s : Ω → X} (hs : MeasurePreserving s ν μ) :
      (∫ z, e (s z) ∂ν) = ∫ x, e x ∂μ := by
    rw [← integral_map hs.measurable.aemeasurable hem.aestronglyMeasurable, hs.map_eq]
  have hFi : Integrable F ν := Integrable.of_bound
    (((hf.comp hp.measurable).mul (hf.comp hq.measurable)).mul (hf.comp hr.measurable)).aestronglyMeasurable 1 (by
      filter_upwards [hp.quasiMeasurePreserving.ae hfb, hq.quasiMeasurePreserving.ae hfb,
        hr.quasiMeasurePreserving.ae hfb] with z ha hb hc
      simp only [F, norm_mul]
      exact mul_le_one₀ (mul_le_one₀ ha (norm_nonneg _) hb) (norm_nonneg _) hc)
  have hGi : Integrable G ν := Integrable.of_bound
    (((hg.comp hp.measurable).mul (hg.comp hq.measurable)).mul (hg.comp hr.measurable)).aestronglyMeasurable 1 (by
      filter_upwards [hp.quasiMeasurePreserving.ae hgb, hq.quasiMeasurePreserving.ae hgb,
        hr.quasiMeasurePreserving.ae hgb] with z ha hb hc
      simp only [G, norm_mul]
      exact mul_le_one₀ (mul_le_one₀ ha (norm_nonneg _) hb) (norm_nonneg _) hc)
  change ‖(∫ z, F z ∂ν) - (∫ z, G z ∂ν)‖ ≤ 3 * ∫ x, e x ∂μ
  rw [← integral_sub hFi hGi]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    (∫ z, ‖F z - G z‖ ∂ν) ≤ ∫ z, (e (p z) + e (q z) + e (r z)) ∂ν := by
      apply integral_mono_ae (hFi.sub hGi).norm
        (((hcomp hp).add (hcomp hq)).add (hcomp hr))
      filter_upwards [hp.quasiMeasurePreserving.ae hfb, hq.quasiMeasurePreserving.ae hfb,
        hr.quasiMeasurePreserving.ae hfb, hp.quasiMeasurePreserving.ae hgb,
        hq.quasiMeasurePreserving.ae hgb] with z _ha hb hc hu hv
      exact product_difference_le _ _ _ _ _ _ hb hc hu hv
    _ = _ := by
      rw [integral_add (f := fun z => e (p z) + e (q z)) (g := fun z => e (r z))
        ((hcomp hp).add (hcomp hq)) (hcomp hr),
        integral_add (f := fun z => e (p z)) (g := fun z => e (q z)) (hcomp hp) (hcomp hq),
        hmap hp, hmap hq, hmap hr]
      ring

/-- An L¹-approximating family of bounded marginal observables has convergent
triple correlations under any coupling with the prescribed common marginal. -/
theorem tendsto_triple_integral_of_tendsto_marginal
    {I : Type*} {l : Filter I} {μ : Measure X} {ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p q r : Ω → X} (hp : MeasurePreserving p ν μ) (hq : MeasurePreserving q ν μ)
    (hr : MeasurePreserving r ν μ) {f : I → X → 𝕜} {g : X → 𝕜}
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g)
    (hfb : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ 1) (hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1)
    (h : Tendsto (fun i => ∫ x, ‖f i x - g x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, f i (p z) * f i (q z) * f i (r z) ∂ν) l
      (𝓝 (∫ z, g (p z) * g (q z) * g (r z) ∂ν)) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε / 3) (by positivity)] with i hi
  rw [dist_eq_norm, sub_zero, Real.norm_eq_abs] at hi
  rw [dist_eq_norm]
  have hc := triple_integral_difference_le hp hq hr (hf i) hg (hfb i) hgb
  linarith [le_abs_self (∫ x, ‖f i x - g x‖ ∂μ)]

end BKLMTripleStability

#print axioms BKLMTripleStability.product_difference_le
#print axioms BKLMTripleStability.triple_integral_difference_le

#print axioms BKLMTripleStability.tendsto_triple_integral_of_tendsto_marginal
