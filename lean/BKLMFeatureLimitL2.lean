module

public import BKLMCompactCharacteristic

@[expose] public section


open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace BKLMFeatureLimitL2
open BKLMCompactCharacteristic BKLMSelectedCompactLaw BKLMActualFeatureClass BKLMCompactFactorLaw
open BKLMVariationalApprox

local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩
local instance : MeasurableSpace FullRow := borel _
local instance : BorelSpace FullRow := ⟨rfl⟩
local instance : MeasurableSpace FullJoint := borel _
local instance : BorelSpace FullJoint := ⟨rfl⟩

def featureMeasure (η : ProbabilityMeasure FullJoint) : Measure CompactFeatures :=
  (marginal η 0 : Measure FullRow).map featureRow

instance (η : ProbabilityMeasure FullJoint) : IsProbabilityMeasure (featureMeasure η) :=
  by
    constructor
    rw [featureMeasure, Measure.map_apply continuous_featureRow.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem preserving_featureRow (η : ProbabilityMeasure FullJoint) :
    MeasurePreserving featureRow (marginal η 0 : Measure FullRow) (featureMeasure η) :=
  ⟨continuous_featureRow.measurable,rfl⟩

theorem boundedLp {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (u : X → ℝ) (hu : Measurable u) (hb : ∀ x, u x ∈ Set.Icc 0 1) :
    MemLp u 2 μ :=
  MemLp.of_bound hu.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact (hb x).2)

theorem optimizer (η : ProbabilityMeasure FullJoint) (m : ℝ)
    (r : ℕ → CompactFeatures → ℝ) (hr : ∀ n, Continuous (r n))
    (hr' : ∀ n v, r n v ∈ Set.Icc 0 1)
    (hhigh : ∀ n, (∫ x, (density x-r n (featureRow x))^2 ∂(marginal η 0 : Measure FullRow))
        ≤ m + tol n)
    (hlower : ∀ q : CompactFeatures → ℝ, Continuous q → (∀ v, q v ∈ Set.Icc 0 1) →
        m ≤ ∫ x, (density x-q (featureRow x))^2 ∂(marginal η 0 : Measure FullRow)) :
    let μ := featureMeasure η
    let a : ℕ → Lp ℝ 2 μ := fun n => (boundedLp μ _ (hr n).measurable (hr' n)).toLp (r n)
    ∃ g : Lp ℝ 2 μ, Tendsto a atTop (𝓝 g) ∧ (∀ᵐ x ∂μ, g x ∈ Set.Icc 0 1) ∧
      (∫ x, g x ∂μ) = (∫ x, density x ∂(marginal η 0 : Measure FullRow)) := by
  dsimp only
  let μ := featureMeasure η
  let ν : Measure FullRow := marginal η 0
  let a : ℕ → Lp ℝ 2 μ := fun n => (boundedLp μ _ (hr n).measurable (hr' n)).toLp (r n)
  let f : Lp ℝ 2 ν := (boundedLp ν density continuous_density.measurable
    (fun x => x.1.2)).toLp density
  let T := pullbackL2 featureRow (preserving_featureRow η)
  have hf : f =ᵐ[ν] density := MemLp.coeFn_toLp _
  have ha (n : ℕ) : a n =ᵐ[μ] r n := MemLp.coeFn_toLp _
  have hTa (n : ℕ) : T (a n) =ᵐ[ν] r n ∘ featureRow :=
    (Lp.coeFn_compMeasurePreserving (a n) (preserving_featureRow η)).trans
      ((preserving_featureRow η).quasiMeasurePreserving.ae_eq (ha n))
  have hEq (n : ℕ) : loss f (T (a n)) =
      ∫ x, (density x-r n (featureRow x))^2 ∂ν := by
    rw [loss_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf,hTa n] with x hx hi
    rw [hx,hi]
    rfl
  have hmid (i j : ℕ) : m ≤ loss f (midpoint (T (a i)) (T (a j))) := by
    rw [loss_eq_integral]
    let q : CompactFeatures → ℝ := fun v => (r i v+r j v)/2
    refine (hlower q ((hr i |>.add (hr j)).div_const _) (fun v =>
      ⟨by dsimp [q]; linarith [(hr' i v).1,(hr' j v).1],
        by dsimp [q]; linarith [(hr' i v).2,(hr' j v).2]⟩)).trans_eq ?_
    apply integral_congr_ae
    filter_upwards [hf,hTa i,hTa j,
      Lp.coeFn_smul (1/2 : ℝ) (T (a i)+T (a j)), Lp.coeFn_add (T (a i)) (T (a j))]
      with x hx hi hj hs ha'
    rw [← hx, BKLMVariationalApprox.midpoint,hs,Pi.smul_apply,ha',Pi.add_apply,hi,hj]
    dsimp [q,Function.comp_def]
    ring
  obtain ⟨g,hg,hmin,hg'⟩ := exists_feature_only_minimizer featureRow (preserving_featureRow η)
    f m a (fun n => (ha n).mono fun x hx => hx ▸ hr' n x)
    (fun n => by rw [hEq]; exact hlower (r n) (hr n) (hr' n))
    (fun n => by rw [hEq]; exact hhigh n) hmid
  refine ⟨g,hg,hg',?_⟩
  let w : Lp ℝ 2 ν := (boundedLp ν (fun _ => 1) measurable_const (fun _ => by norm_num)).toLp _
  have hw : w =ᵐ[ν] (fun _ => 1) := MemLp.coeFn_toLp _
  have hfit : ∀ (n : ℕ) (t : ℝ), m ≤ loss f (clipL2 (T (a n) + t • w)) := by
    intro n t
    let q : CompactFeatures → ℝ := fun x => clip01 (r n x+t)
    have hq : Continuous q := lipschitz_clip01.continuous.comp ((hr n).add continuous_const)
    refine (hlower q hq (fun _ => clip01_mem _)).trans_eq ?_
    rw [loss_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf, hTa n, hw,coe_clipL2 (T (a n)+t • w),
      Lp.coeFn_smul t w,Lp.coeFn_add (T (a n)) (t • w)] with x hx ht h1 hc hs ha'
    rw [← hx,hc,Function.comp_apply,ha',Pi.add_apply,hs,Pi.smul_apply,ht,h1]
    simp [q]
  have hF : ∀ᵐ x ∂ν, f x ∈ Set.Icc (0 : ℝ) 1 := hf.mono fun x hx => hx.symm ▸ x.1.2
  have h := integral_residual_eq_zero f (T g) w (fun n => T (a n)) m hF
    (T.continuous.continuousAt.tendsto.comp hg) hmin hfit
  have hTg : T g =ᵐ[ν] g ∘ featureRow := Lp.coeFn_compMeasurePreserving g (preserving_featureRow η)
  have hres : (∫ x, density x - g (featureRow x) ∂ν) = 0 := by
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards [hf,hw,hTg] with x hx hw' hg'
    rw [hx,hw',hg',mul_one]
    rfl
  have hfi : Integrable density ν := (boundedLp ν _ continuous_density.measurable
    (fun x => x.1.2)).integrable (by norm_num)
  have hgi : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
  have hgpi : Integrable (fun x => g (featureRow x)) ν :=
    hgi.comp_measurable continuous_featureRow.measurable
  rw [integral_sub hfi hgpi] at hres
  have eq : (∫ x, g x ∂μ) = (∫ x, g (featureRow x) ∂ν) :=
    integral_map continuous_featureRow.measurable.aemeasurable hgi.aestronglyMeasurable
  linarith

#print axioms optimizer
end BKLMFeatureLimitL2
