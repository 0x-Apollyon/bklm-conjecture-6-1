module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set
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
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.WithTopology

@[expose] public section


open scoped Topology ENNReal
open MeasureTheory Filter

namespace BKLMWeakTruncation

/-- Continuous finite-valued truncation on the compact extended real line. -/
noncomputable def clip (R : ℝ) (x : EReal) : ℝ :=
  (min (R : EReal) (max ((-R : ℝ) : EReal) x)).toReal

theorem continuous_clip {R : ℝ} (hR : 0 ≤ R) : Continuous (clip R) := by
  let c : EReal → EReal := fun x => min (R : EReal) (max ((-R : ℝ) : EReal) x)
  have hc : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  apply EReal.continuousOn_toReal.comp_continuous hc
  intro x
  have ht : c x ≠ ⊤ := ne_of_lt ((min_le_left _ _).trans_lt (EReal.coe_lt_top R))
  have hb : c x ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe (-R)).trans_le
    (le_min (by exact_mod_cast (show -R ≤ R by linarith)) (le_max_left _ _)))
  simp [ht, hb]

theorem clip_coe (R t : ℝ) : clip R (t : EReal) = min R (max (-R) t) := by
  have hmax : max ((-R : ℝ) : EReal) (t : EReal) = ((max (-R) t : ℝ) : EReal) := by
    by_cases h : -R ≤ t
    · rw [max_eq_right (by exact_mod_cast h), max_eq_right h]
    · have h' : t ≤ -R := le_of_not_ge h
      rw [max_eq_left (by exact_mod_cast h'), max_eq_left h']
  rw [clip, hmax]
  by_cases h : R ≤ max (-R) t
  · rw [min_eq_left (by exact_mod_cast h), min_eq_left h, EReal.toReal_coe]
  · have h' : max (-R) t ≤ R := le_of_not_ge h
    rw [min_eq_right (by exact_mod_cast h'), min_eq_right h', EReal.toReal_coe]

theorem clip_top (R : ℝ) : clip R ⊤ = R := by simp [clip]
theorem clip_bot (R : ℝ) (hR : 0 ≤ R) : clip R ⊥ = -R := by
  have h : ((-R : ℝ) : EReal) ≤ (R : EReal) := by exact_mod_cast (show -R ≤ R by linarith)
  rw [clip, max_eq_left bot_le, min_eq_right h, EReal.toReal_coe]

theorem norm_clip_coe_le (R t : ℝ) (hR : 0 ≤ R) :
    ‖clip R (t : EReal)‖ ≤ ‖t‖ := by
  simp only [clip_coe, Real.norm_eq_abs]
  by_cases hl : t < -R
  · rw [max_eq_left hl.le, min_eq_right (by linarith : -R ≤ R),
      abs_neg, abs_of_nonneg hR, abs_of_nonpos (by linarith : t ≤ 0)]
    linarith
  · rw [max_eq_right (le_of_not_gt hl)]
    by_cases hh : R < t
    · rw [min_eq_left hh.le, abs_of_nonneg hR, abs_of_nonneg (hR.trans hh.le)]
      exact hh.le
    · rw [min_eq_right (le_of_not_gt hh)]

/-- Exact quadratic domination of the error, adequate for uniform L² tails. -/
theorem clip_error_le_square {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ‖t - clip R (t : EReal)‖ ≤ t ^ 2 / R := by
  rw [clip_coe, Real.norm_eq_abs, le_div_iff₀ hR]
  by_cases hl : t < -R
  · rw [max_eq_left hl.le, min_eq_right (by linarith : -R ≤ R),
      abs_of_nonpos (sub_nonpos.mpr hl.le)]
    nlinarith [mul_nonneg (show 0 ≤ -t by linarith) (show 0 ≤ -t - R by linarith), sq_nonneg R]
  · rw [max_eq_right (le_of_not_gt hl)]
    by_cases hh : R < t
    · rw [min_eq_left hh.le, abs_of_nonneg (sub_nonneg.mpr hh.le)]
      nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t - R by linarith), sq_nonneg R]
    · rw [min_eq_right (le_of_not_gt hh), sub_self, abs_zero, zero_mul]
      exact sq_nonneg _

/-- Weak-test approximation: uniformly small L¹ errors on converging laws and
on the limiting law permit using an unbounded test. No claim of uniform
integrability is hidden; it is expressed by the explicit error hypotheses. -/
theorem tendsto_integral_of_approx
    {I K : Type*} [TopologicalSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    {l : Filter I} {μs : I → ProbabilityMeasure K} {μ : ProbabilityMeasure K}
    (hw : Tendsto μs l (𝓝 μ)) (F : K → ℝ)
    (ha : ∀ ε > 0, ∃ G : BoundedContinuousFunction K ℝ,
      (∀ᶠ i in l, ‖(∫ x, F x ∂(μs i : Measure K)) -
        (∫ x, G x ∂(μs i : Measure K))‖ < ε) ∧
      ‖(∫ x, F x ∂(μ : Measure K)) - (∫ x, G x ∂(μ : Measure K))‖ < ε) :
    Tendsto (fun i => ∫ x, F x ∂(μs i : Measure K)) l (𝓝 (∫ x, F x ∂(μ : Measure K))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨G, hG₁, hG₂⟩ := ha (ε / 3) (by positivity)
  have hG := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw G
  rw [Metric.tendsto_nhds] at hG
  filter_upwards [hG₁, hG (ε / 3) (by positivity)] with i hi₁ hi₂
  let a := ∫ x, F x ∂(μs i : Measure K)
  let b := ∫ x, G x ∂(μs i : Measure K)
  let c := ∫ x, G x ∂(μ : Measure K)
  let d := ∫ x, F x ∂(μ : Measure K)
  have hab : dist a b < ε / 3 := by simpa only [dist_eq_norm] using hi₁
  have hbc : dist b c < ε / 3 := hi₂
  have hcd : dist c d < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact hG₂
  change dist a d < ε
  linarith [dist_triangle a b d, dist_triangle b c d]

section Moment

variable {I K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K]

/-- A weak limiting coordinate inherits every continuous truncated square bound
from the uniform untruncated second-moment bound before the limit. -/
theorem weak_clip_second_moment
    {l : Filter I} [NeBot l] {μs : I → ProbabilityMeasure K} {μ : ProbabilityMeasure K}
    (hw : Tendsto μs l (𝓝 μ)) (v : K → EReal) (hv : Continuous v)
    (B : ℝ) (hfinite : ∀ i, ∀ᵐ x ∂(μs i : Measure K), v x ≠ ⊤ ∧ v x ≠ ⊥)
    (hi : ∀ i, Integrable (fun x => (v x).toReal ^ 2) (μs i : Measure K))
    (hb : ∀ i, (∫ x, (v x).toReal ^ 2 ∂(μs i : Measure K)) ≤ B)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ x, clip R (v x) ^ 2 ∂(μ : Measure K)) ≤ B := by
  let g := BoundedContinuousFunction.mkOfCompact
    (⟨fun x => clip R (v x) ^ 2, ((continuous_clip hR).comp hv).pow 2⟩ : C(K, ℝ))
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw g
  apply le_of_tendsto ht
  filter_upwards with i
  refine (integral_mono_ae (g.integrable (μ := (μs i : Measure K))) (hi i) ?_).trans (hb i)
  filter_upwards [hfinite i] with x hx
  change clip R (v x) ^ 2 ≤ (v x).toReal ^ 2
  have he := norm_clip_coe_le R ((v x).toReal) hR
  rw [EReal.coe_toReal hx.1 hx.2] at he
  rw [← sq_abs (clip R (v x)), ← sq_abs ((v x).toReal)]
  simpa only [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2

/-- A compact-law coordinate with a uniform continuous truncated second moment
has no mass at either compactification endpoint. -/
theorem finite_ae_of_clip_second_moment
    (μ : Measure K) [IsProbabilityMeasure μ] (v : K → EReal) (hv : Continuous v)
    (B : ℝ) (hb : ∀ R > 0, (∫ x, clip R (v x) ^ 2 ∂μ) ≤ B) :
    ∀ᵐ x ∂μ, v x ≠ ⊤ ∧ v x ≠ ⊥ := by
  let s : Set K := {x | v x = ⊤ ∨ v x = ⊥}
  have hs : MeasurableSet s := (hv.measurable (measurableSet_singleton (⊤ : EReal))).union
    (hv.measurable (measurableSet_singleton (⊥ : EReal)))
  rw [ae_iff]
  change μ {x | ¬(v x ≠ ⊤ ∧ v x ≠ ⊥)} = 0
  have hsc : {x | ¬(v x ≠ ⊤ ∧ v x ≠ ⊥)} = s := by
    ext x
    simp only [s, Set.mem_ofPred_eq, not_and_or, not_not]
  rw [hsc]
  by_contra hzero
  have hm : 0 < μ.real s := ENNReal.toReal_pos hzero (measure_ne_top _ _)
  let R := max 1 ((B + 1) / μ.real s)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hRm : B + 1 ≤ R * μ.real s := (div_le_iff₀ hm).mp (le_max_right _ _)
  let g := BoundedContinuousFunction.mkOfCompact
    (⟨fun x => clip R (v x) ^ 2, ((continuous_clip hR.le).comp hv).pow 2⟩ : C(K, ℝ))
  have hg : Integrable (fun x => clip R (v x) ^ 2) μ := by
    change Integrable (⇑g) μ
    exact g.integrable μ
  have hib : Integrable (s.indicator fun _ => R ^ 2) μ := (integrable_const _).indicator hs
  have hin : (s.indicator fun _ => R ^ 2) ≤ (fun x => clip R (v x) ^ 2) := by
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      change R ^ 2 ≤ clip R (v x) ^ 2
      rcases hx with hx | hx
      · rw [hx, clip_top]
      · rw [hx, clip_bot _ hR.le]; nlinarith
    · rw [Set.indicator_of_notMem hx]
      exact sq_nonneg _
  have hle := (integral_mono hib hg hin).trans (hb R hR)
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul] at hle
  have hm2 : R * μ.real s ≤ μ.real s * R ^ 2 := by
    rw [mul_comm R]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]) hm.le
  linarith

/-- Weak limits of uniform second-moment-bounded finite coordinates remain finite almost surely. -/
theorem weak_coordinate_finite
    {l : Filter I} [NeBot l] {μs : I → ProbabilityMeasure K} {μ : ProbabilityMeasure K}
    (hw : Tendsto μs l (𝓝 μ)) (v : K → EReal) (hv : Continuous v)
    (B : ℝ) (hfinite : ∀ i, ∀ᵐ x ∂(μs i : Measure K), v x ≠ ⊤ ∧ v x ≠ ⊥)
    (hi : ∀ i, Integrable (fun x => (v x).toReal ^ 2) (μs i : Measure K))
    (hb : ∀ i, (∫ x, (v x).toReal ^ 2 ∂(μs i : Measure K)) ≤ B) :
    ∀ᵐ x ∂(μ : Measure K), v x ≠ ⊤ ∧ v x ≠ ⊥ :=
  finite_ae_of_clip_second_moment _ v hv B
    (fun _ hR => weak_clip_second_moment hw v hv B hfinite hi hb hR.le)

/-- Fatou applied to continuous compactified clips carries the second moment
into the ordinary weak limit, after its endpoints have been excluded. -/
theorem integrable_square_of_clip_bound
    (μ : Measure K) [IsProbabilityMeasure μ] (v : K → EReal) (hv : Continuous v)
    {B : ℝ} (hB : 0 ≤ B)
    (hfin : ∀ᵐ x ∂μ, v x ≠ ⊤ ∧ v x ≠ ⊥)
    (hb : ∀ R ≥ 0, (∫ x, clip R (v x) ^ 2 ∂μ) ≤ B) :
    Integrable (fun x => (v x).toReal ^ 2) μ ∧ (∫ x, (v x).toReal ^ 2 ∂μ) ≤ B := by
  let g : ℕ → K → ℝ := fun n x => clip n (v x) ^ 2
  have hg (n : ℕ) : Continuous (g n) := ((continuous_clip (Nat.cast_nonneg n)).comp hv).pow 2
  have hgi (n : ℕ) : Integrable (g n) μ := by
    let G := BoundedContinuousFunction.mkOfCompact (⟨g n, hg n⟩ : C(K, ℝ))
    change Integrable (⇑G) μ
    exact G.integrable μ
  have he : ∀ᵐ x ∂μ, (fun n => g n x) =ᶠ[atTop] (fun _ => (v x).toReal ^ 2) := by
    filter_upwards [hfin] with x hx
    obtain ⟨N, hN⟩ := exists_nat_ge |(v x).toReal|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : |(v x).toReal| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    have ht := abs_le.mp hh
    have hc : clip n (v x) = (v x).toReal := by
      nth_rw 1 [← EReal.coe_toReal hx.1 hx.2]
      rw [clip_coe, max_eq_right ht.1, min_eq_right ht.2]
    simp only [g, hc]
  have hf : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 ((v x).toReal ^ 2)) :=
    he.mono (fun x hx => tendsto_const_nhds.congr' hx.symm)
  have hs : AEStronglyMeasurable (fun x => (v x).toReal ^ 2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hgi n).aestronglyMeasurable) hf
  have hnorm : (∫⁻ x, ENNReal.ofReal ((v x).toReal ^ 2) ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (g n x)) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [he] with x hx
        exact ((liminf_congr (hx.fun_comp ENNReal.ofReal)).trans (liminf_const _)).symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop :=
        lintegral_liminf_le (fun n => (hg n).measurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal B := by
        apply liminf_le_of_frequently_le'
        apply Frequently.of_forall
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hgi n) (Eventually.of_forall fun x => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hb n (Nat.cast_nonneg n))
  have hnn : 0 ≤ᵐ[μ] (fun x => (v x).toReal ^ 2) := Eventually.of_forall (fun x => sq_nonneg _)
  have hint : Integrable (fun x => (v x).toReal ^ 2) μ :=
    ⟨hs, (hasFiniteIntegral_iff_ofReal hnn).2 (hnorm.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hnorm

omit [CompactSpace K] in
theorem aestronglyMeasurable_coordinate
    (μ : Measure K) (v : K → EReal) (hv : Continuous v)
    (hfin : ∀ᵐ x ∂μ, v x ≠ ⊤ ∧ v x ≠ ⊥) :
    AEStronglyMeasurable (fun x => (v x).toReal) μ := by
  let g : ℕ → K → ℝ := fun n x => clip n (v x)
  have hg (n : ℕ) : Continuous (g n) := (continuous_clip (Nat.cast_nonneg n)).comp hv
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hg n).measurable.aestronglyMeasurable) ?_
  filter_upwards [hfin] with x hx
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_ge |(v x).toReal|
  filter_upwards [eventually_ge_atTop N] with n hn
  have ht := abs_le.mp (hN.trans (Nat.cast_le.mpr hn) : |(v x).toReal| ≤ (n : ℝ))
  change (v x).toReal = clip n (v x)
  nth_rw 2 [← EReal.coe_toReal hx.1 hx.2]
  rw [clip_coe, max_eq_right ht.1, min_eq_right ht.2]

/-- Bounded continuous multipliers preserve the explicit second-moment truncation error. -/
theorem weighted_clip_integral_error
    (μ : Measure K) [IsProbabilityMeasure μ] (v : K → EReal) (hv : Continuous v)
    (w : K → ℝ) (hw : Continuous w) (hwb : ∀ x, ‖w x‖ ≤ 1)
    (hfin : ∀ᵐ x ∂μ, v x ≠ ⊤ ∧ v x ≠ ⊥)
    (hi : Integrable (fun x => (v x).toReal ^ 2) μ)
    {B : ℝ} (hb : (∫ x, (v x).toReal ^ 2 ∂μ) ≤ B)
    {R : ℝ} (hR : 0 < R) :
    ‖(∫ x, w x * (v x).toReal ∂μ) - (∫ x, w x * clip R (v x) ∂μ)‖ ≤ B / R := by
  let F : K → ℝ := fun x => w x * (v x).toReal
  let G : K → ℝ := fun x => w x * clip R (v x)
  have hFm : AEStronglyMeasurable F μ :=
    hw.measurable.aestronglyMeasurable.mul (aestronglyMeasurable_coordinate μ v hv hfin)
  let Gb := BoundedContinuousFunction.mkOfCompact
    (⟨G, hw.mul ((continuous_clip hR.le).comp hv)⟩ : C(K, ℝ))
  have hG : Integrable G μ := by
    change Integrable (⇑Gb) μ
    exact Gb.integrable μ
  have he : ∀ᵐ x ∂μ, ‖F x - G x‖ ≤ (v x).toReal ^ 2 / R := by
    filter_upwards [hfin] with x hx
    rw [show F x - G x = w x * ((v x).toReal - clip R (v x)) by dsimp [F, G]; ring,
      norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hwb x)).trans ?_
    have h := clip_error_le_square hR ((v x).toReal)
    rw [EReal.coe_toReal hx.1 hx.2] at h
    exact h
  have he' : Integrable (F - G) μ := (hi.div_const R).mono' (hFm.sub hG.aestronglyMeasurable) he
  have hF : Integrable F μ := by simpa using he'.add hG
  change ‖(∫ x, F x ∂μ) - (∫ x, G x ∂μ)‖ ≤ B / R
  rw [← integral_sub hF hG]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm := integral_mono_ae he'.norm (hi.div_const R) he
  exact hm.trans (by rw [integral_div]; exact div_le_div_of_nonneg_right hb hR.le)

/-- The ordinary weak limit may be tested against a bounded continuous
multiplier times a real coordinate of uniformly bounded second moment. -/
theorem tendsto_weighted_coordinate_integral
    {l : Filter I} [NeBot l] {μs : I → ProbabilityMeasure K} {μ : ProbabilityMeasure K}
    (hwk : Tendsto μs l (𝓝 μ)) (v : K → EReal) (hv : Continuous v)
    (w : K → ℝ) (hw : Continuous w) (hwb : ∀ x, ‖w x‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hfinite : ∀ i, ∀ᵐ x ∂(μs i : Measure K), v x ≠ ⊤ ∧ v x ≠ ⊥)
    (hi : ∀ i, Integrable (fun x => (v x).toReal ^ 2) (μs i : Measure K))
    (hb : ∀ i, (∫ x, (v x).toReal ^ 2 ∂(μs i : Measure K)) ≤ B) :
    Tendsto (fun i => ∫ x, w x * (v x).toReal ∂(μs i : Measure K)) l
      (𝓝 (∫ x, w x * (v x).toReal ∂(μ : Measure K))) := by
  have hm := weak_coordinate_finite hwk v hv B hfinite hi hb
  obtain ⟨hmi, hmb⟩ := integrable_square_of_clip_bound (μ : Measure K) v hv hB hm
    (fun _ hR => weak_clip_second_moment hwk v hv B hfinite hi hb hR)
  apply tendsto_integral_of_approx hwk
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (B / ε))
  have hR : 0 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have he : B / (N : ℝ) < ε := by
    apply (div_lt_iff₀ hR).2
    rw [mul_comm]
    exact (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hN)
  let G := BoundedContinuousFunction.mkOfCompact
    (⟨fun x => w x * clip N (v x), hw.mul ((continuous_clip hR.le).comp hv)⟩ : C(K, ℝ))
  refine ⟨G, Eventually.of_forall fun i => ?_, ?_⟩
  · exact (weighted_clip_integral_error (μs i : Measure K) v hv w hw hwb
      (hfinite i) (hi i) (hb i) hR).trans_lt he
  · exact (weighted_clip_integral_error (μ : Measure K) v hv w hw hwb hm hmi hmb hR).trans_lt he

end Moment

end BKLMWeakTruncation

#print axioms BKLMWeakTruncation.continuous_clip
#print axioms BKLMWeakTruncation.clip_top
#print axioms BKLMWeakTruncation.clip_bot
#print axioms BKLMWeakTruncation.norm_clip_coe_le
#print axioms BKLMWeakTruncation.clip_error_le_square
#print axioms BKLMWeakTruncation.tendsto_integral_of_approx

#print axioms BKLMWeakTruncation.weak_clip_second_moment
#print axioms BKLMWeakTruncation.finite_ae_of_clip_second_moment
#print axioms BKLMWeakTruncation.weak_coordinate_finite

#print axioms BKLMWeakTruncation.integrable_square_of_clip_bound

#print axioms BKLMWeakTruncation.weighted_clip_integral_error
#print axioms BKLMWeakTruncation.tendsto_weighted_coordinate_integral
