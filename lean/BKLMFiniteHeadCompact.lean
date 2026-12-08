module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Group.Measure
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
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace BKLMFiniteHeadCompact

variable {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Sufficiently small translations of a compact set stay in a chosen open
superset, uniformly over all points of the compact set. -/
theorem small_translate {K O : Set G} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ ∀ t ∈ V, ∀ x ∈ K, x+t ∈ O := by
  have hv : ∀ᶠ t : G in 𝓝 0, ∀ x ∈ K, x+t ∈ O := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have ho : IsOpen ((fun z : G × G => z.2+z.1) ⁻¹' O) :=
      hO.preimage (continuous_snd.add continuous_fst)
    apply ho.mem_nhds
    simpa using hKO hx
  obtain ⟨V,hV,hVo,hV0⟩ := mem_nhds_iff.mp hv
  exact ⟨V,hVo,hV0,fun t ht => hV ht⟩

/-- A positive compact set with sufficiently small outer excess has a uniform
positive-measure simultaneous return under any three sufficiently small translations. -/
theorem compact_translate_overlap (μ : Measure G) [Measure.IsAddRightInvariant μ]
    {K O : Set G} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧
      ∀ t : Fin 3 → G, (∀ j, t j ∈ V) →
        μ K - 3 * μ (O \ K) ≤ μ {x | x ∈ K ∧ ∀ j, x+t j ∈ K} := by
  obtain ⟨V,hV,hV0,hsmall⟩ := small_translate hK hO hKO
  refine ⟨V,hV,hV0,fun t ht => ?_⟩
  let good : Set G := {x | x ∈ K ∧ ∀ j, x+t j ∈ K}
  let miss : Fin 3 → Set G := fun j => (fun x => x+t j) ⁻¹' (O \ K)
  have hinc : K ⊆ good ∪ ⋃ j, miss j := by
    intro x hx
    by_cases he : ∀ j, x+t j ∈ K
    · exact Or.inl ⟨hx,he⟩
    · push Not at he
      obtain ⟨j,hj⟩ := he
      exact Or.inr (mem_iUnion.mpr ⟨j,hsmall _ (ht j) _ hx,hj⟩)
  have hm (j : Fin 3) : μ (miss j) = μ (O \ K) :=
    (measurePreserving_add_right μ (t j)).measure_preimage
      (hO.measurableSet.diff hK.isClosed.measurableSet).nullMeasurableSet
  have hΚ : μ K ≤ μ good + 3 * μ (O \ K) := calc
    _ ≤ μ (good ∪ ⋃ j, miss j) := measure_mono hinc
    _ ≤ μ good + μ (⋃ j, miss j) := measure_union_le _ _
    _ ≤ μ good + ∑' j, μ (miss j) := add_le_add_right (measure_iUnion_le _) _
    _ = _ := by simp [hm, tsum_fintype, nsmul_eq_mul]
  change μ K - _ ≤ μ good
  exact tsub_le_iff_right.mpr hΚ

/-- If the common base measure dominates a positive multiple of an invariant
reference measure on a positive compact subset of B, and the residual triple
has positive mass in each common neighborhood of zero, all roles hit B with
strictly positive probability. No independence among residual roles is used. -/
theorem common_base_hit [SecondCountableTopology G] (μ ν : Measure G) [Measure.IsAddRightInvariant μ] [SigmaFinite ν]
    (σ : Measure (Fin 3 → G)) (B K O : Set G) (hB : MeasurableSet B)
    (hK : IsCompact K) (hKB : K ⊆ B) (hO : IsOpen O) (hKO : K ⊆ O)
    (hbudget : 3 * μ (O \ K) < μ K)
    (c : ℝ≥0∞) (hc : 0 < c) (hdom : c • μ.restrict K ≤ ν.restrict K)
    (hσ : ∀ V : Set G, IsOpen V → (0 : G) ∈ V → 0 < σ {t | ∀ j, t j ∈ V}) :
    0 < (σ.prod ν) {p : (Fin 3 → G) × G | ∀ j, p.2+p.1 j ∈ B} := by
  obtain ⟨V,hVo,hV0,hV⟩ := compact_translate_overlap μ hK hO hKO
  let A : Set (Fin 3 → G) := {t | ∀ j, t j ∈ V}
  let E : Set ((Fin 3 → G) × G) := {p | ∀ j, p.2+p.1 j ∈ B}
  let δ := μ K - 3 * μ (O \ K)
  have hδ : 0 < δ := tsub_pos_iff_lt.mpr hbudget
  have hsA : MeasurableSet A := by
    rw [show A = ⋂ j : Fin 3, (fun t : Fin 3 → G => t j) ⁻¹' V by ext t; simp [A]]
    exact MeasurableSet.iInter (fun j => measurable_pi_apply j hVo.measurableSet)
  have hsE : MeasurableSet E := by
    rw [show E = ⋂ j : Fin 3, (fun p : (Fin 3 → G) × G => p.2+p.1 j) ⁻¹' B by ext p; simp [E]]
    exact MeasurableSet.iInter (fun j =>
      (measurable_snd.add ((measurable_pi_apply j).comp measurable_fst)) hB)
  have hsec (t : Fin 3 → G) (ht : t ∈ A) : c*δ ≤ ν (Prod.mk t ⁻¹' E) := by
    let good : Set G := {x | x ∈ K ∧ ∀ j, x+t j ∈ K}
    have hs : MeasurableSet good := by
      rw [show good = K ∩ ⋂ j : Fin 3, (fun x : G => x+t j) ⁻¹' K by ext x; simp [good]]
      exact hK.isClosed.measurableSet.inter (MeasurableSet.iInter (fun j =>
        (measurable_id.add measurable_const) hK.isClosed.measurableSet))
    have hsub : good ⊆ K := fun _ h => h.1
    have hgc : c * μ good ≤ ν good := by
      have hh := (Measure.le_iff.mp hdom) good hs
      simpa only [Measure.smul_apply, Measure.restrict_apply hs, inter_eq_left.mpr hsub,
        smul_eq_mul] using hh
    have h1 : c*δ ≤ c*μ good := by
      gcongr
      exact hV t ht
    refine h1.trans (hgc.trans (measure_mono ?_))
    exact fun x hx j => hKB (hx.2 j)
  change 0 < (σ.prod ν) E
  rw [Measure.prod_apply hsE]
  have hp : 0 < c*δ*σ A := by positivity [hσ V hVo hV0]
  refine hp.trans_le ?_
  rw [← lintegral_indicator_const hsA (c*δ)]
  apply lintegral_mono
  intro t
  by_cases ht : t ∈ A
  · simpa only [indicator_of_mem ht] using hsec t ht
  · simp [ht]

/-- Finite-head same-set positivity when the common base has a strictly
positive continuous density against a regular invariant reference measure. -/
theorem common_base_hit_withDensity [SecondCountableTopology G]
    (μ : Measure G) [Measure.IsAddRightInvariant μ] [Measure.InnerRegular μ]
    [IsLocallyFiniteMeasure μ] (f : G → ℝ) (hf : Continuous f)
    (hfpos : ∀ x, 0 < f x)
    [SigmaFinite (μ.withDensity (fun x => ENNReal.ofReal (f x)))]
    (σ : Measure (Fin 3 → G)) (B : Set G) (hB : MeasurableSet B)
    (hBpos : 0 < μ.withDensity (fun x => ENNReal.ofReal (f x)) B)
    (hσ : ∀ V : Set G, IsOpen V → (0 : G) ∈ V → 0 < σ {t | ∀ j, t j ∈ V}) :
    0 < (σ.prod (μ.withDensity (fun x => ENNReal.ofReal (f x))))
      {p : (Fin 3 → G) × G | ∀ j, p.2+p.1 j ∈ B} := by
  have hmB : 0 < μ B := pos_iff_ne_zero.mpr (fun h => hBpos.ne'
    ((withDensity_absolutelyContinuous μ _) h))
  obtain ⟨K,hKB,hK,hKpos⟩ := hB.exists_lt_isCompact hmB
  have hsmall : μ K / (3:ℝ≥0∞) ≠ 0 := (ENNReal.div_pos hKpos.ne' (by norm_num)).ne'
  obtain ⟨O,hKO,hO,hOlt⟩ := hK.exists_isOpen_lt_add (μ := μ) hsmall
  have hexcess : μ K + μ (O \ K) < μ K + μ K / 3 := by
    rw [measure_add_sdiff hK.isClosed.measurableSet.nullMeasurableSet, union_eq_right.mpr hKO]
    exact hOlt
  have hdiff : μ (O \ K) < μ K / 3 := lt_of_not_ge (fun h =>
    hexcess.not_ge (add_le_add_right h _))
  have hbudget : (3:ℝ≥0∞) * μ (O \ K) < μ K :=
    (ENNReal.mul_lt_mul_right (a := (3:ℝ≥0∞)) (by norm_num) (by norm_num) hdiff).trans_eq
      (ENNReal.mul_div_cancel (by norm_num) (by norm_num))
  obtain ⟨d,hd,hmin⟩ := hK.exists_forall_le' hf.continuousOn (fun x _ => hfpos x)
  let c := ENNReal.ofReal d
  have hc : 0 < c := ENNReal.ofReal_pos.mpr hd
  have hmeas := hK.isClosed.measurableSet
  have hdom : c • μ.restrict K ≤ (μ.withDensity (fun x => ENNReal.ofReal (f x))).restrict K := by
    rw [restrict_withDensity hmeas, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hmeas] with x hx
    exact ENNReal.ofReal_le_ofReal (hmin x hx)
  exact common_base_hit μ _ σ B K O hB hK hKB hO hKO hbudget c hc hdom hσ

#print axioms common_base_hit_withDensity
#print axioms small_translate
#print axioms compact_translate_overlap
#print axioms common_base_hit
end BKLMFiniteHeadCompact
