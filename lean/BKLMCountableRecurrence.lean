module

public import BKLMCompat
public import BKLMHeadConditioning
public import BKLMCountableProduct

@[expose] public section


open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal

namespace BKLMHeadMartingale

variable {D Z : ℕ → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (Z i)]

def roles (r : ∀ i, Fin 3 → Z i → D i) (j : Fin 3) (z : ∀ i, Z i) : ∀ i, D i :=
  fun i => r i j (z i)

theorem countable_product_of_finite_heads
    (μ : ∀ i, Measure (Z i)) (ν : ∀ i, Measure (D i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (r : ∀ i, Fin 3 → Z i → D i)
    (hr : ∀ i j, MeasurePreserving (r i j) (μ i) (ν i))
    (hfinite : ∀ (n : ℕ) (B : Set (∀ i : {i // i < n}, D i)),
      MeasurableSet B →
      0 < (Measure.infinitePi fun i : {i // i < n} => ν i) B →
      0 < (Measure.infinitePi fun i : {i // i < n} => μ i)
        {z | ∀ j, (fun i : {i // i < n} => r i.val j (z i)) ∈ B})
    {A : Set (∀ i, D i)} (hA : MeasurableSet A)
    (hp : 0 < Measure.infinitePi ν A) :
    0 < Measure.infinitePi μ (hit (roles r) A) := by
  let μall := Measure.infinitePi μ
  let νall := Measure.infinitePi ν
  have hrole (j : Fin 3) : MeasurePreserving (roles r j) μall νall := by
    refine ⟨Measurable.of_eval fun i => (hr i j).measurable.comp (measurable_pi_apply i), ?_⟩
    change (Measure.infinitePi μ).map (fun z i => r i j (z i)) = _
    rw [Measure.infinitePi_map_pi μ (fun i => (hr i j).measurable)]
    congr 1
    funext i
    exact (hr i j).map_eq
  refine positive_of_heads heads heads (roles r) hrole ?_ ?_ ?_ hp ?_
  · intro n j
    rw [heads_apply, heads_apply]
    let q : (∀ i : {i // i < n}, Z i) → ∀ i : {i // i < n}, D i :=
      fun x i => r i j (x i)
    have hq : Measurable q :=
      Measurable.of_eval fun i => (hr i j).measurable.comp (measurable_pi_apply i)
    intro B hB
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    exact MeasurableSpace.measurableSet_comap.mpr ⟨q ⁻¹' C, hq hC, rfl⟩
  · intro n B hB hpos
    rw [heads_apply] at hB
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    have hnmap : νall.map (takeHead (D := D) n) = Measure.infinitePi (fun i : {i // i < n} => ν i) := by
      exact Measure.infinitePi_map_restrict' (μ := ν) (I := {i | i < n})
    have hmmap : μall.map (takeHead (D := Z) n) = Measure.infinitePi (fun i : {i // i < n} => μ i) := by
      exact Measure.infinitePi_map_restrict' (μ := μ) (I := {i | i < n})
    rw [← Measure.map_apply (measurable_prefix n) hC, hnmap] at hpos
    let B' : Set (∀ i : {i // i < n}, Z i) := {z | ∀ j, (fun i : {i // i < n} => r i.val j (z i)) ∈ C}
    have hB' : MeasurableSet B' := by
      rw [show B' = ⋂ j : Fin 3, (fun z (i : {i // i < n}) => r i.val j (z i)) ⁻¹' C by ext z; simp [B']]
      refine MeasurableSet.iInter fun j => hC.preimage ?_
      exact Measurable.of_eval fun i : {i // i < n} =>
        (hr i.val j).measurable.comp (measurable_pi_apply i)
    change 0 < μall (takeHead n ⁻¹' B')
    rw [← Measure.map_apply (measurable_prefix n) hB', hmmap]
    exact hfinite n C hC hpos
  · rw [iSup_heads (D := D)]
    exact hA
  · intro n j
    rw [heads_apply, heads_apply]
    let p := takeHead (D := Z) n
    let p' := takeHead (D := D) n
    let t := suffix (D := D) n
    let q : (∀ i : {i // i < n}, Z i) → ∀ i : {i // i < n}, D i :=
      fun x i => r i j (x i)
    let s : (∀ i : {i // n ≤ i}, Z i) → ∀ i : {i // n ≤ i}, D i :=
      fun x i => r i j (x i)
    let f : (∀ i : {i // i < n}, D i) × (∀ i : {i // n ≤ i}, D i) → ℝ :=
      fun z => ind A (join n z.1 z.2)
    have hpm := measurable_prefix (D := Z) n
    have hp'm := measurable_prefix (D := D) n
    have htm := measurable_suffix (D := D) n
    have hsm : Measurable s :=
      Measurable.of_eval fun i => (hr i j).measurable.comp (measurable_pi_apply i)
    have hqm : Measurable q :=
      Measurable.of_eval fun i => (hr i j).measurable.comp (measurable_pi_apply i)
    have hum : Measurable (t ∘ roles r j) := htm.comp (hrole j).measurable
    have htailMap : μall.map (t ∘ roles r j) = νall.map t := by
      rw [← Measure.map_map htm (hrole j).measurable, (hrole j).map_eq]
    have hjoint : μall.map (fun x => (p x, t (roles r j x))) =
        (μall.map p).prod (νall.map t) := by
      rw [← htailMap]
      exact ((prefix_suffix_indep μ n).comp measurable_id hsm).map_prod_eq_prod_map_map
        hpm.aemeasurable hum.aemeasurable
    have hmarg : νall.map (fun x => (p' x, t x)) = (νall.map p').prod (νall.map t) :=
      (prefix_suffix_indep ν n).map_prod_eq_prod_map_map hp'm.aemeasurable htm.aemeasurable
    have hsmf : StronglyMeasurable f :=
      (stronglyMeasurable_const.indicator hA).comp_measurable (measurable_join n)
    have : IsProbabilityMeasure (μall.map p) := Measure.isProbabilityMeasure_map hpm.aemeasurable
    have : IsProbabilityMeasure (νall.map p') := Measure.isProbabilityMeasure_map hp'm.aemeasurable
    have : IsProbabilityMeasure (νall.map t) := Measure.isProbabilityMeasure_map htm.aemeasurable
    let fq := fun z : (∀ i : {i // i < n}, Z i) × (∀ i : {i // n ≤ i}, D i) =>
      f (q z.1, z.2)
    have hqprod : Measurable (fun z : (∀ i : {i // i < n}, Z i) ×
        (∀ i : {i // n ≤ i}, D i) => (q z.1, z.2)) :=
      (hqm.comp measurable_fst).prodMk measurable_snd
    have hmq := condExp_comap_of_product hpm hum hjoint (hsmf.comp_measurable hqprod) (by exact (integrable_const (1 : ℝ)).indicator ((measurable_join n).comp hqprod hA))
    have hm' := condExp_comap_of_product hp'm htm hmarg hsmf (by exact (integrable_const (1 : ℝ)).indicator ((measurable_join n) hA))
    have hj (x : ∀ i, Z i) : q (p x) = p' (roles r j x) := rfl
    have hind (x : ∀ i, Z i) : fq (p x, (t ∘ roles r j) x) = ind (roles r j ⁻¹' A) x := by
      change ind A (join n (q (p x)) (t (roles r j x))) = _
      rw [hj, join_split]
      by_cases h : roles r j x ∈ A <;> simp [ind, h]
    change μall[(fun x => fq (p x, (t ∘ roles r j) x)) | _] =ᵐ[μall] _ at hmq
    rw [show (fun x => fq (p x, (t ∘ roles r j) x)) = ind (roles r j ⁻¹' A) from funext hind] at hmq
    change νall[(fun x => ind A (join n (p' x) (t x))) | _] =ᵐ[νall] _ at hm'
    simp only [p', t, join_split] at hm'
    refine hmq.trans ?_
    filter_upwards [(hrole j).quasiMeasurePreserving.ae hm'] with x hx
    exact hx.symm

#print axioms countable_product_of_finite_heads

end BKLMHeadMartingale
