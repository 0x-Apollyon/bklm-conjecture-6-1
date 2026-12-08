module

public import BKLMCanonicalCountableRecurrence

@[expose] public section


open MeasureTheory ProbabilityTheory TopologicalSpace Set
open scoped ENNReal
noncomputable section
namespace BKLMCanonicalObservable
open BKLMCanonicalCountableRecurrence BKLMHeadMartingale

variable {H : Type} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [T2Space H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [CompactSpace H] [PseudoMetrizableSpace H]
variable (ν : Measure H) [IsProbabilityMeasure ν] [Measure.IsAddHaarMeasure ν]
variable (S : H →+ H) (hS : Continuous S)

include hS in
theorem observable_recurrence (d : ℕ → ℕ) (g : ((n : ℕ) → D H n) → ℝ)
    (hg : Measurable g) (hlo : ∀ x, 0 ≤ g x) (hhi : ∀ x, g x ≤ 1)
    (hpos : 0 < ∫ x, g x ∂(Measure.infinitePi (nu ν))) :
    0 < ∫ z, ∏ r : Fin 3, g (roles (read S d) r z) ∂(Measure.infinitePi (μ ν)) := by
  let ω := Measure.infinitePi (μ ν)
  let η := Measure.infinitePi (nu ν)
  let T := roles (read S d)
  have gI : Integrable g η := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa only [Real.norm_of_nonneg (hlo x)] using hhi x)
  have hG := (integral_pos_iff_support_of_nonneg hlo gI).mp hpos
  let A := Function.support g
  have hA : MeasurableSet A := hg (measurableSet_singleton (0 : ℝ)).compl
  have hhit := countable_head_recurrence ν S hS d A hA hG
  have ht (r : Fin 3) : Measurable (T r) := measurable_pi_lambda _ fun n =>
    (read_preserving ν S hS d n r).measurable.comp (measurable_pi_apply n)
  let f := fun z => ∏ r : Fin 3, g (T r z)
  have hf : Measurable f := Finset.measurable_prod _ (fun r _ => hg.comp (ht r))
  have hf0 (z : (n : ℕ) → Z H n) : 0 ≤ f z :=
    Finset.prod_nonneg fun r _ => hlo _
  have hf1 (z : (n : ℕ) → Z H n) : f z ≤ 1 :=
    Finset.prod_le_one (fun r _ => hlo _) (fun r _ => hhi _)
  have hfI : Integrable f ω := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun z => by simpa only [Real.norm_of_nonneg (hf0 z)] using hf1 z)
  apply (integral_pos_iff_support_of_nonneg hf0 hfI).mpr
  convert hhit using 2
  ext z
  simp [Function.support, f, A, hit, T, Finset.prod_ne_zero_iff]

#print axioms observable_recurrence
end BKLMCanonicalObservable
