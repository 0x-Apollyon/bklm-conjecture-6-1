module

public import BKLMFeatureSelection

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMActualOptimizer
open BKLMFiniteSeedUpdate BKLMActualFeatureClass BKLMSeedScore BKLMClippedLoss

variable {I : Type*} {ι : I → Type*} [∀ i, Fintype (ι i)]

theorem loss_range {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f a : X → ℝ} (hf : Measurable f) (ha : Measurable a)
    (hf' : ∀ x, f x ∈ Set.Icc 0 1) (ha' : ∀ x, a x ∈ Set.Icc 0 1) :
    (∫ x, (f x-a x)^2 ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hp (x : X) : (f x-a x)^2 ≤ 1 := by
    have hr : |f x-a x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hf' x).1,(ha' x).2],by linarith [(hf' x).2,(ha' x).1]⟩
    rw [← sq_abs (f x-a x)]
    nlinarith [abs_nonneg (f x-a x)]
  refine ⟨integral_nonneg fun x => sq_nonneg _,?_⟩
  have hi : Integrable (fun x => (f x-a x)^2) μ :=
    bounded_integrable (c := 1) ((hf.sub ha).pow_const _) fun x => by
      simpa only [abs_of_nonneg (sq_nonneg (f x-a x))] using hp x
  simpa using integral_mono_ae hi (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall hp)

theorem exists_score (U : Ultrafilter I) (f : Samples ι)
    (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) :
    ∃ score : admissible ι → ℝ,
      (∀ a, score a ∈ Set.Icc 0 1) ∧
      ∀ a, Tendsto (fun i => loss (f i) (a.1 i)) (U : Filter I) (𝓝 (score a)) := by
  classical
  have h (a : admissible ι) : ∃ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun i => loss (f i) (a.1 i)) (U : Filter I) (𝓝 x) := by
    let q : I → ℝ := fun i => loss (f i) (a.1 i)
    have hq (i : I) : q i ∈ Set.Icc (0 : ℝ) 1 :=
      loss_range (hf i) ((measurable_and_range ι a.1 a.2).1 i)
        (hf' i) ((measurable_and_range ι a.1 a.2).2 i)
    apply isCompact_Icc.ultrafilter_le_nhds (U.map q)
    rw [Filter.le_principal_iff]
    change (q ⁻¹' Set.Icc (0 : ℝ) 1) ∈ (U : Filter I)
    exact Filter.Eventually.of_forall hq
  choose score h₁ h₂ using h
  exact ⟨score,h₁,h₂⟩

theorem select_score (score : admissible ι → ℝ) (hscore : ∀ a, score a ∈ Set.Icc 0 1) :
    ∃ (m : ℝ) (a : ℕ → admissible ι), (∀ z, m ≤ score z) ∧
      (∀ n, score (a n) ≤ m + BKLMVariationalApprox.tol n) ∧
      Tendsto (score ∘ a) atTop (𝓝 m) := by
  let : Nonempty (admissible ι) :=
    ⟨⟨fun _ _ => 0, BKLMFeatureSelection.admissible_const ι 0 (by norm_num)⟩⟩
  have hb : BddBelow (Set.range score) :=
    ⟨0,by rintro _ ⟨a,rfl⟩; exact (hscore a).1⟩
  obtain ⟨a,ha⟩ := BKLMVariationalApprox.exists_countable_label_selection score hb
  let m := sInf (Set.range score)
  have hlow (z : admissible ι) : m ≤ score z := csInf_le hb ⟨z,rfl⟩
  have hhigh (n : ℕ) : score (a n) ≤ m + BKLMVariationalApprox.tol n := (ha n).2.le
  refine ⟨m,a,hlow,hhigh,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (f := score ∘ a)
    tendsto_const_nhds _ (fun n => hlow (a n)) hhigh
  simpa only [add_zero] using tendsto_const_nhds.add BKLMVariationalApprox.tendsto_tol

#print axioms exists_score
#print axioms select_score
end BKLMActualOptimizer
