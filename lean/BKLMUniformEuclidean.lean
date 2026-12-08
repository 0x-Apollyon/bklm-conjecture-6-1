module

public import BKLMSameSetScalarAssembly

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace BKLMUniformEuclidean
open BKLMSeedScore BKLMSameSetScalarAssembly BKLMHilbertSeedResidualWitness

theorem uniform_recurrence (α : ℝ) (hα : 0 < α) :
    ∃ β > 0, ∀ (ι : Type) [Fintype ι]
      (J : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
      (_hJ : ∀ x, x+J x+J.symm x=0)
      (f : EuclideanSpace ℝ ι → ℝ) (_hf : Measurable f),
      (∀ x, f x ∈ Set.Icc 0 1) →
      α ≤ (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) →
      β ≤ (triple J (fun x => (f x : ℂ))).re := by
  classical
  by_contra hn
  push Not at hn
  have counter (n : ℕ) : ∃ (ι : Type) (F : Fintype ι)
      (J : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ),
      (∀ x, x+J x+J.symm x=0) ∧ Measurable f ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧
      α ≤ (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) ∧
      (triple J (fun x => (f x : ℂ))).re < BKLMVariationalApprox.tol n := by
    obtain ⟨ι,F,J,hJ,f,hf,hf',hm,ht⟩ := hn (BKLMVariationalApprox.tol n) (by
      unfold BKLMVariationalApprox.tol; positivity)
    exact ⟨ι,F,J,f,hJ,hf,hf',hm,ht⟩
  choose ι inst J f hJ hf hf' hm ht using counter
  let : ∀ i, Fintype (ι i) := inst
  let : ∀ i, DecidableEq (ι i) := fun _ => Classical.decEq _
  obtain ⟨U,hU⟩ := Filter.exists_ultrafilter_le (atTop : Filter ℕ)
  obtain ⟨t,htpos,hTc⟩ := clips_toLatent U hU f hf hf' J hJ α hα (Eventually.of_forall hm)
  have hlim : t ≤ 0 := le_of_tendsto_of_tendsto hTc
    (BKLMVariationalApprox.tendsto_tol.mono_left hU) (Eventually.of_forall fun n => (ht n).le)
  exact (not_lt_of_ge hlim htpos)

#print axioms uniform_recurrence
end BKLMUniformEuclidean
