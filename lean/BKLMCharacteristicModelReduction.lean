module

public import BKLMCharacteristicObservable

@[expose] public section


open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace BKLMCharacteristicModelReduction
open BKLMSelectedCompactLaw BKLMActualFeatureClass BKLMSeedScore BKLMCompactCharacteristic
open BKLMCharacteristicObservable BKLMFeatureLimitL2

local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩
local instance : MeasurableSpace FullRow := borel _
local instance : BorelSpace FullRow := ⟨rfl⟩
local instance : MeasurableSpace FullJoint := borel _
local instance : BorelSpace FullJoint := ⟨rfl⟩

def Recurs (η : ProbabilityMeasure FullJoint) : Prop :=
  ∀ g : Lp ℝ 2 (featureMeasure η), (∀ᵐ x ∂featureMeasure η, g x ∈ Set.Icc 0 1) →
    0 < (∫ x, g x ∂featureMeasure η) → 0 < tripleIntegral η (g ∘ featureRow)

def PhaseModelTransfer : Prop :=
  ∀ (U : Ultrafilter ℕ) (_hU : (U : Filter ℕ) ≤ atTop)
    (ι : ℕ → Type) [∀ i, Fintype (ι i)] (f : Samples ι)
    (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (J : Rotation ι)
    (_hJ : ∀ i x, x + J i x + (J i).symm x = 0)
    (F : Feature ι) (η : ProbabilityMeasure FullJoint),
    Tendsto (law F f hf hf' J) (U : Filter ℕ) (𝓝 η) → Recurs η

theorem uniform_recurrence_of_model (hmodel : PhaseModelTransfer)
    (α : ℝ) (hα : 0 < α) :
    ∃ β > 0, ∀ (ι : Type) [Fintype ι]
      (J : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
      (_hJ : ∀ x, x+J x+J.symm x=0)
      (f : EuclideanSpace ℝ ι → ℝ) (_hf : Measurable f),
      (∀ x, f x ∈ Set.Icc 0 1) →
      α ≤ (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) →
      β ≤ (BKLMHilbertSeedResidualWitness.triple J (fun x => (f x : ℂ))).re := by
  classical
  by_contra hn
  push Not at hn
  have counter (n : ℕ) : ∃ (ι : Type) (F : Fintype ι)
      (J : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ),
      (∀ x, x+J x+J.symm x=0) ∧ Measurable f ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧
      α ≤ (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) ∧
      (BKLMHilbertSeedResidualWitness.triple J (fun x => (f x : ℂ))).re < BKLMVariationalApprox.tol n := by
    obtain ⟨ι,F,J,hJ,f,hf,hf',hm,ht⟩ := hn (BKLMVariationalApprox.tol n) (by
      unfold BKLMVariationalApprox.tol; positivity)
    exact ⟨ι,F,J,f,hJ,hf,hf',hm,ht⟩
  choose ι inst J f hJ hf hf' hm ht using counter
  let : ∀ i, Fintype (ι i) := inst
  obtain ⟨U,hU⟩ := Filter.exists_ultrafilter_le (atTop : Filter ℕ)
  obtain ⟨F,η,g,hη,_,hG,hTc,hMc⟩ := exists_characteristic_observable U f hf hf' J hJ
  have hposMean : 0 < ∫ x, g x ∂featureMeasure η :=
    hα.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hMc (Filter.Eventually.of_forall hm))
  have hpos := (hmodel U hU ι f hf hf' J hJ F η hη) g hG hposMean
  have hlim : tripleIntegral η (g ∘ featureRow) ≤ 0 := le_of_tendsto_of_tendsto hTc
    (BKLMVariationalApprox.tendsto_tol.mono_left hU) (Filter.Eventually.of_forall fun n => (ht n).le)
  exact (not_lt_of_ge hlim hpos)

#print axioms uniform_recurrence_of_model
end BKLMCharacteristicModelReduction
