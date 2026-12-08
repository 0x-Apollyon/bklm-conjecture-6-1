module

public import BKLMTripleLpContinuity

@[expose] public section


open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace BKLMCharacteristicObservable
open BKLMFeatureLimitL2 BKLMTripleLpContinuity BKLMSeedScore BKLMActualFeatureClass
open BKLMCompactCharacteristic BKLMSelectedCompactLaw BKLMCompactFactorLaw

local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩
local instance : MeasurableSpace FullRow := borel _
local instance : BorelSpace FullRow := ⟨rfl⟩
local instance : MeasurableSpace FullJoint := borel _
local instance : BorelSpace FullJoint := ⟨rfl⟩

def pi (j : Fin 3) (x : FullJoint) : CompactFeatures := featureRow (x j)

theorem preserving_pi (η : ProbabilityMeasure FullJoint)
    (hm : ∀ j k, marginal η j = marginal η k) (j : Fin 3) :
    MeasurePreserving (pi j) (η : Measure FullJoint) (featureMeasure η) := by
  have hj : Continuous (fun x : FullJoint => x j) := continuous_apply j
  have h : MeasurePreserving (fun x : FullJoint => x j)
      (η : Measure FullJoint) (marginal η 0 : Measure FullRow) := by
    refine ⟨hj.measurable, ?_⟩
    rw [← hm j 0, marginal, ProbabilityMeasure.toMeasure_map]
  exact (preserving_featureRow η).comp h

theorem triple_tendsto (η : ProbabilityMeasure FullJoint)
    (hm : ∀ j k, marginal η j = marginal η k)
    (r : ℕ → CompactFeatures → ℝ) (hr : ∀ n, Continuous (r n))
    (hr' : ∀ n v, r n v ∈ Set.Icc 0 1)
    (g : Lp ℝ 2 (featureMeasure η))
    (hG : ∀ᵐ x ∂featureMeasure η, g x ∈ Set.Icc 0 1)
    (hconv : Tendsto (fun n => (boundedLp (featureMeasure η) (r n) (hr n).measurable
      (hr' n)).toLp (r n)) atTop (𝓝 g)) :
    Tendsto (fun n => tripleIntegral η (r n ∘ featureRow)) atTop
      (𝓝 (tripleIntegral η (g ∘ featureRow))) := by
  let μ := featureMeasure η
  let ν : Measure FullJoint := η
  let a : ℕ → Lp ℝ 2 μ := fun n => (boundedLp μ (r n) (hr n).measurable (hr' n)).toLp (r n)
  have hA (n : ℕ) : a n =ᵐ[μ] r n := MemLp.coeFn_toLp _
  have he (n : ℕ) : tripleIntegral η (r n ∘ featureRow) = ∫ x, read pi (a n) x ∂ν := by
    apply integral_congr_ae
    filter_upwards [(preserving_pi η hm 0).quasiMeasurePreserving.ae_eq (hA n),
      (preserving_pi η hm 1).quasiMeasurePreserving.ae_eq (hA n),
      (preserving_pi η hm 2).quasiMeasurePreserving.ae_eq (hA n)] with x e0 e1 e2
    change r n (pi 0 x)*r n (pi 1 x)*r n (pi 2 x) =
      a n (pi 0 x)*a n (pi 1 x)*a n (pi 2 x)
    rw [show a n (pi 0 x) = _ from e0, show a n (pi 1 x) = _ from e1, show a n (pi 2 x) = _ from e2]
    rfl
  have hN : Tendsto (fun n => ‖a n-g‖) atTop (𝓝 0) := by simpa using (hconv.sub (tendsto_const_nhds (x := g))).norm
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hN.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n hn
  rw [Real.dist_eq,he n]
  change |(∫ x, read pi (a n) x ∂ν) - (∫ x, read pi g x ∂ν)| < ε
  have hb := triple_control pi (preserving_pi η hm) (a n) g
    ((hA n).mono fun x hx => hx ▸ hr' n x) hG
  exact hb.trans_lt (by linarith)

variable {I : Type*} {ι : I → Type*} [∀ i, Fintype (ι i)]

/-- An actual countable feature-only observable preserves the same-set triple
and marginal density. The remaining conjecture step identifies its feature law
with a readout of the separate canonical Gaussian-Haar recurrence model. -/
theorem exists_characteristic_observable (U : Ultrafilter I) (f : Samples ι)
    (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (J : Rotation ι)
    (hJ : ∀ i x, x + J i x + (J i).symm x = 0) :
    ∃ (F : Feature ι) (η : ProbabilityMeasure FullJoint) (g : Lp ℝ 2 (featureMeasure η)),
      Tendsto (law F f hf hf' J) (U : Filter I) (𝓝 η) ∧
      (∀ j k, marginal η j = marginal η k) ∧
      (∀ᵐ x ∂featureMeasure η, g x ∈ Set.Icc 0 1) ∧
      Tendsto (realTriple ι J f) (U : Filter I) (𝓝 (tripleIntegral η (g ∘ featureRow))) ∧
      Tendsto (fun i => ∫ x, f i x ∂stdGaussian (EuclideanSpace ℝ (ι i)))
        (U : Filter I) (𝓝 (∫ x, g x ∂featureMeasure η)) := by
  obtain ⟨F,η,r,m,hη,hm,hr,hr',hhigh,hlow,htr⟩ := select_characteristic U f hf hf' J hJ
  obtain ⟨g,hg,hG,hMean⟩ := optimizer η m r hr hr' hhigh hlow
  have hlim := triple_tendsto η hm r hr hr' g hG hg
  refine ⟨F,η,g,hη,hm,hG,?_,?_⟩
  · rw [← htr _ hlim]
    exact weak_triple U F f hf hf' J η hη density continuous_density f (fun _ _ => rfl)
  · rw [hMean]
    exact weak_row_test U F f hf hf' J η hη density continuous_density 0

#print axioms exists_characteristic_observable
end BKLMCharacteristicObservable
