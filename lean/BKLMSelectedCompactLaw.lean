module

public import BKLMCompat
public import BKLMActualOptimizer
public import BKLMWickRoleSecondMoment

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMSelectedCompactLaw
open BKLMActualFeatureClass BKLMSeedScore BKLMRolePolynomialPhase BKLMCompactFactorLaw

local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩
abbrev PLabel := ℕ × Bool
abbrev FullRow := Row PLabel ℕ
abbrev FullJoint := Joint PLabel ℕ
local instance : MeasurableSpace FullRow := borel _
local instance : BorelSpace FullRow := ⟨rfl⟩
local instance : MeasurableSpace FullJoint := borel _
local instance : BorelSpace FullJoint := ⟨rfl⟩

variable {I : Type*} {ι : I → Type*} [∀ i, Fintype (ι i)]

def featureRow (x : FullRow) : CompactFeatures :=
  (fun n => (x.2.1 (n,false), x.2.1 (n,true)),x.2.2)

theorem continuous_featureRow : Continuous featureRow := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro n
    exact (((continuous_apply (n,false)).comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_apply (n,true)).comp (continuous_fst.comp continuous_snd)))
  · exact continuous_snd.comp continuous_snd

def row (F : Feature ι) (f : Samples ι) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1)
    (i : I) (x : EuclideanSpace ℝ (ι i)) : FullRow :=
  (⟨f i x,hf' i x⟩,
    (fun j => if j.2 then (readFeatures ι F i x).1 j.1 |>.2
      else (readFeatures ι F i x).1 j.1 |>.1),(readFeatures ι F i x).2)

theorem featureRow_row (F : Feature ι) (f : Samples ι) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1)
    (i : I) (x : EuclideanSpace ℝ (ι i)) :
    featureRow (row F f hf' i x) = readFeatures ι F i x := by
  simp [featureRow,row]

theorem measurable_row (F : Feature ι) (f : Samples ι) (hf : ∀ i, Measurable (f i))
    (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (i : I) : Measurable (row F f hf' i) := by
  have m : Measurable (readFeatures ι F i) := measurable_readFeatures ι F i
  change @Measurable _ FullRow _ (borel _) _
  rw [← (@BorelSpace.measurable_eq FullRow _ Prod.instMeasurableSpace Prod.borelSpace)]
  apply ((hf i).subtype_mk (h := hf' i)).prodMk
  apply Measurable.prodMk _ (measurable_snd.comp m)
  apply Measurable.of_eval
  intro j
  have v := (measurable_pi_apply j.1).comp (measurable_fst.comp m)
  cases h : j.2
  · simpa only [row,h,Bool.false_eq_true,if_false] using (show Measurable (fun c => ((readFeatures ι F i c).1 j.1).1) from measurable_fst.comp v)
  · simpa only [row,h,if_true] using (show Measurable (fun c => ((readFeatures ι F i c).1 j.1).2) from measurable_snd.comp v)

def role {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V ≃ₗᵢ[ℝ] V) (j : Fin 3) : V ≃ₗᵢ[ℝ] V :=
  if j = 0 then LinearIsometryEquiv.refl ℝ V else if j = 1 then J else J.symm

abbrev Seed (i : I) := WithLp 2 (EuclideanSpace ℝ (ι i) × EuclideanSpace ℝ (ι i))

def joint (F : Feature ι) (f : Samples ι) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1)
    (J : Rotation ι) (i : I) (p : Seed (ι := ι) i) : FullJoint :=
  fun j => row F f hf' i (roleMap (role (J i) j) p)

theorem measurable_joint (F : Feature ι) (f : Samples ι) (hf : ∀ i, Measurable (f i))
    (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (J : Rotation ι) (i : I) :
    Measurable (joint F f hf' J i) := by
  change @Measurable _ FullJoint _ (borel _) _
  rw [← (@BorelSpace.measurable_eq FullJoint _ MeasurableSpace.pi Pi.borelSpace)]
  apply Measurable.of_eval
  intro j
  exact (measurable_row F f hf hf' i).comp (roleMap (role (J i) j)).measurable


def gaussianSeed (i : I) : ProbabilityMeasure (Seed (ι := ι) i) :=
  ⟨stdGaussian (Seed (ι := ι) i), inferInstance⟩

def law (F : Feature ι) (f : Samples ι) (hf : ∀ i, Measurable (f i))
    (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (J : Rotation ι) (i : I) :
    ProbabilityMeasure FullJoint :=
  ProbabilityMeasure.map (gaussianSeed (ι := ι) i)
    (measurable_joint F f hf hf' J i).fn

theorem law_marginal (F : Feature ι) (f : Samples ι) (hf : ∀ i, Measurable (f i))
    (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (J : Rotation ι) (i : I) (j : Fin 3) :
    (marginal (law F f hf hf' J i) j : Measure FullRow) =
      (stdGaussian (EuclideanSpace ℝ (ι i))).map (row F f hf' i) := by
  rw [marginal,law,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_apply j).measurable (measurable_joint F f hf hf' J i)]
  change (stdGaussian (Seed (ι := ι) i)).map ((row F f hf' i) ∘ roleMap (role (J i) j)) = _
  rw [← Measure.map_map (measurable_row F f hf hf' i) (roleMap _).measurable,role_map_law]

theorem joint_limit (U : Ultrafilter I) (F : Feature ι) (f : Samples ι)
    (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (J : Rotation ι) :
    ∃ η : ProbabilityMeasure FullJoint,
      Tendsto (law F f hf hf' J) (U : Filter I) (𝓝 η) ∧
      ∀ j k, marginal η j = marginal η k := by
  have h (i : I) (j k : Fin 3) : marginal (law F f hf hf' J i) j =
      marginal (law F f hf hf' J i) k := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [law_marginal,law_marginal]
  obtain ⟨η,hη,hm,_⟩ := exists_joint_limit (A := PLabel) (C := ℕ) U _ h
  exact ⟨η,hη,hm⟩

theorem weak_row_test (U : Ultrafilter I) (F : Feature ι) (f : Samples ι)
    (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (J : Rotation ι)
    (η : ProbabilityMeasure FullJoint)
    (hη : Tendsto (law F f hf hf' J) (U : Filter I) (𝓝 η))
    (r : FullRow → ℝ) (hr : Continuous r) (j : Fin 3) :
    Tendsto (fun i => ∫ x, r (row F f hf' i x) ∂stdGaussian (EuclideanSpace ℝ (ι i)))
      (U : Filter I) (𝓝 (∫ x, r x ∂(marginal η j : Measure FullRow))) := by
  let test : BoundedContinuousFunction FullRow ℝ := BoundedContinuousFunction.mkOfCompact ⟨r,hr⟩
  have hm : Tendsto (fun i => marginal (law F f hf hf' J i) j) (U : Filter I)
      (𝓝 (marginal η j)) :=
    ((ProbabilityMeasure.continuous_map (continuous_apply j)).tendsto η).comp hη
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm test
  apply ht.congr
  intro i
  change (∫ x, r x ∂(marginal (law F f hf hf' J i) j : Measure FullRow)) = _
  rw [law_marginal, integral_map (measurable_row F f hf hf' i).aemeasurable
    hr.measurable.aestronglyMeasurable]

theorem weak_joint_test (U : Ultrafilter I) (F : Feature ι) (f : Samples ι)
    (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (J : Rotation ι)
    (η : ProbabilityMeasure FullJoint)
    (hη : Tendsto (law F f hf hf' J) (U : Filter I) (𝓝 η))
    (r : FullJoint → ℝ) (hr : Continuous r) :
    Tendsto (fun i => ∫ p, r (joint F f hf' J i p) ∂stdGaussian (Seed (ι := ι) i))
      (U : Filter I) (𝓝 (∫ x, r x ∂(η : Measure FullJoint))) := by
  let test : BoundedContinuousFunction FullJoint ℝ := BoundedContinuousFunction.mkOfCompact ⟨r,hr⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hη test
  apply ht.congr
  intro i
  change (∫ x, r x ∂(law F f hf hf' J i : Measure FullJoint)) = _
  rw [law, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_joint F f hf hf' J i).aemeasurable hr.measurable.aestronglyMeasurable]
  rfl
#print axioms joint_limit
#print axioms weak_row_test
#print axioms weak_joint_test
end BKLMSelectedCompactLaw
