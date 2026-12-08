module

public import BKLMSelectedCompactLaw

@[expose] public section


open MeasureTheory Filter ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMCompactCharacteristic
open BKLMSelectedCompactLaw BKLMActualFeatureClass BKLMSeedScore BKLMFiniteSeedUpdate
open BKLMHilbertSeedResidualWitness BKLMActualOptimizer BKLMCompactFactorLaw
open BKLMRolePolynomialPhase
local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩
local instance : MeasurableSpace FullRow := borel _
local instance : BorelSpace FullRow := ⟨rfl⟩
local instance : MeasurableSpace FullJoint := borel _
local instance : BorelSpace FullJoint := ⟨rfl⟩

variable {I : Type*} {ι : I → Type*} [∀ i, Fintype (ι i)]

def density (x : FullRow) : ℝ := x.1

theorem continuous_density : Continuous density := continuous_subtype_val.comp continuous_fst

def tripleTest (r : FullRow → ℝ) (x : FullJoint) : ℝ := r (x 0) * r (x 1) * r (x 2)

theorem continuous_tripleTest {r : FullRow → ℝ} (hr : Continuous r) :
    Continuous (tripleTest r) :=
  ((hr.comp (continuous_apply 0)).mul (hr.comp (continuous_apply 1))).mul
    (hr.comp (continuous_apply 2))

def tripleIntegral (η : ProbabilityMeasure FullJoint) (r : FullRow → ℝ) : ℝ :=
  ∫ x, tripleTest r x ∂(η : Measure FullJoint)

theorem realTriple_as_integral (J : Rotation ι) (a : Samples ι) (i : I) :
    realTriple ι J a i = ∫ p : Seed (ι := ι) i,
      a i (roleMap (role (J i) 0) p) * a i (roleMap (role (J i) 1) p) *
        a i (roleMap (role (J i) 2) p) ∂stdGaussian (Seed (ι := ι) i) := by
  unfold realTriple triple
  have h0 : role (J i) 0 = LinearIsometryEquiv.refl ℝ _ := by simp [role]
  have h1 : role (J i) 1 = J i := by simp [role]
  have h2 : role (J i) 2 = (J i).symm := by
    have k0 : (2 : Fin 3) ≠ 0 := by decide
    have k1 : (2 : Fin 3) ≠ 1 := by decide
    simp [role,k0,k1]
  rw [h0,h1,h2]
  simp_rw [← Complex.ofReal_mul,integral_complex_ofReal]
  exact Complex.ofReal_re _

theorem weak_triple (U : Ultrafilter I) (F : Feature ι) (f : Samples ι)
    (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (J : Rotation ι)
    (η : ProbabilityMeasure FullJoint)
    (hη : Tendsto (law F f hf hf' J) (U : Filter I) (𝓝 η))
    (r : FullRow → ℝ) (hr : Continuous r) (a : Samples ι)
    (ha : ∀ i x, a i x = r (row F f hf' i x)) :
    Tendsto (realTriple ι J a) (U : Filter I) (𝓝 (tripleIntegral η r)) := by
  apply (weak_joint_test U F f hf hf' J η hη (tripleTest r) (continuous_tripleTest hr)).congr
  intro i
  rw [realTriple_as_integral J a i]
  simp only [tripleTest,joint,ha]

theorem weak_loss (U : Ultrafilter I) (F : Feature ι) (f : Samples ι)
    (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (J : Rotation ι)
    (η : ProbabilityMeasure FullJoint)
    (hη : Tendsto (law F f hf hf' J) (U : Filter I) (𝓝 η))
    (r : FullRow → ℝ) (hr : Continuous r) (a : Samples ι)
    (ha : ∀ i x, a i x = r (row F f hf' i x)) :
    Tendsto (fun i => loss (f i) (a i)) (U : Filter I)
      (𝓝 (∫ x, (density x - r x)^2 ∂(marginal η 0 : Measure FullRow))) := by
  apply (weak_row_test U F f hf hf' J η hη (fun x => (density x-r x)^2)
    ((continuous_density.sub hr).pow 2) 0).congr
  intro i
  simp only [loss,ha]
  rfl

/-- Near minimizers are chosen globally before the compact law is constructed.
Every limit of their triple counts must equal the original triple count.
No compact law containing any later inverse witness is used. -/
theorem select_characteristic (U : Ultrafilter I) (f : Samples ι)
    (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1) (J : Rotation ι)
    (hJ : ∀ i x, x + J i x + (J i).symm x = 0) :
    ∃ (F : Feature ι) (η : ProbabilityMeasure FullJoint)
      (r : ℕ → CompactFeatures → ℝ) (m : ℝ),
      Tendsto (law F f hf hf' J) (U : Filter I) (𝓝 η) ∧
      (∀ j k, marginal η j = marginal η k) ∧
      (∀ n, Continuous (r n)) ∧ (∀ n v, r n v ∈ Set.Icc 0 1) ∧
      (∀ n, (∫ x, (density x-r n (featureRow x))^2 ∂(marginal η 0 : Measure FullRow))
        ≤ m + BKLMVariationalApprox.tol n) ∧
      (∀ q : CompactFeatures → ℝ, Continuous q → (∀ v, q v ∈ Set.Icc 0 1) →
        m ≤ ∫ x, (density x-q (featureRow x))^2 ∂(marginal η 0 : Measure FullRow)) ∧
      ∀ L : ℝ, Tendsto (fun n => tripleIntegral η (r n ∘ featureRow)) atTop (𝓝 L) →
        tripleIntegral η density = L := by
  obtain ⟨score,hscore,hlim⟩ := exists_score U f hf hf'
  obtain ⟨m,a,hlow,hhigh,hnear⟩ := select_score score hscore
  obtain ⟨F,r,hr,hr',he⟩ := BKLMFeatureSelection.common_features ι (fun n => (a n).1)
    (fun n => (a n).2)
  obtain ⟨η,hη,hm⟩ := joint_limit U F f hf hf' J
  have ha (n : ℕ) (i : I) (x : EuclideanSpace ℝ (ι i)) :
      (a n).1 i x = (r n ∘ featureRow) (row F f hf' i x) := by
    rw [Function.comp_apply,featureRow_row]
    exact he n i x
  refine ⟨F,η,r,m,hη,hm,hr,hr',?_,?_,?_⟩
  · intro n
    have h := weak_loss U F f hf hf' J η hη _ ((hr n).comp continuous_featureRow) (a n).1 (ha n)
    have hs := tendsto_nhds_unique h (hlim (a n))
    exact hs.le.trans (hhigh n)
  · intro q hq hq'
    let z : admissible ι := ⟨fun i x => q (readFeatures ι F i x),⟨F,q,hq,hq',fun _ _ => rfl⟩⟩
    have hz (i : I) (x : EuclideanSpace ℝ (ι i)) :
        z.1 i x = (q ∘ featureRow) (row F f hf' i x) := by
      rw [Function.comp_apply,featureRow_row]
    have h := weak_loss U F f hf hf' J η hη _ (hq.comp continuous_featureRow) z.1 hz
    exact (hlow z).trans (tendsto_nhds_unique (hlim z) h).le
  · intro L hL
    apply actual_triple_agrees J hJ f hf hf' (measurable_and_range ι)
      (closed_update ι) score m _ L a hlow hlim hnear
    · exact weak_triple U F f hf hf' J η hη density continuous_density f (fun _ _ => rfl)
    · intro n
      exact weak_triple U F f hf hf' J η hη _ ((hr n).comp continuous_featureRow) (a n).1 (ha n)
    · exact hL

#print axioms weak_triple
#print axioms weak_loss
#print axioms select_characteristic
end BKLMCompactCharacteristic
