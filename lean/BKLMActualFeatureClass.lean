module

public import BKLMSeedScore
public import BKLMCompactFactorLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMActualFeatureClass
open BKLMModulatedHermiteDerivative BKLMFiniteSeedUpdate BKLMClippedLoss BKLMSeedScore

local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩
abbrev CompactFeatures := (ℕ → EReal × EReal) × (ℕ → Circle)
variable {I : Type*} (ι : I → Type*) [∀ i, Fintype (ι i)]

structure Feature where
  polynomial : ℕ → ∀ i, MvPolynomial (ι i) ℂ
  phaseVector : ℕ → ∀ i, ι i → ℝ
  degree : ℕ → ℕ
  degree_bound : ∀ n i, degreeWitness (degree n) (polynomial n i)
  energy_bound : ∀ n, ∃ B : ℝ, ∀ i, energy (polynomial n i) ≤ B

def phasePoint {α : Type*} [Fintype α] (ξ : α → ℝ) (x : EuclideanSpace ℝ α) : Circle :=
  ⟨phase ξ x, by simpa [Submonoid.unitSphere,Metric.mem_sphere,dist_zero_right] using phase_norm ξ x⟩

theorem continuous_phasePoint {α : Type*} [Fintype α] (ξ : α → ℝ) :
    Continuous (phasePoint ξ) := (continuous_phase ξ).subtype_mk _

def readFeatures (F : Feature ι) (i : I) (x : EuclideanSpace ℝ (ι i)) : CompactFeatures :=
  (fun n => ((polynomialValue (F.polynomial n i) x).re, (polynomialValue (F.polynomial n i) x).im),
    fun n => phasePoint (F.phaseVector n i) x)

theorem measurable_readFeatures (F : Feature ι) (i : I) : Measurable (readFeatures ι F i) := by
  have hp (n : ℕ) : Measurable (polynomialValue (F.polynomial n i)) :=
    (BKLMWeightedMidpointApprox.measurable_eval _).comp
      (MeasurableEquiv.toLp 2 (ι i → ℝ)).symm.measurable
  exact (measurable_pi_lambda _ fun n =>
    ((continuous_coe_real_ereal.comp Complex.continuous_re).measurable.comp (hp n)).prodMk
      ((continuous_coe_real_ereal.comp Complex.continuous_im).measurable.comp (hp n))).prodMk
      (measurable_pi_lambda _ fun n => (continuous_phasePoint _).measurable)

def admissible : Set (Samples ι) :=
  {a | ∃ (F : Feature ι) (r : CompactFeatures → ℝ), Continuous r ∧
    (∀ v, r v ∈ Set.Icc 0 1) ∧ ∀ i x, a i x = r (readFeatures ι F i x)}

theorem measurable_and_range (a : Samples ι) (ha : a ∈ admissible ι) :
    (∀ i, Measurable (a i)) ∧ (∀ i x, a i x ∈ Set.Icc 0 1) := by
  obtain ⟨F,r,hr,hr',he⟩ := ha
  constructor
  · intro i
    rw [funext (he i)]
    exact hr.measurable.comp (measurable_readFeatures ι F i)
  · intro i x
    rw [he]
    exact hr' _

def cons {U : Type*} (a : U) (f : ℕ → U) : ℕ → U
  | 0 => a
  | n + 1 => f n

def prepend (F : Feature ι) (D : ℕ) (ξ : ∀ i, ι i → ℝ)
    (p : ∀ i, MvPolynomial (ι i) ℂ) (hp : ∀ i, degreeWitness D (p i) ∧ energy (p i) ≤ 1) :
    Feature ι where
  polynomial := cons p F.polynomial
  phaseVector := cons ξ F.phaseVector
  degree := cons D F.degree
  degree_bound n i := by cases n with
    | zero => exact (hp i).1
    | succ n => exact F.degree_bound n i
  energy_bound n := by cases n with
    | zero => exact ⟨1,fun i => (hp i).2⟩
    | succ n => exact F.energy_bound n

def tail (v : CompactFeatures) : CompactFeatures :=
  (fun n => v.1 (n+1), fun n => v.2 (n+1))

theorem continuous_tail : Continuous tail :=
  (continuous_pi fun n => (continuous_apply (n+1)).comp continuous_fst).prodMk
    (continuous_pi fun n => (continuous_apply (n+1)).comp continuous_snd)

def extendRead (R b : ℝ) (r : CompactFeatures → ℝ) (v : CompactFeatures) : ℝ :=
  BKLMVariationalApprox.clip01 (r (tail v) + (b/2) *
    read R (v.2 0 : ℂ) (v.1 0).1 (v.1 0).2)

theorem continuous_extendRead {R b : ℝ} {r : CompactFeatures → ℝ}
    (hR : 0 < R) (hr : Continuous r) : Continuous (extendRead R b r) := by
  apply BKLMVariationalApprox.lipschitz_clip01.continuous.comp
  apply (hr.comp continuous_tail).add
  apply continuous_const.mul
  exact (continuous_read hR.le).comp
    ((continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)).prodMk
      ((continuous_apply 0).comp continuous_fst))

theorem closed_update (a : Samples ι) (ha : a ∈ admissible ι)
    (R b : ℝ) (hR : 0 < R) (D : ℕ)
    (ξ : ∀ i, ι i → ℝ) (p : ∀ i, MvPolynomial (ι i) ℂ)
    (hp : ∀ i, degreeWitness D (p i) ∧ energy (p i) ≤ 1) :
    (fun i => update R b (ξ i) (p i) (a i)) ∈ admissible ι := by
  obtain ⟨F,r,hr,_,he⟩ := ha
  refine ⟨prepend ι F D ξ p hp,extendRead R b r,continuous_extendRead hR hr,
    fun v => BKLMVariationalApprox.clip01_mem _,?_⟩
  intro i x
  simp only [update,he i x]
  rfl

#print axioms measurable_and_range
#print axioms closed_update
end BKLMActualFeatureClass
