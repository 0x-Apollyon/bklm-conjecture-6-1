module

public import BKLMCanonicalRecurrenceSplice
public import BKLMWeakScalarSplice

@[expose] public section


open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal
noncomputable section
namespace BKLMScalarCanonicalInterface
open BKLMCanonicalRecurrenceSplice BKLMCanonicalCountableRecurrence BKLMCanonicalCountableRegroup
open BKLMCanonicalObservationLaw BKLMCanonicalBlockArray BKLMCanonicalPhaseSplice
open BKLMCanonicalSingleWick BKLMActualGramModel BKLMCompactPhases BKLMThreePhaseLimit BKLMTripleLpContinuity

variable {ω : ℕ → Type} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
variable (a : ∀ d : ℕ, ℕ → Model U ω (d+1))
variable {B : Type} [AddCommGroup B] [Countable B]
local instance : Countable (Multiplicative B) := inferInstanceAs (Countable B)
local notation "K" => Phase (Multiplicative B)
local notation "H" => Additive K
local instance : MeasurableSpace H := inferInstanceAs (MeasurableSpace K)
local instance : BorelSpace H := inferInstanceAs (BorelSpace K)
local instance : T2Space H := inferInstanceAs (T2Space K)
local instance : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology K)
local instance : PseudoMetrizableSpace H := inferInstanceAs (PseudoMetrizableSpace K)

local instance addHaar (m : Measure K) [m.IsHaarMeasure] :
    Measure.IsAddHaarMeasure (G := H) m where
  toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts m)
  toIsOpenPosMeasure := inferInstanceAs (Measure.IsOpenPosMeasure m)
  map_add_left_eq_self g := map_mul_left_eq_self m g.toMul

abbrev LatentJoint := (K × K × K) × (Index → ℂ)
abbrev LatentRow := K × (RawLabel → ℂ)

def factored (V : B →+ B) (m : Measure K) : Measure (LatentJoint (B := B)) :=
  (((m.prod m).prod ((Measure.infinitePi (fun _ : BKLMCanonicalObservationLaw.S =>
      gaussianReal 0 1)).map (latent U T a))).map (readTriple V))

def marginal (m : Measure K) : Measure (LatentRow (B := B)) :=
  (Measure.infinitePi (@nu H _ m)).map (sameRow U T a)

theorem preserve_extract (V : B →+ B) (m : Measure K)
    [IsProbabilityMeasure m] [m.IsHaarMeasure] (j : Fin 3) :
    MeasurePreserving (extractRow (B := B) j) (factored U T a V m) (marginal U T a m) := by
  let R := BKLMCanonicalCountableRecurrence.read (shiftEnd V) degreeAt
  let m' : Measure H := m
  let hpM : IsProbabilityMeasure m' := ‹IsProbabilityMeasure m›
  let hcM : Measure.IsAddHaarMeasure m' := addHaar m
  let h (i : ℕ) := read_preserving m' (shiftEnd V) (continuous_shiftEnd V) degreeAt i j
  have hp : MeasurePreserving (BKLMHeadMartingale.roles R j)
      (Measure.infinitePi (@μ H _ m')) (Measure.infinitePi (@nu H _ m)) := by
    refine ⟨measurable_pi_lambda _ fun i => (h i).measurable.comp (measurable_pi_apply i),?_⟩
    change (Measure.infinitePi (@μ H _ m')).map (fun z i => R i j (z i)) = _
    rw [Measure.infinitePi_map_pi _ (fun i => (h i).measurable)]
    congr 1
    funext i
    exact (h i).map_eq
  refine ⟨extractRow_measurable j,?_⟩
  rw [factored,factored_joint_eq U T a V m,Measure.map_map (extractRow_measurable j)
    (canonicalJoint_measurable U T a V)]
  rw [show extractRow j ∘ canonicalJoint U T a V = sameRow U T a ∘ BKLMHeadMartingale.roles R j from
    funext (extract_same U T a V j)]
  change (Measure.infinitePi (μ m')).map (sameRow U T a ∘ BKLMHeadMartingale.roles R j) =
    (Measure.infinitePi (nu m')).map (sameRow U T a)
  exact (Measure.map_map (sameRow_measurable U T a) hp.measurable).symm.trans
    (congrArg (Measure.map (sameRow U T a)) hp.map_eq)

instance (m : Measure K) [IsProbabilityMeasure m] : IsProbabilityMeasure (marginal U T a m) := by
  constructor
  let m' : Measure H := m
  let hpM : IsProbabilityMeasure m' := ‹IsProbabilityMeasure m›
  change ((Measure.infinitePi (nu m')).map (sameRow U T a)) Set.univ = 1
  have h := Measure.map_apply (μ := Measure.infinitePi (nu m')) (sameRow_measurable U T a)
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set (LatentRow (B := B))))
  simpa only [Set.preimage_univ,measure_univ] using h

theorem positive (V : B →+ B) (m : Measure K)
    [IsProbabilityMeasure m] [m.IsHaarMeasure]
    (g : Lp ℝ 2 (marginal U T a m)) (hg : ∀ᵐ x ∂marginal U T a m, g x ∈ Set.Icc 0 1)
    (hm : 0 < ∫ x, g x ∂marginal U T a m) :
    0 < ∫ p, BKLMTripleLpContinuity.read extractRow g p ∂factored U T a V m := by
  let b : LatentRow (B := B) → ℝ := BKLMVariationalApprox.clip01 ∘ g
  have hb : Measurable b := BKLMVariationalApprox.lipschitz_clip01.continuous.measurable.comp
    (Lp.stronglyMeasurable g).measurable
  have h01 (x : LatentRow (B := B)) : b x ∈ Set.Icc 0 1 := BKLMVariationalApprox.clip01_mem _
  have hbg : b =ᵐ[marginal U T a m] g := hg.mono fun x hx => by
    change BKLMVariationalApprox.clip01 (g x) = g x
    simp [BKLMVariationalApprox.clip01,min_eq_right hx.2,max_eq_right hx.1]
  let m' : Measure H := m
  let hpM : IsProbabilityMeasure m' := ‹IsProbabilityMeasure m›
  have hmean : 0 < ∫ z, b (sameRow U T a z) ∂(Measure.infinitePi (nu m')) := by
    have hEq : (∫ z, b (sameRow U T a z) ∂(Measure.infinitePi (nu m'))) =
        ∫ x, b x ∂marginal U T a m :=
      (integral_map (sameRow_measurable U T a).aemeasurable hb.aestronglyMeasurable).symm
    rw [hEq, integral_congr_ae hbg]
    exact hm
  have hh := factored_observable_recurrence U T a V m b hb (fun x => (h01 x).1) (fun x => (h01 x).2) hmean
  change 0 < ∫ q, ∏ j : Fin 3, b (extractRow j q) ∂factored U T a V m at hh
  convert hh using 1
  apply integral_congr_ae
  filter_upwards [(preserve_extract U T a V m 0).quasiMeasurePreserving.ae_eq hbg,
    (preserve_extract U T a V m 1).quasiMeasurePreserving.ae_eq hbg,
    (preserve_extract U T a V m 2).quasiMeasurePreserving.ae_eq hbg] with q h0 h1 h2
  simp only [Fin.prod_univ_three, Function.comp_apply] at h0 h1 h2 ⊢
  rw [h0,h1,h2]
  rfl

#print axioms preserve_extract
#print axioms positive
end BKLMScalarCanonicalInterface
