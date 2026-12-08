module

public import BKLMCanonicalSingleWick
public import BKLMCanonicalPhaseSplice

@[expose] public section


open MeasureTheory ProbabilityTheory TopologicalSpace
noncomputable section
namespace BKLMCanonicalRecurrenceSplice
open BKLMCompactPhases BKLMPhasePair BKLMThreePhaseLimit BKLMCanonicalObservationLaw
open BKLMCanonicalSingleWick BKLMCanonicalCountableRegroup BKLMCanonicalCountableRecurrence
open BKLMCanonicalPaddedMarginal
open BKLMCanonicalBlockArray BKLMActualGramModel

variable {B : Type} [AddCommGroup B] [Countable B]
local instance : Countable (Multiplicative B) := inferInstanceAs (Countable B)
local notation "K" => Phase (Multiplicative B)
local notation "H" => Additive K
local instance : MeasurableSpace H := inferInstanceAs (MeasurableSpace K)
local instance : BorelSpace H := inferInstanceAs (BorelSpace K)
local instance : T2Space H := inferInstanceAs (T2Space K)
local instance : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology K)
local instance : PseudoMetrizableSpace H := inferInstanceAs (PseudoMetrizableSpace K)

local instance addHaar (ν : Measure K) [ν.IsHaarMeasure] :
    Measure.IsAddHaarMeasure (G := H) ν where
  toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts ν)
  toIsOpenPosMeasure := inferInstanceAs (Measure.IsOpenPosMeasure ν)
  map_add_left_eq_self g := map_mul_left_eq_self ν g.toMul

def shiftEnd (V : B →+ B) : H →+ H where
  toFun x := Additive.ofMul (precomp (-(V.comp V)).toMultiplicative x.toMul)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Countable B] in
theorem continuous_shiftEnd (V : B →+ B) : Continuous (shiftEnd V : H → H) :=
  continuous_precomp _

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
variable (a : ∀ d : ℕ, ℕ → Model U ω (d+1))

def canonicalJoint (V : B →+ B) (z : (n : ℕ) → Z H n) : (K × K × K) × (Index → ℂ) :=
  let r := BKLMHeadMartingale.roles (read (shiftEnd V) degreeAt)
  ((r 0 z 0, r 1 z 0, r 2 z 0), fun j => wickRead U T a j.grade j.block j.slot (r j.role z))

theorem canonicalJoint_measurable (V : B →+ B) : Measurable (canonicalJoint U T a V) := by
  let r := BKLMHeadMartingale.roles (read (shiftEnd V) degreeAt)
  have hr (j : Fin 3) : Measurable (r j) := by
    refine measurable_pi_lambda _ fun n => ?_
    cases n with
    | zero =>
      apply Measurable.comp _ (measurable_pi_apply 0)
      change Measurable (PhaseRead (shiftEnd V) j)
      fin_cases j
      · exact measurable_fst.add measurable_const
      · exact measurable_fst.add measurable_snd
      · exact measurable_fst.add ((continuous_shiftEnd V).measurable.comp measurable_snd)
    | succ n =>
      apply Measurable.comp _ (measurable_pi_apply (n+1))
      change Measurable (unmaskedRole (degreeAt n) j)
      unfold unmaskedRole
      fun_prop
  refine (((measurable_pi_apply 0).comp (hr 0)).prodMk
    (((measurable_pi_apply 0).comp (hr 1)).prodMk ((measurable_pi_apply 0).comp (hr 2)))).prodMk ?_
  exact measurable_pi_lambda _ fun j => (measurable_wickRead U T a j.grade j.block j.slot).complex_ofReal.comp (hr j.role)

omit [Countable B] in
theorem canonicalJoint_eq (V : B →+ B) (p : (K × K) × (BKLMCanonicalObservationLaw.S → ℝ)) :
    canonicalJoint U T a V ((@regroup H) p) =
      readTriple V (p.1, latent U T a p.2) := by
  apply Prod.ext
  · refine Prod.ext ?_ (Prod.ext rfl rfl)
    change p.1.1 * 1 = p.1.1
    exact mul_one _
  · funext j
    exact wick_read_eq (shiftEnd V) U T a p j

theorem factored_joint_eq (V : B →+ B) (ν : Measure K)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] :
    ((ν.prod ν).prod ((Measure.infinitePi (fun _ : BKLMCanonicalObservationLaw.S =>
      gaussianReal 0 1)).map (latent U T a))).map (readTriple V) =
      (Measure.infinitePi (@μ H _ ν)).map (canonicalJoint U T a V) := by
  have hlat := (continuous_latent U T a).measurable
  have hr : Measurable ((@regroup H)) := measurable_consSeed.comp (by
    apply measurable_fst.prodMk
    unfold grouped
    fun_prop)
  let νa : Measure H := ν
  have hp : IsProbabilityMeasure νa := inferInstanceAs (IsProbabilityMeasure ν)
  let γ := Measure.infinitePi (fun _ : BKLMCanonicalObservationLaw.S => gaussianReal 0 1)
  have hη := regroup_law νa
  have hleft :
      ((ν.prod ν).prod (γ.map (latent U T a))).map (readTriple V) =
        ((ν.prod ν).prod γ).map (readTriple V ∘ Prod.map id (latent U T a)) := by
    have h := Measure.map_prod_map (ν.prod ν) γ measurable_id hlat
    rw [Measure.map_id] at h
    rw [h, Measure.map_map (continuous_readTriple V).measurable (measurable_id.prodMap hlat)]
  rw [hleft]
  calc
    _ = ((νa.prod νa).prod γ).map (canonicalJoint U T a V ∘ (@regroup H)) := by
      congr 1
      funext p
      exact (canonicalJoint_eq U T a V p).symm
    _ = (((νa.prod νa).prod γ).map (@regroup H)).map (canonicalJoint U T a V) :=
      (Measure.map_map (canonicalJoint_measurable U T a V) hr).symm
    _ = _ := congrArg (Measure.map (canonicalJoint U T a V)) hη

abbrev RawLabel := (ℕ × ℕ) × Fin 3

def sameRow (z : ∀ n, D H n) : K × (RawLabel → ℂ) :=
  (z 0, fun i => wickRead U T a i.1.1 i.1.2 i.2 z)

def extractRow (r : Fin 3) (q : (K × K × K) × (Index → ℂ)) :
    K × (RawLabel → ℂ) :=
  ((![q.1.1,q.1.2.1,q.1.2.2] : Fin 3 → K) r,
    fun i => q.2 ⟨i.1.1,i.1.2,i.2,r⟩)

omit [Countable B] in
theorem sameRow_measurable : Measurable (sameRow (B := B) U T a) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun i =>
    (measurable_wickRead U T a i.1.1 i.1.2 i.2).complex_ofReal)

omit [Countable B] in
theorem extractRow_measurable (r : Fin 3) : Measurable (extractRow (B := B) r) := by
  refine Measurable.prodMk ?_ (measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).comp measurable_snd)
  fin_cases r
  · exact measurable_fst.fst
  · exact measurable_fst.snd.fst
  · exact measurable_fst.snd.snd

omit [Countable B] in
theorem extract_same (V : B →+ B) (r : Fin 3) (z : (n : ℕ) → Z H n) :
    extractRow r (canonicalJoint U T a V z) =
      sameRow U T a (BKLMHeadMartingale.roles (read (shiftEnd V) degreeAt) r z) := by
  apply Prod.ext
  · fin_cases r <;> rfl
  · rfl

/-- The actual PhaseSplice joint law has positive triple expectation for
every identical measurable row observable of positive canonical marginal mean. -/
theorem factored_observable_recurrence (V : B →+ B) (ν : Measure K)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (g : K × (RawLabel → ℂ) → ℝ) (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1)
    (hpos : 0 < ∫ z, g (sameRow U T a z) ∂(Measure.infinitePi (@nu H _ ν))) :
    0 < ∫ q, ∏ j : Fin 3, g (extractRow j q) ∂
      (((ν.prod ν).prod ((Measure.infinitePi (fun _ : BKLMCanonicalObservationLaw.S =>
        gaussianReal 0 1)).map (latent U T a))).map (readTriple V)) := by
  let νa : Measure H := ν
  have hp : IsProbabilityMeasure νa := ‹IsProbabilityMeasure ν›
  have hha : Measure.IsAddHaarMeasure νa := addHaar ν
  have H₁ := BKLMCanonicalObservable.observable_recurrence νa (shiftEnd V)
    (continuous_shiftEnd V) degreeAt (g ∘ sameRow U T a)
    (hg.comp (sameRow_measurable U T a)) (fun z => h0 _) (fun z => h1 _) hpos
  rw [factored_joint_eq U T a V ν]
  have hf : Measurable (fun q => ∏ j : Fin 3, g (extractRow j q)) :=
    Finset.measurable_prod _ (fun j _ => hg.comp (extractRow_measurable j))
  rw [integral_map (canonicalJoint_measurable U T a V).aemeasurable hf.aestronglyMeasurable]
  simpa only [extract_same, Function.comp_apply] using H₁

#print axioms factored_observable_recurrence
#print axioms factored_joint_eq
end BKLMCanonicalRecurrenceSplice
