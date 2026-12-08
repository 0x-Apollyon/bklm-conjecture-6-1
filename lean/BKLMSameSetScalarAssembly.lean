module

public import BKLMCanonicalScalarTests
public import BKLMScalarLimitEstimates
public import BKLMWeakScalarSplice

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace BKLMSameSetScalarAssembly
open BKLMActualFeatureClass BKLMSelectedCompactLaw BKLMCompactCharacteristic
open BKLMCanonicalScalarTests BKLMCanonicalRecurrenceSplice BKLMScalarCanonicalInterface
open BKLMOriginalScalarApprox BKLMScalarCylinderReadout BKLMWeakScalarSplice
open BKLMCharacteristicObservable BKLMFeatureLimitL2 BKLMSeedScore BKLMCompactPhases
open BKLMActualCountablePrimitives BKLMRolePolynomialPhase BKLMWickGaugedRoleCovariance
open BKLMCanonicalLabeledPrimitives BKLMCanonicalPhaseSplice BKLMFeaturePhaseInterface
open BKLMFeaturePhaseSplit

local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩
local instance : MeasurableSpace FullRow := borel _
local instance : BorelSpace FullRow := ⟨rfl⟩
local instance : MeasurableSpace FullJoint := borel _
local instance : BorelSpace FullJoint := ⟨rfl⟩
local instance {B : Type*} [Countable B] : Countable (Multiplicative B) :=
  inferInstanceAs (Countable B)

variable {ω : ℕ → Type} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
local notation "V" => fun i => Euc (ω i)
local notation "γ" => fun i : ℕ => stdGaussian (V i)
local notation "W" => fun i : ℕ => Seed (ι := ω) i
local notation "νi" => fun i : ℕ => stdGaussian (W i)

omit [∀ i, DecidableEq (ω i)] in
theorem role_eq_rotation (J : Rotation ω) (i : ℕ) (j : Fin 3) :
    role (J i) j = rotation (J i) j := by
  fin_cases j <;> rfl

theorem clips_toLatent (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (f : Samples ω) (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1)
    (J : Rotation ω) (hJ : ∀ i x, x+J i x+(J i).symm x=0)
    (α : ℝ) (hα : 0 < α)
    (hden : ∀ᶠ i in (U : Filter ℕ), α ≤ ∫ x, f i x ∂γ i) :
    ∃ t > 0, Tendsto (realTriple ω J f) (U : Filter ℕ) (𝓝 t) := by
  obtain ⟨F,η,c,m,hη,hm,hc,hc',hhigh,hlow,hchar⟩ := select_characteristic U f hf hf' J hJ
  obtain ⟨g,hg,hg',hmean⟩ := optimizer η m c hc hc' hhigh hlow
  have hpos : 0 < ∫ x, g x ∂featureMeasure η := by
    rw [hmean]
    exact hα.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds
      (weak_row_test U F f hf hf' J η hη density continuous_density 0) hden)
  have hJ2 : ∀ i x, (J i).symm ((J i).symm x) = J i x :=
    fun i => inverse_square (J i) (hJ i)
  have hJ' : ∀ i x, x+(J i).symm x+J i x=0 := fun i x => by rw [add_right_comm]; exact hJ i x
  obtain ⟨H,T,hi,lo,hcnt,h3,hS,hT,hdiv,hlo,hphase⟩ := split_selected U F J hJ
  let : Countable H := hcnt
  let r : ∀ i, H →+ V i := fun i =>
    { toFun := fun b => b.val i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hlo' (n : ℕ) : ∃ B : ℝ, ∀ i, BKLMFiniteSeedUpdate.energy (BKLMLowFrequencyPolynomial.lowPoly (lo n i)) ≤ B := by
    obtain ⟨B,_,hB⟩ := hlo n
    exact ⟨B,hB⟩
  obtain ⟨p,hp,happ⟩ := extract_polynomials U hU J F lo hlo'
  let a := graded U p
  obtain ⟨ζ,s,hs,hhaar,hζ,hsEq⟩ := countable_joint_phase U J hJ2 hJ' a hU
    (graded_small U p hp) T h3 hS r (fun i b => hT b i) (fun b hb => hdiv b hb)
  let : IsProbabilityMeasure s := hs
  let : s.IsHaarMeasure := hhaar
  let μ := featureMeasure η
  let τ := BKLMScalarCanonicalInterface.marginal U J a s
  let E : ℕ → ℝ := BKLMVariationalApprox.tol
  have he (n : ℕ) : 0 < E n := by unfold E BKLMVariationalApprox.tol; positivity
  choose b hb hb' herror using fun n => scalar_approximation U J F lo p r hi hphase happ
    (c n) (hc n) (hc' n) (E n) (he n)
  let A : ℕ → Samples ω := fun n i x => c n (readFeatures ω F i x)
  let B : ℕ → Samples ω := fun n i x => b n (actualRaw U J p r i x)
  have hA (n i : ℕ) : Measurable (A n i) := (hc n).measurable.comp (measurable_readFeatures ω F i)
  have hA' (n i : ℕ) (x : V i) : A n i x ∈ Set.Icc 0 1 := hc' n _
  have hB (n i : ℕ) : Measurable (B n i) := (hb n).measurable.comp
    ((continuous_phaseOn (r i)).measurable.prodMk (measurable_pi_lambda _ fun s =>
      (BKLMCanonicalBlockArray.sequence U J a ⟨s.1.1,s.1.2,s.2,0⟩ i).measurable_eval.complex_ofReal))
  have hB' (n i : ℕ) (x : V i) : B n i x ∈ Set.Icc 0 1 := hb' n _
  let alp : ℕ → Lp ℝ 2 μ := fun n => (boundedLp μ (c n) (hc n).measurable (hc' n)).toLp (c n)
  let blp : ℕ → Lp ℝ 2 τ := fun n => (boundedLp τ (b n) (hb n).measurable (hb' n)).toLp (b n)
  have haeq (n : ℕ) : alp n =ᵐ[μ] c n := MemLp.coeFn_toLp _
  have hbeq (n : ℕ) : blp n =ᵐ[τ] b n := MemLp.coeFn_toLp _
  let ρ (i : ℕ) (j : Fin 3) (x : W i) := roleMap (role (J i) j) x
  have hρ (i : ℕ) (j : Fin 3) : MeasurePreserving (ρ i j) (νi i) (γ i) :=
    ⟨(roleMap (role (J i) j)).measurable,role_map_law (role (J i) j)⟩
  have hπ (j : Fin 3) : MeasurePreserving (extractRow j) (ζ : Measure _) τ := by
    rw [hsEq]
    exact preserve_extract U J a T s j
  have hσ : ∀ j, MeasurePreserving (pi j) (η : Measure FullJoint) μ := preserving_pi η hm
  have hM₁ (n : ℕ) : Tendsto (fun i => ∫ x, A n i x ∂γ i) (U : Filter ℕ)
      (𝓝 (∫ x, alp n x ∂μ)) := by
    have hh := weak_row_test U F f hf hf' J η hη (c n ∘ featureRow) ((hc n).comp continuous_featureRow) 0
    simp only [Function.comp_apply, featureRow_row] at hh
    rw [integral_congr_ae (haeq n)]
    have eq := integral_map (preserving_featureRow η).measurable.aemeasurable
      ((hc n).measurable.aestronglyMeasurable (μ := μ))
    exact eq.symm ▸ hh
  have hM₂ (n : ℕ) : Tendsto (fun i => ∫ x, B n i x ∂γ i) (U : Filter ℕ)
      (𝓝 (∫ x, blp n x ∂τ)) := by
    rw [integral_congr_ae (hbeq n)]
    exact row_limit U J p r ζ hζ T s hsEq (b n) (hb n) 1
      (fun x => (abs_of_nonneg (hb' n x).1).trans_le (hb' n x).2)
  have hT₁ (n : ℕ) : Tendsto (fun i => ∫ x, BKLMTripleLpContinuity.read (ρ i) (A n i) x ∂νi i)
      (U : Filter ℕ) (𝓝 (∫ x, BKLMTripleLpContinuity.read pi (alp n) x ∂(η : Measure FullJoint))) := by
    have hh := weak_triple U F f hf hf' J η hη (c n ∘ featureRow) ((hc n).comp continuous_featureRow)
      (A n) (fun i x => by simp only [Function.comp_apply,featureRow_row,A])
    have eq : (∫ x, BKLMTripleLpContinuity.read pi (alp n) x ∂(η : Measure FullJoint)) =
        tripleIntegral η (c n ∘ featureRow) := by
      apply integral_congr_ae
      filter_upwards [(hσ 0).quasiMeasurePreserving.ae_eq (haeq n),
        (hσ 1).quasiMeasurePreserving.ae_eq (haeq n),(hσ 2).quasiMeasurePreserving.ae_eq (haeq n)]
        with x h0 h1 h2
      simp only [BKLMTripleLpContinuity.read,tripleTest,Function.comp_apply] at h0 h1 h2 ⊢
      rw [h0,h1,h2]
      rfl
    rw [eq]
    exact hh.congr fun i => realTriple_as_integral J (A n) i
  have hT₂ (n : ℕ) : Tendsto (fun i => ∫ x, BKLMTripleLpContinuity.read (ρ i) (B n i) x ∂νi i)
      (U : Filter ℕ) (𝓝 (∫ x, BKLMTripleLpContinuity.read extractRow (blp n) x ∂(ζ : Measure _))) := by
    let F' := BKLMTripleLpContinuity.read extractRow (b n)
    have hF' : Continuous F' :=
      (((hb n).comp (continuous_extract 0)).mul ((hb n).comp (continuous_extract 1))).mul
        ((hb n).comp (continuous_extract 2))
    have hbd (x : LatentJoint (B := H)) : |F' x| ≤ 1 := by
      dsimp [F',BKLMTripleLpContinuity.read]
      simp only [abs_mul,abs_of_nonneg (hb' n _).1]
      exact mul_le_one₀ (mul_le_one₀ (hb' n _).2 (hb' n _).1 (hb' n _).2) (hb' n _).1 (hb' n _).2
    have H := test_limit U J p r ζ hζ F' hF' 1 hbd
    have eq : (∫ x, BKLMTripleLpContinuity.read extractRow (blp n) x ∂(ζ : Measure _)) =
        ∫ x, F' x ∂(ζ : Measure _) := by
      apply integral_congr_ae
      filter_upwards [(hπ 0).quasiMeasurePreserving.ae_eq (hbeq n),
        (hπ 1).quasiMeasurePreserving.ae_eq (hbeq n),(hπ 2).quasiMeasurePreserving.ae_eq (hbeq n)]
        with x h0 h1 h2
      simp only [BKLMTripleLpContinuity.read,Function.comp_apply,F'] at h0 h1 h2 ⊢
      rw [h0,h1,h2]
    rw [eq]
    apply H.congr
    intro i
    apply integral_congr_ae
    filter_upwards with x
    simp only [F',BKLMTripleLpContinuity.read,extract_source,ρ,role_eq_rotation,B]
  have hP₁ (n k : ℕ) : Tendsto (fun i => ∫ x, |A n i x-A k i x| ∂γ i) (U : Filter ℕ)
      (𝓝 (∫ x, |alp n x-alp k x| ∂μ)) := by
    let F' := fun x => |c n x-c k x|
    have hm' : Continuous F' := ((hc n).sub (hc k)).abs
    have H := weak_row_test U F f hf hf' J η hη (F' ∘ featureRow)
      (hm'.comp continuous_featureRow) 0
    have eq1 : (∫ x, |alp n x-alp k x| ∂μ) = ∫ x, F' x ∂μ := by
      apply integral_congr_ae
      filter_upwards [haeq n,haeq k] with x h1 h2
      rw [h1,h2]
    rw [eq1]
    have eq : (∫ x, F' x ∂μ) = ∫ x, F' (featureRow x) ∂(BKLMCompactFactorLaw.marginal η 0 : Measure FullRow) :=
      integral_map (preserving_featureRow η).measurable.aemeasurable
        (hm'.measurable.aestronglyMeasurable (μ := μ))
    rw [eq]
    exact H.congr fun i => by simp only [A,Function.comp_apply,featureRow_row,F']
  have hP₂ (n k : ℕ) : Tendsto (fun i => ∫ x, |B n i x-B k i x| ∂γ i) (U : Filter ℕ)
      (𝓝 (∫ x, |blp n x-blp k x| ∂τ)) := by
    have eq : (∫ x, |blp n x-blp k x| ∂τ) = ∫ x, |b n x-b k x| ∂τ := by
      apply integral_congr_ae
      filter_upwards [hbeq n,hbeq k] with x h1 h2
      rw [h1,h2]
    rw [eq]
    exact row_limit U J p r ζ hζ T s hsEq (fun x => |b n x-b k x|) (((hb n).sub (hb k)).abs) 1
      (by
        intro x
        rw [abs_abs]
        exact abs_le.mpr ⟨by linarith [(hb' n x).1,(hb' k x).2],
          by linarith [(hb' n x).2,(hb' k x).1]⟩)
  obtain ⟨G,hG,hGM,hGT⟩ := from_weak_tests U ρ hρ extractRow hπ pi hσ A B hA hB hA' hB'
    alp blp g hg
    (fun n => (haeq n).mono fun x hx => hx ▸ hc' n x)
    (fun n => (hbeq n).mono fun x hx => hx ▸ hb' n x)
    E BKLMVariationalApprox.tendsto_tol (fun n => (herror n).mono fun _ h => h.le)
    hM₁ hM₂ hT₁ hT₂ hP₁ hP₂
  have hval := triple_tendsto η hm c hc hc' g hg' hg
  let t := tripleIntegral η (g ∘ featureRow)
  have hposT : 0 < t := by
    have hposG := positive U J a T s G hG (hGM.symm ▸ hpos)
    have heq : (ζ : Measure _) = factored U J a T s := hsEq
    rw [← heq,hGT] at hposG
    exact hposG
  refine ⟨t,hposT,?_⟩
  rw [← hchar t hval]
  exact weak_triple U F f hf hf' J η hη density continuous_density f (fun _ _ => rfl)

#print axioms clips_toLatent
end BKLMSameSetScalarAssembly
