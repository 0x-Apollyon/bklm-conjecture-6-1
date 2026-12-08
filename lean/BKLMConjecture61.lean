module

public import BKLMUniformHilbert
public import BKLMComplexIndependent

@[expose] public section


open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
noncomputable section
namespace BKLMConjecture61

open BKLMComplexRotationalBox BKLMGaussianCenter
open BKLMHilbertSeedResidualWitness BKLMRolePolynomialPhase

/-- Proper standard complex Gaussian measure (real variance 1/2). -/
def properMarginal (n : ℕ) : Measure (Output n) := scaledGaussian (Real.sqrt 2)⁻¹ (Output n)

/-- The original same set in each of the three vector roles in Eq. (18).
The conjugate sectors are encoded in `BKLMComplexRotationalBox.rotation`. -/
def hit (n : ℕ) (D : Set (Output n)) : Set (Output n × Output n) :=
  {z | (readTriple n z).1 ∈ D ∧ (readTriple n z).2.1 ∈ D ∧ (readTriple n z).2.2 ∈ D}

theorem measurable_hit {n : ℕ} {D : Set (Output n)} (hD : MeasurableSet D) :
    MeasurableSet (hit n D) :=
  ((measurable_readTriple n).fst hD).inter
    (((measurable_readTriple n).snd.fst hD).inter ((measurable_readTriple n).snd.snd hD))

def normalSeed (n : ℕ) : WithLp 2 (Output n × Output n) → Output n × Output n :=
  fun p => ((1/2 : ℝ) • p.fst,(1/2 : ℝ) • p.snd)

theorem normalSeed_preserving (n : ℕ) :
    MeasurePreserving (normalSeed n) (stdGaussian (WithLp 2 (Output n × Output n)))
      ((seedLaw n).prod (seedLaw n)) := by
  let e := (MeasurableEquiv.toLp 2 (Output n × Output n)).symm
  have hm : Measurable (fun x : Output n => (1/2 : ℝ) • x) := by fun_prop
  have hmeas : Measurable (normalSeed n) := by
    change Measurable ((Prod.map (fun x : Output n => (1/2 : ℝ) • x)
      (fun x => (1/2 : ℝ) • x)) ∘ e)
    exact (hm.prodMap hm).comp e.measurable
  refine ⟨hmeas,?_⟩
  rw [← BKLMJointPhaseRefresh.two_seed_hilbert_law]
  change (((stdGaussian (Output n)).prod (stdGaussian (Output n))).map e.symm).map
    ((Prod.map (fun x : Output n => (1/2 : ℝ) • x) (fun x => (1/2 : ℝ) • x)) ∘ e) = _
  rw [Measure.map_map ((hm.prodMap hm).comp e.measurable) e.symm.measurable]
  simp only [Function.comp_assoc,MeasurableEquiv.self_comp_symm,Function.comp_id]
  rw [← Measure.map_prod_map _ _ hm hm]
  rfl

theorem normalized_roles (n : ℕ) (p : WithLp 2 (Output n × Output n)) :
    readTriple n (normalSeed n p) =
      ((Real.sqrt 2)⁻¹ • roleMap (LinearIsometryEquiv.refl ℝ (Output n)) p,
       (Real.sqrt 2)⁻¹ • roleMap (rotation n) p,
       (Real.sqrt 2)⁻¹ • roleMap (rotation n).symm p) := by
  have h : (Real.sqrt 2)⁻¹*(Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
    rw [← mul_inv,← pow_two,Real.sq_sqrt (by norm_num)]
    norm_num
  simp [readTriple,normalSeed,roleMap_apply,smul_smul,h,smul_add]

theorem marginal_matches (n : ℕ) :
    (BKLMComplexBoxMoments.tripleLaw n).map Prod.fst = properMarginal n := by
  let q := roleMap (LinearIsometryEquiv.refl ℝ (Output n))
  let c : Output n → Output n := fun x => (Real.sqrt 2)⁻¹ • x
  have hq : Measurable q := q.measurable
  have hc : Measurable c := by dsimp [c]; fun_prop
  have hp := normalSeed_preserving n
  rw [BKLMComplexBoxMoments.tripleLaw,← hp.map_eq,
    Measure.map_map (measurable_readTriple n) hp.measurable,
    Measure.map_map measurable_fst ((measurable_readTriple n).comp hp.measurable)]
  have eq : Prod.fst ∘ (readTriple n ∘ normalSeed n) = c ∘ q := by
    funext z
    exact congrArg Prod.fst (normalized_roles n z)
  rw [eq,← Measure.map_map hc hq,role_map_law]
  rfl

theorem density_and_hit {n : ℕ} {D : Set (Output n)} (hD : MeasurableSet D) :
    let f : Output n → ℝ := fun x => Set.indicator D (fun _ => 1) ((Real.sqrt 2)⁻¹ • x)
    Measurable f ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧
    (∫ x, f x ∂stdGaussian (Output n)) = (properMarginal n).real D ∧
    (triple (rotation n) (fun x => (f x : ℂ))).re =
      ((seedLaw n).prod (seedLaw n)).real (hit n D) := by
  let f : Output n → ℝ := fun x => Set.indicator D (fun _ => 1) ((Real.sqrt 2)⁻¹ • x)
  have hs : Measurable (fun x : Output n => (Real.sqrt 2)⁻¹ • x) := by fun_prop
  have hf : Measurable f := (measurable_const.indicator hD).comp hs
  have h0 (x : Output n) : f x ∈ Set.Icc 0 1 := by
    by_cases h : (Real.sqrt 2)⁻¹ • x ∈ D <;> simp [f,Set.indicator,h]
  refine ⟨hf,h0,?_,?_⟩
  · change (∫ x, f x ∂stdGaussian (Output n)) = _
    rw [properMarginal,scaledGaussian]
    change _ = ((stdGaussian (Output n)).map (fun x => (Real.sqrt 2)⁻¹ • x)).real D
    rw [← integral_indicator_one hD]
    exact (integral_map hs.aemeasurable
      (((measurable_const (a := (1 : ℝ))).indicator hD).aestronglyMeasurable)).symm
  · change (triple (rotation n) (fun x => (f x : ℂ))).re = _
    let J := rotation n
    have hEq (p : WithLp 2 (Output n × Output n)) :
        (f (roleMap (LinearIsometryEquiv.refl ℝ (Output n)) p) : ℂ) *
          (f (roleMap J p) : ℂ) * (f (roleMap J.symm p) : ℂ) =
        ↑(Set.indicator (hit n D) (fun _ => (1 : ℝ)) (normalSeed n p)) := by
      have hx : normalSeed n p ∈ hit n D ↔
          (Real.sqrt 2)⁻¹ • roleMap (LinearIsometryEquiv.refl ℝ (Output n)) p ∈ D ∧
          (Real.sqrt 2)⁻¹ • roleMap J p ∈ D ∧ (Real.sqrt 2)⁻¹ • roleMap J.symm p ∈ D := by
        unfold hit
        rw [Set.mem_ofPred_eq,normalized_roles n p]
      by_cases h : normalSeed n p ∈ hit n D
      · obtain ⟨a,b,c⟩ := hx.mp h
        simp only [f,Set.indicator_of_mem a,Set.indicator_of_mem b,Set.indicator_of_mem c,
          Set.indicator_of_mem h,Complex.ofReal_one,mul_one]
      · rw [Set.indicator_of_notMem h]
        by_cases a : (Real.sqrt 2)⁻¹ • roleMap (LinearIsometryEquiv.refl ℝ (Output n)) p ∈ D
        · by_cases b : (Real.sqrt 2)⁻¹ • roleMap J p ∈ D
          · have c : (Real.sqrt 2)⁻¹ • roleMap J.symm p ∉ D := fun c => h (hx.mpr ⟨a,b,c⟩)
            simp only [f,Set.indicator_of_notMem c,Complex.ofReal_zero,mul_zero]
          · simp only [f,Set.indicator_of_notMem b,Complex.ofReal_zero,mul_zero,zero_mul]
        · simp only [f,Set.indicator_of_notMem a,Complex.ofReal_zero,zero_mul]
    change (∫ p : WithLp 2 (Output n × Output n),
      (f (roleMap (LinearIsometryEquiv.refl ℝ (Output n)) p) : ℂ) *
        (f (roleMap J p) : ℂ) * (f (roleMap J.symm p) : ℂ) ∂stdGaussian _).re = _
    have ht := integral_congr_ae (μ := stdGaussian (WithLp 2 (Output n × Output n)))
      (Eventually.of_forall hEq)
    rw [ht,integral_complex_ofReal,Complex.ofReal_re]
    have hm := normalSeed_preserving n
    rw [← integral_map hm.measurable.aemeasurable
      (measurable_const.indicator (measurable_hit hD)).aestronglyMeasurable,hm.map_eq]
    exact integral_indicator_one (measurable_hit hD)

/-- Dimension-uniform same-set recurrence for the proper complex Gaussian
vector in BKLM Conjecture 6.1, including arbitrary measurable sets. -/
theorem recurrence (α : ℝ≥0∞) (hα : 0 < α) :
    ∃ β : ℝ≥0∞, 0 < β ∧ ∀ n (D : Set (Output n)), MeasurableSet D →
      α ≤ properMarginal n D → β ≤ ((seedLaw n).prod (seedLaw n)) (hit n D) := by
  have hp (n : ℕ) : IsProbabilityMeasure (properMarginal n) := by unfold properMarginal; infer_instance
  by_cases ht : α = ⊤
  · refine ⟨1,by simp,?_⟩
    intro n D _ hm
    exact ((measure_ne_top _ _) (top_unique (ht ▸ hm))).elim
  obtain ⟨β,hβ,H⟩ := BKLMUniformHilbert.uniform_hilbert α.toReal (ENNReal.toReal_pos hα.ne' ht)
  refine ⟨ENNReal.ofReal β,ENNReal.ofReal_pos.mpr hβ,?_⟩
  intro n D hD hmass
  let f : Output n → ℝ := fun x => Set.indicator D (fun _ => 1) ((Real.sqrt 2)⁻¹ • x)
  obtain ⟨hf,hf',hm,hT⟩ := density_and_hit hD
  have hd : α.toReal ≤ ∫ x, f x ∂stdGaussian (Output n) :=
    (ENNReal.toReal_mono (measure_ne_top _ _) hmass).trans_eq hm.symm
  have hRot (x : Output n) : x+rotation n x+(rotation n).symm x=0 := by
    rw [show x+rotation n x+(rotation n).symm x = rotation n x+(rotation n).symm x+x by abel]
    exact rotation_cancellation n x
  have hg := (H (Output n) (rotation n) hRot f hf hf' hd).trans_eq hT
  exact (ENNReal.ofReal_le_ofReal hg).trans (ENNReal.ofReal_toReal_le)

/-- Eq. (18) written as a law of the three paired vector observations. -/
theorem conjecture61 (α : ℝ≥0∞) (hα : 0 < α) :
    ∃ β : ℝ≥0∞, 0 < β ∧ ∀ n (D : Set (Output n)), MeasurableSet D →
      α ≤ properMarginal n D →
        β ≤ BKLMComplexBoxMoments.tripleLaw n {x | x.1 ∈ D ∧ x.2.1 ∈ D ∧ x.2.2 ∈ D} := by
  obtain ⟨β,hβ,H⟩ := recurrence α hα
  refine ⟨β,hβ,fun n D hD hm => ?_⟩
  have hs : MeasurableSet {x : Output n × Output n × Output n |
      x.1 ∈ D ∧ x.2.1 ∈ D ∧ x.2.2 ∈ D} :=
    (measurable_fst hD).inter ((measurable_fst.comp measurable_snd hD).inter
      ((measurable_snd.comp measurable_snd) hD))
  rw [BKLMComplexBoxMoments.tripleLaw,Measure.map_apply (measurable_readTriple n) hs]
  exact H n D hD hm

#print axioms marginal_matches
#print axioms conjecture61
#print axioms BKLMComplexBoxMoments.triple_covariance_eq18
#print axioms BKLMComplexBoxMoments.triple_pseudo
#print axioms BKLMComplexIndependent.coordinate_blocks_independent
#print axioms recurrence
end BKLMConjecture61
