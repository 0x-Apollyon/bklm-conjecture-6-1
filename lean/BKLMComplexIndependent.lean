module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import BKLMComplexBoxMoments
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

@[expose] public section


open MeasureTheory ProbabilityTheory WithLp
open scoped ComplexConjugate ENNReal
namespace BKLMComplexIndependent
open BKLMComplexRotationalBox BKLMComplexBoxMoments

abbrev Triple (n : ℕ) := Output n × Output n × Output n
abbrev ReadIx := (Fin 2 × Fin 3) × Fin 2

noncomputable def roleCLM (n : ℕ) (r : Fin 3) : Triple n →L[ℝ] Output n :=
  if r = 0 then ContinuousLinearMap.fst ℝ _ _ else
  if r = 1 then (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    else (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

noncomputable def coordCLM (n : ℕ) (r : Fin 3) (i : Ix n) : Triple n →L[ℝ] ℂ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Ix n => ℂ) i).comp (roleCLM n r)

theorem coordCLM_eq (n : ℕ) (r : Fin 3) (i : Ix n) (z : Triple n) :
    coordCLM n r i z = jointCoordinate r i z := by
  fin_cases r <;> simp [coordCLM, roleCLM, jointCoordinate]

noncomputable def realCLM (n : ℕ) (k : Fin n) (i : ReadIx) : Triple n →L[ℝ] ℝ :=
  (if i.2 = 0 then Complex.reCLM else Complex.imCLM).comp (coordCLM n i.1.2 (i.1.1,k))

/-- The twelve real readouts in the k-th complex equation-(18) block. -/
noncomputable def realBlock (n : ℕ) (k : Fin n) (z : Triple n) (i : ReadIx) : ℝ :=
  realCLM n k i z

theorem memCLM (n : ℕ) (r : Fin 3) (i : Ix n) :
    MemLp (jointCoordinate r i) 2 (tripleLaw n) := by
  have : SecondCountableTopology (Output n) := PiLp.secondCountableTopology 2 (fun _ : Ix n => ℂ)
  have : BorelSpace (Triple n) := Prod.borelSpace
  simpa only [Function.comp_def, id_eq, coordCLM_eq] using
    (coordCLM n r i).comp_memLp' (IsGaussian.memLp_two_id (μ := tripleLaw n))

theorem reCLM_lp (n : ℕ) (r : Fin 3) (i : Ix n) :
    MemLp (fun z => (jointCoordinate r i z).re) 2 (tripleLaw n) :=
  Complex.reCLM.comp_memLp' (memCLM n r i)

theorem imCLM_lp (n : ℕ) (r : Fin 3) (i : Ix n) :
    MemLp (fun z => (jointCoordinate r i z).im) 2 (tripleLaw n) :=
  Complex.imCLM.comp_memLp' (memCLM n r i)

theorem reCLM_centered (n : ℕ) (r : Fin 3) (i : Ix n) :
    (∫ z, (jointCoordinate r i z).re ∂tripleLaw n) = 0 := by
  change (∫ z, RCLike.re (jointCoordinate r i z) ∂tripleLaw n) = 0
  rw [integral_re ((memCLM n r i).integrable (by norm_num)), triple_coord_centered, map_zero]

theorem imCLM_centered (n : ℕ) (r : Fin 3) (i : Ix n) :
    (∫ z, (jointCoordinate r i z).im ∂tripleLaw n) = 0 := by
  change (∫ z, RCLike.im (jointCoordinate r i z) ∂tripleLaw n) = 0
  rw [integral_im ((memCLM n r i).integrable (by norm_num)), triple_coord_centered, map_zero]

theorem four_real_moments (n : ℕ) (r t : Fin 3) (i j : Ix n) (hij : i.2 ≠ j.2) :
    (∫ z, (jointCoordinate r i z).re * (jointCoordinate t j z).re ∂tripleLaw n) = 0 ∧
    (∫ z, (jointCoordinate r i z).im * (jointCoordinate t j z).im ∂tripleLaw n) = 0 ∧
    (∫ z, (jointCoordinate r i z).re * (jointCoordinate t j z).im ∂tripleLaw n) = 0 ∧
    (∫ z, (jointCoordinate r i z).im * (jointCoordinate t j z).re ∂tripleLaw n) = 0 := by
  let u := jointCoordinate r i
  let v := jointCoordinate t j
  have hn : (∫ z, u z * v z ∂tripleLaw n) = 0 := triple_pseudo n i j r t
  have hc : (∫ z, u z * conj (v z) ∂tripleLaw n) = 0 := by
    simpa only [if_neg hij] using triple_covariance_eq18 n i j r t
  have hnInt : Integrable (fun z => u z * v z) (tripleLaw n) :=
    (memCLM n r i).integrable_mul (memCLM n t j)
  have hcInt : Integrable (fun z => u z * conj (v z)) (tripleLaw n) :=
    (memCLM n r i).integrable_mul (memCLM n t j).star
  have irr : Integrable (fun z => (u z).re * (v z).re) (tripleLaw n) :=
    (reCLM_lp n r i).integrable_mul (reCLM_lp n t j)
  have iii : Integrable (fun z => (u z).im * (v z).im) (tripleLaw n) :=
    (imCLM_lp n r i).integrable_mul (imCLM_lp n t j)
  have iri : Integrable (fun z => (u z).re * (v z).im) (tripleLaw n) :=
    (reCLM_lp n r i).integrable_mul (imCLM_lp n t j)
  have iir : Integrable (fun z => (u z).im * (v z).re) (tripleLaw n) :=
    (imCLM_lp n r i).integrable_mul (reCLM_lp n t j)
  have ineg : Integrable (fun z => -((u z).re * (v z).im)) (tripleLaw n) := iri.neg
  have hrn := congrArg (fun x : ℂ => RCLike.re x) hn
  have hrc := congrArg (fun x : ℂ => RCLike.re x) hc
  have hin := congrArg (fun x : ℂ => RCLike.im x) hn
  have hic := congrArg (fun x : ℂ => RCLike.im x) hc
  rw [← integral_re hnInt] at hrn
  rw [← integral_re hcInt] at hrc
  rw [← integral_im hnInt] at hin
  rw [← integral_im hcInt] at hic
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
    Complex.zero_re, Complex.zero_im] at hrn hrc hin hic
  rw [integral_sub irr iii] at hrn
  rw [integral_add irr iii] at hrc
  rw [integral_add iri iir] at hin
  rw [integral_add ineg iir, integral_neg] at hic
  change (∫ z, (u z).re * (v z).re ∂tripleLaw n) = 0 ∧
    (∫ z, (u z).im * (v z).im ∂tripleLaw n) = 0 ∧
    (∫ z, (u z).re * (v z).im ∂tripleLaw n) = 0 ∧
    (∫ z, (u z).im * (v z).re ∂tripleLaw n) = 0
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Independence across the n coordinate blocks of the exact Eq. (18) law. -/
theorem coordinate_blocks_independent (n : ℕ) :
    iIndepFun (realBlock n) (tripleLaw n) := by
  let L : Triple n →L[ℝ] (Fin n → ReadIx → ℝ) :=
    ContinuousLinearMap.pi (fun k => ContinuousLinearMap.pi (fun i => realCLM n k i))
  have : SecondCountableTopology (Output n) := PiLp.secondCountableTopology 2 (fun _ : Ix n => ℂ)
  have : BorelSpace (Triple n) := Prod.borelSpace
  have hl : HasGaussianLaw (fun z k i => realBlock n k z i) (tripleLaw n) :=
    IsGaussian.hasGaussianLaw_id.map_fun L
  apply hl.iIndepFun_of_covariance_eval
  intro k l hkl i j
  obtain ⟨⟨a,r⟩, d⟩ := i
  obtain ⟨⟨b,t⟩, e⟩ := j
  obtain ⟨hrr,hii,hri,hir⟩ := four_real_moments n r t (a,k) (b,l) hkl
  have hzero : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have hone : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
  fin_cases d <;> fin_cases e <;> simp only [realBlock, realCLM, if_pos hzero, if_neg hone,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, coordCLM_eq]
  · rw [covariance_eq_sub (reCLM_lp n r (a,k)) (reCLM_lp n t (b,l)),
      reCLM_centered, reCLM_centered, zero_mul, sub_zero]
    exact hrr
  · rw [covariance_eq_sub (reCLM_lp n r (a,k)) (imCLM_lp n t (b,l)),
      reCLM_centered, imCLM_centered, zero_mul, sub_zero]
    exact hri
  · rw [covariance_eq_sub (imCLM_lp n r (a,k)) (reCLM_lp n t (b,l)),
      imCLM_centered, reCLM_centered, zero_mul, sub_zero]
    exact hir
  · rw [covariance_eq_sub (imCLM_lp n r (a,k)) (imCLM_lp n t (b,l)),
      imCLM_centered, imCLM_centered, zero_mul, sub_zero]
    exact hii

#print axioms coordinate_blocks_independent
end BKLMComplexIndependent
