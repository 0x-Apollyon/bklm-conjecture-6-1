module

public import BKLMExactThreeRoleWitness

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
noncomputable section
namespace BKLMTripleResidualWitness

open BKLMTripleBoxBound BKLMGaussianSmoothing BKLMExactThreeRoleWitness
open BKLMHermiteKernelMatrix BKLMModulatedHermiteDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
local notation "γ" => stdGaussian E
local notation "Q" => Real.sqrt (1/2 : ℝ)

def evalProduct (J : E ≃ₗᵢ[ℝ] E) (f g h : E → ℂ) (p : Seeds E) : ℂ :=
  f (Q • (p.1+p.2.1)) * g (Q • (p.1+J p.2.1)) * h (Q • (p.1+J.symm p.2.1))

omit [FiniteDimensional ℝ E] in
theorem eval_measurable (J : E ≃ₗᵢ[ℝ] E) {f g h : E → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (evalProduct J f g h) := by unfold evalProduct; fun_prop

theorem eval_integrable (J : E ≃ₗᵢ[ℝ] E) {f g h : E → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ x, ‖f x‖ ≤ 1) (bg : ∀ x, ‖g x‖ ≤ 1) (bh : ∀ x, ‖h x‖ ≤ 1) :
    Integrable (evalProduct J f g h) (law E) := by
  apply (integrable_const (1:ℝ)).mono' (eval_measurable J hf hg hh).aestronglyMeasurable
  filter_upwards with p
  unfold evalProduct
  simp only [norm_mul]
  calc
    _ ≤ (1:ℝ)*1*1 := by gcongr <;> first | exact bf _ | exact bg _ | exact bh _
    _ = _ := by norm_num

theorem cyclic (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, x+J x+J.symm x=0)
    {f g h : E → ℂ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    targetForm J f g h = targetForm J h f g := by
  let T : Seeds E → Seeds E := fun p => (p.1,J p.2.1,p.2.2.1,p.2.2.2)
  have hJM : MeasurePreserving J γ γ := ⟨J.continuous.measurable,stdGaussian_map J⟩
  have mp : MeasurePreserving T (law E) (law E) :=
    (MeasurePreserving.id γ).prod (hJM.prod (MeasurePreserving.id (Measure.prod γ γ)))
  have he (p : Seeds E) : evalProduct J f g h (T p) = evalProduct J h f g p := by
    simp only [evalProduct,T,square_eq_inv J hJ,LinearIsometryEquiv.symm_apply_apply]
    ring
  have hs : AEStronglyMeasurable (evalProduct J f g h) (law E) :=
    (eval_measurable J hf hg hh).aestronglyMeasurable
  have hx : (∫ p, evalProduct J f g h (T p) ∂law E) =
      ∫ p, evalProduct J f g h p ∂law E := by
    rw [← integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hs), mp.map_eq]
  simp_rw [he] at hx
  exact hx.symm

theorem telescopes (J : E ≃ₗᵢ[ℝ] E) {f g : E → ℂ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, ‖f x‖ ≤ 1) (bg : ∀ x, ‖g x‖ ≤ 1) (bd : ∀ x, ‖f x-g x‖ ≤ 1) :
    targetForm J f f f - targetForm J g g g =
      targetForm J (f-g) f f + targetForm J g (f-g) f + targetForm J g g (f-g) := by
  let F := evalProduct J f f f
  let G := evalProduct J g g g
  let A := evalProduct J (f-g) f f
  let B := evalProduct J g (f-g) f
  let C := evalProduct J g g (f-g)
  have hF := eval_integrable J hf hf hf bf bf bf
  have hG := eval_integrable J hg hg hg bg bg bg
  have ha := eval_integrable J (hf.sub hg) hf hf bd bf bf
  have hb := eval_integrable J hg (hf.sub hg) hf bg bd bf
  have hc := eval_integrable J hg hg (hf.sub hg) bg bg bd
  have he : (fun p => F p - G p) = fun p => A p+B p+C p := by
    funext p
    unfold F G A B C evalProduct
    simp only [Pi.sub_apply]
    ring
  change (∫ p, F p ∂law E) - (∫ p, G p ∂law E) =
    (∫ p, A p ∂law E)+(∫ p, B p ∂law E)+(∫ p, C p ∂law E)
  rw [← integral_sub hF hG]
  change (∫ p, (fun p => F p - G p) p ∂law E) = _
  rw [he]
  change (∫ p, (A+B) p + C p ∂law E) = _
  rw [integral_add (ha.add hb) hc]
  rw [show (∫ p, (A+B) p ∂law E) = _ from integral_add ha hb]

theorem large_first_residual (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, x+J x+J.symm x=0)
    {f g : E → ℂ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, ‖f x‖ ≤ 1) (bg : ∀ x, ‖g x‖ ≤ 1) (bd : ∀ x, ‖f x-g x‖ ≤ 1)
    (ε : ℝ) (hε : ε ≤ ‖targetForm J f f f-targetForm J g g g‖) :
    ε/3 ≤ ‖targetForm J (f-g) f f‖ ∨
      ε/3 ≤ ‖targetForm J (f-g) f g‖ ∨ ε/3 ≤ ‖targetForm J (f-g) g g‖ := by
  rw [telescopes J hf hg bf bg bd] at hε
  have h₁ := cyclic J hJ hg (hf.sub hg) hf
  have h₂ := cyclic J hJ hf hg (hf.sub hg)
  have h₃ := cyclic J hJ hg hg (hf.sub hg)
  rw [h₁,h₂,h₃] at hε
  have h := hε.trans ((norm_add_le _ _).trans
    (add_le_add (norm_add_le (targetForm J (f-g) f f) (targetForm J (f-g) f g)) le_rfl))
  by_contra! hh
  linarith [hh.1,hh.2.1,hh.2.2]

/-- The actual arbitrary measurable triple discrepancy yields a phase and a
bounded L² low-degree polynomial test for the **same** residual, regardless
of which term of the three-role telescope is large. -/
theorem residual_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (b : ℝ), 0 < b ∧
    ∀ (ι : Type*) [Fintype ι]
      (J : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
      (_hJ : ∀ x, x+J x+J.symm x=0)
      (f g : EuclideanSpace ℝ ι → ℂ) (_hf : Measurable f) (_hg : Measurable g),
      (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖f x-g x‖ ≤ 1) →
      ε ≤ ‖targetForm J f f f-targetForm J g g g‖ →
      ∃ (ξ : ι → ℝ) (p : MvPolynomial ι ℂ),
        (∃ c : (ι → ℕ) → ℂ, ∀ x, evalR p x = ∑ a ∈ BKLMFullMehlerCutoff.low D, c a * φ a x) ∧
        (∫ z : EuclideanSpace ℝ ι, ‖evalR p z.ofLp‖^2 ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ 1 ∧
        b ≤ (∫ z : EuclideanSpace ℝ ι, phase ξ z * (f z-g z) * conj (evalR p z.ofLp)
              ∂stdGaussian (EuclideanSpace ℝ ι)).re := by
  obtain ⟨D,b,hb,H⟩ := direct_witness (ε/3) (by positivity)
  refine ⟨D,b,hb,?_⟩
  intro ι _ J hJ f g hf hg bf bg bd hlarge
  obtain ha | hb | hc := large_first_residual J hJ hf hg bf bg bd ε hlarge
  · exact H ι J hJ (f-g) f f (hf.sub hg) hf hf bd bf bf ha
  · exact H ι J hJ (f-g) f g (hf.sub hg) hf hg bd bf bg hb
  · exact H ι J hJ (f-g) g g (hf.sub hg) hg hg bd bg bg hc

#print axioms cyclic
#print axioms telescopes
#print axioms residual_witness
end BKLMTripleResidualWitness
