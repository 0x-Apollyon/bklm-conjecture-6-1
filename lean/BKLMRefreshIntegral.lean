module

public import BKLMGaussianSmoothing

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
namespace BKLMRefreshIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]

noncomputable def port (r v : ℝ) (F : E → ℂ) (x z y : E) :=
  F (((Real.sqrt (1/2 : ℝ))*r) • x + (Real.sqrt (1/2 : ℝ)) • z +
     ((Real.sqrt (1/2 : ℝ))*v) • y)

noncomputable def replica (r v : ℝ) (F : E → ℂ) (w : BKLMGaussianSmoothing.Seeds E) :=
  port r v F w.1 w.2.1 w.2.2.1 * conj (port r v F w.1 w.2.1 w.2.2.2)

theorem replica_integral (r v : ℝ) (F : E → ℂ)
    (hF : Integrable (replica r v F) (BKLMGaussianSmoothing.law E)) :
    (∫ w, replica r v F w ∂BKLMGaussianSmoothing.law E) =
      ∫ x, ∫ z, ((‖∫ y, port r v F x z y ∂stdGaussian E‖^2 : ℝ) : ℂ)
            ∂stdGaussian E ∂stdGaussian E := by
  let γ := stdGaussian E
  change Integrable (replica r v F) (γ.prod (γ.prod (γ.prod γ))) at hF
  change _ = ∫ x, ∫ z, ((‖∫ y, port r v F x z y ∂γ‖^2 : ℝ) : ℂ) ∂γ ∂γ
  unfold BKLMGaussianSmoothing.law
  rw [integral_prod _ hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  apply integral_congr_ae
  filter_upwards with z
  change (∫ p : E × E, port r v F x z p.1 * conj (port r v F x z p.2) ∂γ.prod γ) = _
  rw [integral_prod_mul (μ := γ) (ν := γ) (port r v F x z)
    (fun y => conj (port r v F x z y)), integral_conj, Complex.ofReal_pow]
  exact Complex.mul_conj' _

noncomputable def twoPort (k : ℝ) (F : E → ℂ) (x y : E) :=
  F x * conj (F (k • x + Real.sqrt (1-k^2) • y))

/-- The exact one-sided smoothing norm identity, written with complex-valued
integrals on both sides. The only moment condition is integrability of the
replica product; the correlated version then has it automatically. -/
theorem smoothing_identity (r v : ℝ) (hrv : r^2+v^2=1) (F : E → ℂ)
    (hm : Measurable F)
    (hF : Integrable (replica r v F) (BKLMGaussianSmoothing.law E)) :
    let k := (1+r^2)/2
    (∫ x, ∫ z, ((‖∫ y, port r v F x z y ∂stdGaussian E‖^2 : ℝ) : ℂ)
            ∂stdGaussian E ∂stdGaussian E) =
      ∫ x, ∫ y, twoPort k F x y ∂stdGaussian E ∂stdGaussian E := by
  dsimp only
  let k := (1+r^2)/2
  let q := Real.sqrt (1/2 : ℝ)
  let A : BKLMGaussianSmoothing.Seeds E →L[ℝ] E × E :=
    BKLMGaussianSmoothing.mix (q*r) q (q*v) 0 (q*r) q 0 (q*v)
  let B : BKLMGaussianSmoothing.Seeds E →L[ℝ] E × E :=
    BKLMGaussianSmoothing.mix 1 0 0 0 k (Real.sqrt (1-k^2)) 0 0
  let G : E × E → ℂ := fun p => F p.1 * conj (F p.2)
  let μ := BKLMGaussianSmoothing.law E
  have hG : Measurable G := by
    change Measurable (fun p : E × E => F p.1 * conj (F p.2))
    fun_prop
  have ha : (fun w => G (A w)) = replica r v F := by
    funext w
    simp only [A, BKLMGaussianSmoothing.mix_apply, zero_smul, add_zero, G, replica, port, q]
  have hb : (fun w => G (B w)) = fun w => twoPort k F w.1 w.2.1 := by
    funext w
    simp only [B, BKLMGaussianSmoothing.mix_apply, zero_smul, add_zero, one_smul, G, twoPort]
  have hl : μ.map A = μ.map B := BKLMGaussianSmoothing.left_refresh_law r v hrv
  have iA : Integrable G (μ.map A) := by
    apply (integrable_map_measure hG.aestronglyMeasurable A.measurable.aemeasurable).mpr
    change Integrable (fun w => G (A w)) μ
    rw [ha]
    exact hF
  have iB : Integrable (fun w => G (B w)) μ :=
    (integrable_map_measure hG.aestronglyMeasurable B.measurable.aemeasurable).mp (hl ▸ iA)
  rw [← replica_integral r v F hF, ← ha, ← integral_map A.measurable.aemeasurable
    hG.aestronglyMeasurable, hl, integral_map B.measurable.aemeasurable hG.aestronglyMeasurable, hb]
  let γ := stdGaussian E
  change (∫ w, twoPort k F w.1 w.2.1 ∂γ.prod (γ.prod (γ.prod γ))) = _
  rw [integral_prod _ (hb ▸ iB)]
  apply integral_congr_ae
  filter_upwards [(hb ▸ iB).prod_right_ae] with x hx
  rw [integral_prod _ hx]
  simp [k]

#print axioms replica_integral
#print axioms smoothing_identity

/-- Eases use with unbounded polynomial approximants to the indicator. -/
theorem replica_integrable_of_memLp (r v : ℝ) (hrv : r^2+v^2=1) {F : E → ℂ}
    (hm : Measurable F) (hF : MemLp F 2 (stdGaussian E)) :
    Integrable (replica r v F) (BKLMGaussianSmoothing.law E) := by
  let q := Real.sqrt (1/2 : ℝ)
  let μ := BKLMGaussianSmoothing.law E
  let A : BKLMGaussianSmoothing.Seeds E →L[ℝ] E := BKLMGaussianSmoothing.row (q*r) q (q*v) 0
  let B : BKLMGaussianSmoothing.Seeds E →L[ℝ] E := BKLMGaussianSmoothing.row (q*r) q 0 (q*v)
  have hq : q^2 = (1/2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hA : μ.map A = stdGaussian E := by
    apply BKLMGaussianSmoothing.row_std
    rw [mul_pow, mul_pow, hq]
    nlinarith
  have hB : μ.map B = stdGaussian E := by
    apply BKLMGaussianSmoothing.row_std
    rw [mul_pow, mul_pow, hq]
    nlinarith
  have lA : MemLp (F ∘ A) 2 μ := (hA.symm ▸ hF).comp_of_map A.measurable.aemeasurable
  have lB : MemLp (F ∘ B) 2 μ := (hB.symm ▸ hF).comp_of_map B.measurable.aemeasurable
  have lC : MemLp (fun w => conj (F (B w))) 2 μ :=
    lB.of_le (by apply Measurable.aestronglyMeasurable; fun_prop)
      (Filter.Eventually.of_forall (fun w => by simp))
  have h := lA.integrable_mul lC
  have hrep : (fun w => (F ∘ A) w * conj (F (B w))) = replica r v F := by
    funext z
    simp only [Function.comp_apply, A, B, BKLMGaussianSmoothing.row_apply,
      zero_smul, add_zero, replica, port, q]
  exact hrep ▸ h

theorem smoothing_identity_memLp (r v : ℝ) (hrv : r^2+v^2=1) (F : E → ℂ)
    (hm : Measurable F) (hF : MemLp F 2 (stdGaussian E)) :
    let k := (1+r^2)/2
    (∫ x, ∫ z, ((‖∫ y, port r v F x z y ∂stdGaussian E‖^2 : ℝ) : ℂ)
            ∂stdGaussian E ∂stdGaussian E) =
      ∫ x, ∫ y, twoPort k F x y ∂stdGaussian E ∂stdGaussian E :=
  smoothing_identity r v hrv F hm (replica_integrable_of_memLp r v hrv hm hF)

#print axioms replica_integrable_of_memLp
#print axioms smoothing_identity_memLp
end BKLMRefreshIntegral
