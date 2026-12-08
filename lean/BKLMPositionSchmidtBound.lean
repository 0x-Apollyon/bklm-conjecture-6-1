module

public import BKLMRectangleL2

@[expose] public section


open MeasureTheory
open scoped BigOperators ComplexConjugate
noncomputable section
namespace BKLMPositionSchmidtBound

variable {X : Type*} [MeasurableSpace X]

theorem section_bound (μ : Measure X) {f g : X → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hn : (∫ x, ‖g x‖^2 ∂μ) = 1) :
    ‖∫ x, f x * conj (g x) ∂μ‖^2 ≤ ∫ x, ‖f x‖^2 ∂μ := by
  have hc (x : X) : ‖f x * conj (g x)‖ = ‖f x‖ * ‖g x‖ := by simp
  have h1 : ‖∫ x, f x * conj (g x) ∂μ‖ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    simpa only [hc] using norm_integral_le_integral_norm (μ := μ) (fun x => f x * conj (g x))
  have h2 := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := f) (g := g) (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two, hn, Real.one_rpow, mul_one] at h2
  have h := h1.trans (h2.trans_eq (Real.sqrt_eq_rpow _).symm)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
    (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _))

/-- If a normalized section is a Takagi vector, multiplying both sides by
an arbitrary measurable first-port multiplier and applying section
Cauchy–Schwarz transfers the weighted kernel bound without a dimension
factor. -/
theorem schmidt_position_bound (μ : Measure X) [SigmaFinite μ] (K : X × X → ℂ)
    (g m : X → ℂ) (ell : ℝ) (hell : 0 < ell)
    (hg : MemLp g 2 μ) (hm : AEStronglyMeasurable m μ)
    (hn : (∫ x, ‖g x‖^2 ∂μ) = 1)
    (hk : ∀ x, MemLp (fun y => K (x,y)) 2 μ)
    (he : ∀ x, (ell : ℂ) * g x = ∫ y, K (x,y) * conj (g y) ∂μ)
    (hi : Integrable (fun p : X × X => ‖m p.1‖^2 * ‖K p‖^2) (μ.prod μ)) :
    Integrable (fun x => ‖m x * g x‖^2) μ ∧
      ell^2 * (∫ x, ‖m x * g x‖^2 ∂μ) ≤
        ∫ p : X × X, ‖m p.1‖^2 * ‖K p‖^2 ∂μ.prod μ := by
  let F : X × X → ℝ := fun p => ‖m p.1‖^2 * ‖K p‖^2
  let U : X → ℝ := fun x => ∫ y, F (x,y) ∂μ
  let G : X → ℝ := fun x => ‖m x * g x‖^2
  have hU : Integrable U μ := hi.integral_prod_left
  have hG : AEStronglyMeasurable G μ := (hm.mul hg.aestronglyMeasurable).norm.pow _
  have hp (x : X) : ell^2 * G x ≤ U x := by
    have h := section_bound μ (hk x) hg hn
    rw [← he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hell.le, mul_pow] at h
    unfold U G F
    change ell^2 * ‖m x * g x‖^2 ≤ ∫ y, ‖m x‖^2 * ‖K (x,y)‖^2 ∂μ
    rw [norm_mul, mul_pow, integral_const_mul]
    calc
      _ = ‖m x‖^2 * (ell^2 * ‖g x‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hiG : Integrable G μ := by
    apply (hU.const_mul (ell^2)⁻¹).mono' hG
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ = (ell^2)⁻¹ * (ell^2 * G x) := by field_simp; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp x) (by positivity)
  refine ⟨hiG,?_⟩
  rw [integral_prod F hi, ← integral_const_mul]
  exact integral_mono (hiG.const_mul _) hU hp

#print axioms section_bound
#print axioms schmidt_position_bound
end BKLMPositionSchmidtBound
