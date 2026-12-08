module

public import BKLMGaussianPath
public import BKLMJointPhaseRefresh

@[expose] public section


open MeasureTheory ProbabilityTheory
namespace BKLMConditionalMehler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
local notation "γ" => stdGaussian E

noncomputable def smooth (r s : ℝ) (h : E → ℂ) (x : E) : ℂ :=
  ∫ y, h (r • x + s • y) ∂γ

theorem ae_integrable_refresh (r s : ℝ) (hrs : r^2+s^2=1) {h : E → ℂ} (hh : MemLp h 2 γ) :
    ∀ᵐ x ∂γ, Integrable (fun y => h (r • x + s • y)) γ := by
  let W := BKLMJointPhaseRefresh.refresh (E := E) r s
  have hl := BKLMJointPhaseRefresh.refresh_law (E := E) r s hrs
  have hp : MemLp (h ∘ W) 2 (Measure.prod γ γ) := (hl.symm ▸ hh).comp_of_map W.measurable.aemeasurable
  exact (hp.integrable (by norm_num)).prod_right_ae

theorem memLp_smooth (r s : ℝ) (hrs : r^2+s^2=1) {h : E → ℂ} (hm : Measurable h)
    (hh : MemLp h 2 γ) : MemLp (smooth r s h) 2 γ := by
  let W := BKLMJointPhaseRefresh.refresh (E := E) r s
  have hl := BKLMJointPhaseRefresh.refresh_law (E := E) r s hrs
  have hp : MemLp (h ∘ W) 2 (Measure.prod γ γ) := (hl.symm ▸ hh).comp_of_map W.measurable.aemeasurable
  have h2 := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).1 hp
  have hS : Measurable (smooth r s h) := by
    unfold smooth
    exact (hm.comp W.measurable).stronglyMeasurable.integral_prod_right'.measurable
  apply (memLp_two_iff_integrable_sq_norm hS.aestronglyMeasurable).2
  refine h2.integral_prod_left.mono' (hS.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_integrable_refresh r s hrs hh, h2.prod_right_ae] with x h1' h2'
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [smooth, W, Function.comp_apply, BKLMJointPhaseRefresh.refresh_apply, probReal_univ, one_mul] using
    BKLMGaussianPath.sq_norm_integral_le h1' h2' (by simp)

theorem enough_mass (r s : ℝ) (hrs : r^2+s^2=1) {h : E → ℂ} (hm : Measurable h)
    (hh : MemLp h 2 γ) (hmass : (∫ x, ‖h x‖^2 ∂γ) = 1)
    (hclose : (∫ x, ‖smooth r s h x - h x‖^2 ∂γ) ≤ 1/4) :
    (1/4 : ℝ) ≤ ∫ x, ‖smooth r s h x‖^2 ∂γ := by
  have hw := memLp_smooth r s hrs hm hh
  have hz := hw.sub hh
  have hw2 := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  have hz2 := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).1 hz
  have hh2 := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have he (x : E) : ‖h x‖^2 ≤ 2 * (‖smooth r s h x‖^2 + ‖smooth r s h x-h x‖^2) := by
    have hle := norm_sub_le (smooth r s h x) (smooth r s h x-h x)
    have hEq : smooth r s h x - (smooth r s h x - h x) = h x := by abel
    rw [hEq] at hle
    have hle := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [sq_nonneg (‖smooth r s h x‖ - ‖smooth r s h x - h x‖)]
  have Hle := integral_mono hh2 ((hw2.add hz2).const_mul 2) he
  rw [integral_const_mul] at Hle
  change (∫ x, ‖h x‖^2 ∂γ) ≤ 2 * ∫ x, ‖smooth r s h x‖^2 + ‖(smooth r s h - h) x‖^2 ∂γ at Hle
  rw [integral_add hw2 hz2, hmass] at Hle
  simp only [Pi.sub_apply] at Hle
  linarith

#print axioms memLp_smooth
#print axioms enough_mass
end BKLMConditionalMehler
