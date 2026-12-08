module

public import BKLMGradientProperL1

@[expose] public section


open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace BKLMFiniteSteinError
variable {I A : Type*} [Fintype A]
variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
variable (μ : ∀ i, Measure (Ω i))

/-- Finite sums of centered contraction errors inherit the actual L¹
convergence, with no independence assumptions between the summands. -/
theorem sum_limit (w : A → ℝ) (g : ∀ i, A → Ω i → ℝ) {F : Filter I}
    (hg : ∀ i j, Integrable (g i j) (μ i)) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hlim : ∀ j, Tendsto
      (fun i => ∫ x, ‖g i j x - (∫ y, g i j y ∂μ i)‖ ∂μ i) F (𝓝 0)) :
    Tendsto
      (fun i => ∫ x, ‖(∑ j, w j*g i j x) - (∫ y, ∑ j, w j*g i j y ∂μ i)‖ ∂μ i)
      F (𝓝 0) := by
  have htop : Tendsto (fun i => ∑ j, ‖w j‖*(∫ x, ‖g i j x - (∫ y, g i j y ∂μ i)‖ ∂μ i))
      F (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset A) (fun j _ =>
      tendsto_const_nhds.mul (hlim j))
  apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _ htop
  intro i
  let _ : IsProbabilityMeasure (μ i) := hμ i
  have hE : (∫ y, ∑ j, w j*g i j y ∂μ i) = ∑ j, w j*(∫ y, g i j y ∂μ i) := by
    rw [integral_finsetSum _ (fun j _ => (hg i j).const_mul _)]
    simp_rw [integral_const_mul]
  rw [hE]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  have hi (j : A) : Integrable (fun x => w j*(g i j x-(∫ y, g i j y ∂μ i))) (μ i) :=
    ((hg i j).sub (integrable_const _)).const_mul _
  have hright (j : A) : Integrable (fun x => ‖w j‖*‖g i j x-(∫ y, g i j y ∂μ i)‖) (μ i) :=
    ((hg i j).sub (integrable_const _)).norm.const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => hright j)]
  apply integral_mono ((integrable_finsetSum _ (fun j _ => hi j)).norm)
      (integrable_finsetSum _ (fun j _ => hright j))
  intro x
  simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset A)
    (fun j => w j*(g i j x-(∫ y, g i j y ∂μ i)))

#print axioms sum_limit
end BKLMFiniteSteinError
