module

public import BKLMScalarTransfer

@[expose] public section


open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace BKLMScalarLimitEstimates
open BKLMTripleLpContinuity BKLMFeatureLimitL2
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem abs_mean_le (a b : X → ℝ) (ha : Integrable a μ) (hb : Integrable b μ) :
    |(∫ x, a x ∂μ)-(∫ x, b x ∂μ)| ≤ ∫ x, |a x-b x| ∂μ := by
  rw [← integral_sub ha hb,← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem abs_mean_test (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hA : ∀ x, a x ∈ Set.Icc 0 1) (hB : ∀ x, b x ∈ Set.Icc 0 1) :
    |(∫ x, a x ∂μ)-(∫ x, b x ∂μ)| ≤ ∫ x, |a x-b x| ∂μ :=
  abs_mean_le a b
    ((boundedLp μ a ha hA).integrable (by norm_num))
    ((boundedLp μ b hb hB).integrable (by norm_num))

theorem pointwise_telescope (a b : Fin 3 → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    |a 0*a 1*a 2 - b 0*b 1*b 2| ≤ |a 0-b 0|+|a 1-b 1|+|a 2-b 2| := by
  have h (x y z : ℝ) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
      |x*(y*z)| ≤ |x| := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hy.1 hz.1)]
    exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ hy.2 hz.1 hz.2)
  rw [show a 0*a 1*a 2 - b 0*b 1*b 2 =
    (a 0-b 0)*(a 1*a 2)+(a 1-b 1)*(b 0*a 2)+(a 2-b 2)*(b 0*b 1) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (h _ _ _ (ha 1) (ha 2)) (h _ _ _ (hb 0) (ha 2)))) (h _ _ _ (hb 0) (hb 1)))

theorem abs_triple_test (π : Fin 3 → Y → X) (hπ : ∀ j, MeasurePreserving (π j) ν μ)
    (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hA : ∀ x, a x ∈ Set.Icc 0 1) (hB : ∀ x, b x ∈ Set.Icc 0 1) :
    |(∫ x, read π a x ∂ν)-(∫ x, read π b x ∂ν)| ≤ 3*(∫ x, |a x-b x| ∂μ) := by
  apply (abs_mean_le (read π a) (read π b) (integrable_read π hπ ha (.of_forall hA))
    (integrable_read π hπ hb (.of_forall hB))).trans
  let d := fun x => |a x-b x|
  have hm : Measurable d := (ha.sub hb).abs
  have hd : Integrable d μ := ((boundedLp μ a ha hA).sub
    (boundedLp μ b hb hB)).integrable (by norm_num) |>.abs
  have hi (j : Fin 3) : Integrable (fun x => d (π j x)) ν :=
    (show Integrable d (ν.map (π j)) by rw [(hπ j).map_eq]; exact hd).comp_measurable (hπ j).measurable
  have he (j : Fin 3) : (∫ x, d (π j x) ∂ν) = ∫ x, d x ∂μ := by
    rw [← (hπ j).map_eq,integral_map (hπ j).measurable.aemeasurable hm.aestronglyMeasurable]
  calc
    _ ≤ ∫ x, d (π 0 x)+d (π 1 x)+d (π 2 x) ∂ν := by
      apply integral_mono (((integrable_read π hπ ha (.of_forall hA)).sub
        (integrable_read π hπ hb (.of_forall hB))).abs) (((hi 0).add (hi 1)).add (hi 2))
      intro x
      exact pointwise_telescope (fun j => a (π j x)) (fun j => b (π j x))
        (fun j => hA _) (fun j => hB _)
    _ = _ := by
      have h1 := integral_add ((hi 0).add (hi 1)) (hi 2)
      have h2 := integral_add (hi 0) (hi 1)
      simp only [Pi.add_apply] at h1
      rw [h1,h2,he,he,he]
      ring

theorem abs_pair_test (a b c d : X → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (hA : ∀ x, a x ∈ Set.Icc 0 1) (hB : ∀ x, b x ∈ Set.Icc 0 1)
    (hC : ∀ x, c x ∈ Set.Icc 0 1) (hD : ∀ x, d x ∈ Set.Icc 0 1) :
    (∫ x, |b x-d x| ∂μ) ≤
      (∫ x, |a x-c x| ∂μ)+(∫ x, |a x-b x| ∂μ)+(∫ x, |c x-d x| ∂μ) := by
  have hi {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
      (hu' : ∀ x, u x ∈ Set.Icc 0 1) (hv' : ∀ x, v x ∈ Set.Icc 0 1) :
      Integrable (fun x => |u x-v x|) μ :=
    ((boundedLp μ u hu hu').sub (boundedLp μ v hv hv')).integrable (by norm_num) |>.abs
  have h1 := integral_add ((hi ha hc hA hC).add (hi ha hb hA hB)) (hi hc hd hC hD)
  have h2 := integral_add (hi ha hc hA hC) (hi ha hb hA hB)
  simp only [Pi.add_apply] at h1
  rw [← h2,← h1]
  apply integral_mono (hi hb hd hB hD) (((hi ha hc hA hC).add (hi ha hb hA hB)).add (hi hc hd hC hD))
  intro x
  simp only [Pi.add_apply]
  have h := abs_add_le (b x-c x) (c x-d x)
  rw [show b x-c x+(c x-d x)=b x-d x by ring] at h
  have h' := abs_add_le (b x-a x) (a x-c x)
  rw [show b x-a x+(a x-c x)=b x-c x by ring, abs_sub_comm (b x) (a x)] at h'
  linarith

#print axioms abs_triple_test
#print axioms abs_pair_test
end BKLMScalarLimitEstimates
