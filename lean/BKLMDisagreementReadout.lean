module

public import BKLMWeakDisagreement
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section


open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace BKLMDisagreementReadout

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}

/-- Approximations in bounded disagreement on a common law give a
measurable readout of the primitive observation alone. -/
theorem exists_readout (obs : X → Y) (hobs : Measurable obs)
    (f : X → ℝ) (hf : Measurable f) (P : ℕ → Y → ℝ) (hP : ∀ n, Measurable (P n))
    (hdisc : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (min 1 |P n (obs x) - f x|) ∂μ)
      atTop (𝓝 0)) :
    ∃ g : Y → ℝ, Measurable g ∧ (∀ᵐ x ∂μ, g (obs x) = f x) := by
  let H (n : ℕ) (x : X) := ENNReal.ofReal (min 1 |P n (obs x) - f x|)
  have hH (n : ℕ) : Measurable (H n) :=
    (measurable_const.min (((hP n).comp hobs).sub hf).abs).ennreal_ofReal
  have hconv : TendstoInMeasure μ (fun n x => P n (obs x)) atTop f := by
    rw [tendstoInMeasure_iff_dist]
    intro ε he
    let a := ENNReal.ofReal (min 1 ε)
    have ha : a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (lt_min (by norm_num) he))
    have haf : a ≠ ∞ := ENNReal.ofReal_ne_top
    have hm (n : ℕ) :
        μ {x | ε ≤ dist (P n (obs x)) (f x)} ≤ (∫⁻ x, H n x ∂μ) / a := by
      refine (measure_mono ?_).trans (meas_ge_le_lintegral_div (hH n).aemeasurable ha haf)
      intro x hx
      refine ENNReal.ofReal_le_ofReal (min_le_min_left 1 ?_)
      simpa only [Set.mem_ofPred_eq, Real.dist_eq] using hx
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => bot_le) hm
    have ht := (ENNReal.Tendsto.div_const hdisc (Or.inr ha))
    change Tendsto (fun n => (∫⁻ x, H n x ∂μ) / a) atTop (𝓝 (0 : ℝ≥0∞))
    simpa only [H, ENNReal.zero_div] using ht
  obtain ⟨ns,_,hns⟩ := hconv.exists_seq_tendsto_ae
  let ν := μ.map obs
  have hν : ∀ᵐ y ∂ν, ∃ z : ℝ, Tendsto (fun n => P (ns n) y) atTop (𝓝 z) := by
    rw [ae_map_iff hobs.aemeasurable]
    · exact hns.mono fun x hx => ⟨f x,hx⟩
    · exact measurableSet_exists_tendsto (fun n => hP (ns n))
  obtain ⟨g,hg,hlim⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (hP (ns n)).aemeasurable) hν
  have hh : ∀ᵐ x ∂μ, Tendsto (fun n => P (ns n) (obs x)) atTop (𝓝 (g (obs x))) := by
    exact ae_of_ae_map hobs.aemeasurable hlim
  exact ⟨g,hg,(hh.and hns).mono fun _ h => tendsto_nhds_unique h.1 h.2⟩

#print axioms exists_readout
end BKLMDisagreementReadout
