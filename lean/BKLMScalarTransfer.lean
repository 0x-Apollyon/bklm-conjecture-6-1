module

public import BKLMCharacteristicObservable

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace BKLMScalarTransfer
open BKLMTripleLpContinuity BKLMVariationalApprox
variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
variable {μ : Measure X} {τ : Measure Y} {ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] in
theorem scalar_cauchy (a : ℕ → Lp ℝ 2 μ) (b : ℕ → Lp ℝ 2 τ)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (ha : CauchySeq a)
    (hb : ∀ n k, ‖b n-b k‖^2 ≤ ‖a n-a k‖+e n+e k) :
    CauchySeq b := by
  rw [Metric.cauchySeq_iff] at ha ⊢
  intro δ hδ
  have hpos : 0 < δ^2/4 := by positivity
  obtain ⟨N,hN⟩ := ha (δ^2/4) hpos
  obtain ⟨M,hM⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds hpos))
  refine ⟨max N M,fun n hn k hk => ?_⟩
  have h1 := hN n ((le_max_left _ _).trans hn) k ((le_max_left _ _).trans hk)
  have h2 := hM n ((le_max_right _ _).trans hn)
  have h3 := hM k ((le_max_right _ _).trans hk)
  rw [dist_eq_norm] at h1 ⊢
  have h : ‖b n-b k‖^2 < δ^2 := by linarith [hb n k]
  exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp h

theorem mean_control (u v : Lp ℝ 2 τ) :
    |(∫ x, u x ∂τ)-(∫ x, v x ∂τ)| ≤ ‖u-v‖ := by
  have hu : Integrable u τ := (Lp.memLp u).integrable (by norm_num)
  have hv : Integrable v τ := (Lp.memLp v).integrable (by norm_num)
  rw [← integral_sub hu hv,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_norm_le_L2 (u-v))
  filter_upwards [Lp.coeFn_sub u v] with x hx
  exact congrArg norm hx.symm

theorem tends_estimate {F G : ℕ → ℝ} {L : ℝ} (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (hF : Tendsto F atTop (𝓝 L))
    (h : ∀ n, |G n-F n| ≤ e n) : Tendsto G atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hF ⊢
  intro δ hδ
  filter_upwards [hF (δ/2) (by positivity),he.eventually (gt_mem_nhds (show 0 < δ/2 by positivity))]
    with n hn hn'
  calc
    dist (G n) L ≤ dist (G n) (F n) + dist (F n) L := dist_triangle _ _ _
    _ < δ := by rw [Real.dist_eq (G n) (F n)]; linarith [h n]

omit [IsProbabilityMeasure μ] in
/-- Transfer only scalar observables. No equality of entire feature laws is assumed. -/
theorem exists_limit (π : Fin 3 → Ω → Y) (hπ : ∀ j, MeasurePreserving (π j) ν τ)
    (a : ℕ → Lp ℝ 2 μ) (b : ℕ → Lp ℝ 2 τ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (ha : CauchySeq a)
    (hb0 : ∀ n, ∀ᵐ x ∂τ, b n x ∈ Set.Icc (0 : ℝ) 1)
    (hpair : ∀ n k, ‖b n-b k‖^2 ≤ ‖a n-a k‖+e n+e k)
    (m t : ℝ) (mA tA : ℕ → ℝ)
    (hm : Tendsto mA atTop (𝓝 m)) (ht : Tendsto tA atTop (𝓝 t))
    (hmB : ∀ n, |(∫ x, b n x ∂τ)-mA n| ≤ e n)
    (htB : ∀ n, |(∫ p, read π (b n) p ∂ν)-tA n| ≤ 3*e n) :
    ∃ g : Lp ℝ 2 τ, (∀ᵐ x ∂τ, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ x, g x ∂τ) = m ∧ (∫ p, read π g p ∂ν) = t := by
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete (scalar_cauchy a b e he ha hpair)
  have hg0 := ae_mem_of_L2_tendsto b g hg hb0
  have hd : Tendsto (fun n => ‖b n-g‖) atTop (𝓝 0) := by
    simpa using (hg.sub (tendsto_const_nhds (x := g))).norm
  have hm' : Tendsto (fun n => ∫ x, b n x ∂τ) atTop (𝓝 (∫ x,g x ∂τ)) :=
    tends_estimate _ hd tendsto_const_nhds (fun n => mean_control (b n) g)
  have hd3 : Tendsto (fun n => 3 * ‖b n-g‖) atTop (𝓝 0) := by
    simpa using hd.const_mul (3 : ℝ)
  have ht' : Tendsto (fun n => ∫ p, read π (b n) p ∂ν) atTop (𝓝 (∫ p,read π g p ∂ν)) :=
    tends_estimate _ hd3 tendsto_const_nhds (fun n => triple_control π hπ (b n) g (hb0 n) hg0)
  have he3 : Tendsto (fun n => 3*e n) atTop (𝓝 0) := by simpa using he.const_mul (3 : ℝ)
  exact ⟨g,hg0,tendsto_nhds_unique hm' (tends_estimate e he hm hmB),
    tendsto_nhds_unique ht' (tends_estimate _ he3 ht htB)⟩

#print axioms scalar_cauchy
#print axioms exists_limit
end BKLMScalarTransfer
