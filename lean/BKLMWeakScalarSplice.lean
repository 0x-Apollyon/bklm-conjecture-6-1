module

public import BKLMScalarLimitEstimates

@[expose] public section


open Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace BKLMWeakScalarSplice
open BKLMScalarTransfer BKLMTripleLpContinuity BKLMScalarLimitEstimates BKLMVariationalApprox

variable {I X Y S W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace W]
variable {μ : Measure X} {τ : Measure Y} {ν : Measure S} {η : Measure W}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]

theorem L2_sq_le_abs (u v : Lp ℝ 2 τ)
    (hu : ∀ᵐ x ∂τ, u x ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ᵐ x ∂τ, v x ∈ Set.Icc (0 : ℝ) 1) :
    ‖u-v‖^2 ≤ ∫ x, |u x-v x| ∂τ := by
  change loss u v ≤ _
  rw [loss_eq_integral]
  have hu' := (Lp.memLp u).sub (Lp.memLp v)
  apply integral_mono_ae hu'.integrable_sq (hu'.integrable (by norm_num)).abs
  filter_upwards [hu,hv] with x hx hy
  have h : |u x-v x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  change (u x-v x)^2 ≤ |u x-v x|
  rw [← sq_abs (u x-v x),pow_two]
  exact mul_le_of_le_one_right (abs_nonneg _) h

theorem abs_diff_le_norm (u v : Lp ℝ 2 μ) :
    (∫ x, |u x-v x| ∂μ) ≤ ‖u-v‖ := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_norm_le_L2 (u-v))
  filter_upwards [Lp.coeFn_sub u v] with x hx
  rw [Real.norm_eq_abs,hx,Pi.sub_apply]

variable {E G : I → Type*} [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (G i)]
variable {γ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (γ i)]
variable {γ₃ : ∀ i, Measure (G i)} [∀ i, IsProbabilityMeasure (γ₃ i)]

theorem from_weak_tests (U : Ultrafilter I)
    (ρ : ∀ i, Fin 3 → G i → E i) (hρ : ∀ i j, MeasurePreserving (ρ i j) (γ₃ i) (γ i))
    (π : Fin 3 → S → Y) (hπ : ∀ j, MeasurePreserving (π j) ν τ)
    (σ : Fin 3 → W → X) (hσ : ∀ j, MeasurePreserving (σ j) η μ)
    (A B : ℕ → ∀ i, E i → ℝ) (hA : ∀ n i, Measurable (A n i)) (hB : ∀ n i, Measurable (B n i))
    (hA' : ∀ n i x, A n i x ∈ Set.Icc 0 1) (hB' : ∀ n i x, B n i x ∈ Set.Icc 0 1)
    (a : ℕ → Lp ℝ 2 μ) (b : ℕ → Lp ℝ 2 τ) (g : Lp ℝ 2 μ)
    (ha : Tendsto a atTop (𝓝 g))
    (ha0 : ∀ n, ∀ᵐ x ∂μ, a n x ∈ Set.Icc 0 1)
    (hb0 : ∀ n, ∀ᵐ x ∂τ, b n x ∈ Set.Icc 0 1)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hh : ∀ n, ∀ᶠ i in (U : Filter I), (∫ x, |A n i x-B n i x| ∂γ i) ≤ e n)
    (hma : ∀ n, Tendsto (fun i => ∫ x, A n i x ∂γ i) (U : Filter I) (𝓝 (∫ x, a n x ∂μ)))
    (hmb : ∀ n, Tendsto (fun i => ∫ x, B n i x ∂γ i) (U : Filter I) (𝓝 (∫ x, b n x ∂τ)))
    (hta : ∀ n, Tendsto (fun i => ∫ x, read (ρ i) (A n i) x ∂γ₃ i)
      (U : Filter I) (𝓝 (∫ x, read σ (a n) x ∂η)))
    (htb : ∀ n, Tendsto (fun i => ∫ x, read (ρ i) (B n i) x ∂γ₃ i)
      (U : Filter I) (𝓝 (∫ x, read π (b n) x ∂ν)))
    (hpa : ∀ n k, Tendsto (fun i => ∫ x, |A n i x-A k i x| ∂γ i)
      (U : Filter I) (𝓝 (∫ x, |a n x-a k x| ∂μ)))
    (hpb : ∀ n k, Tendsto (fun i => ∫ x, |B n i x-B k i x| ∂γ i)
      (U : Filter I) (𝓝 (∫ x, |b n x-b k x| ∂τ))) :
    ∃ h : Lp ℝ 2 τ, (∀ᵐ x ∂τ, h x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ x, h x ∂τ) = (∫ x,g x ∂μ) ∧
      (∫ x, read π h x ∂ν) = (∫ x, read σ g x ∂η) := by
  have hg0 := ae_mem_of_L2_tendsto a g ha ha0
  have hd : Tendsto (fun n => ‖a n-g‖) atTop (𝓝 0) := by
    simpa using (ha.sub (tendsto_const_nhds (x := g))).norm
  have hd3 : Tendsto (fun n => 3 * ‖a n-g‖) atTop (𝓝 0) := by
    simpa using hd.const_mul (3 : ℝ)
  have hm : Tendsto (fun n => ∫ x, a n x ∂μ) atTop (𝓝 (∫ x,g x ∂μ)) :=
    tends_estimate _ hd tendsto_const_nhds (fun n => mean_control (a n) g)
  have ht : Tendsto (fun n => ∫ x, read σ (a n) x ∂η) atTop (𝓝 (∫ x,read σ g x ∂η)) :=
    tends_estimate _ hd3 tendsto_const_nhds (fun n => triple_control σ hσ (a n) g (ha0 n) hg0)
  refine exists_limit π hπ a b e he ha.cauchySeq hb0 ?_ _ _ _ _ hm ht ?_ ?_
  · intro n k
    have h := le_of_tendsto_of_tendsto (hpb n k)
      (((hpa n k).add (tendsto_const_nhds (x := e n))).add (tendsto_const_nhds (x := e k)))
      (by
        filter_upwards [hh n,hh k] with i h1 h2
        exact (abs_pair_test (A n i) (B n i) (A k i) (B k i)
          (hA n i) (hB n i) (hA k i) (hB k i) (hA' n i) (hB' n i) (hA' k i) (hB' k i)).trans
          (add_le_add (add_le_add_right h1 _) h2))
    exact (L2_sq_le_abs (b n) (b k) (hb0 n) (hb0 k)).trans
      (h.trans (add_le_add_left (add_le_add_left (abs_diff_le_norm (a n) (a k)) _) _))
  · intro n
    apply le_of_tendsto ((hmb n).sub (hma n)).abs
    filter_upwards [hh n] with i hi
    exact (abs_sub_comm _ _).trans_le ((abs_mean_test (A n i) (B n i)
      (hA n i) (hB n i) (hA' n i) (hB' n i)).trans hi)
  · intro n
    apply le_of_tendsto ((htb n).sub (hta n)).abs
    filter_upwards [hh n] with i hi
    exact (abs_sub_comm _ _).trans_le ((abs_triple_test (ρ i) (hρ i) (A n i) (B n i)
      (hA n i) (hB n i) (hA' n i) (hB' n i)).trans (mul_le_mul_of_nonneg_left hi (by norm_num)))

#print axioms from_weak_tests
end BKLMWeakScalarSplice
