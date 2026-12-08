module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section


namespace BKLMSmoothingCutoff

/-- A one-variable diagonal smoothing bound has a finite cutoff that depends
only on the smoothing parameter and lower bound, not the dimension. -/
theorem uniform_cutoff (k δ : ℝ) (hk : 0 ≤ k) (hk1 : k < 1) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → Summable a →
      (∑' n, a n) ≤ 1 → δ ≤ (∑' n, k^n * a n) →
      δ/2 ≤ ∑ n ∈ Finset.range N, a n := by
  have hT := tendsto_pow_atTop_nhds_zero_of_lt_one hk hk1
  have he : ∀ᶠ n : ℕ in Filter.atTop, k^n < δ/2 :=
    hT.eventually (gt_mem_nhds (by linarith : (0:ℝ) < δ/2))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  refine ⟨N, ?_⟩
  intro a ha hsa ham hm
  have small (m : ℕ) : k^m * a m ≤ a m :=
    mul_le_of_le_one_left (ha m) (pow_le_one₀ hk hk1.le)
  have hs : Summable (fun m => k^m*a m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (pow_nonneg hk _) (ha m)) small hsa
  have hat : Summable (fun m => a (m+N)) := (summable_nat_add_iff N).mpr hsa
  have hst : Summable (fun m => k^(m+N)*a (m+N)) := (summable_nat_add_iff N).mpr hs
  have htail : (∑' m, k^(m+N)*a (m+N)) ≤ k^N * (∑' m, a (m+N)) := by
    rw [← tsum_mul_left]
    apply hst.tsum_le_tsum _ (hat.mul_left _)
    intro m
    have hp : k^(m+N) ≤ k^N := by
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_nonneg hk _) (pow_le_one₀ hk hk1.le)
    exact mul_le_mul_of_nonneg_right hp (ha _)
  have ht : (∑' m, a (m+N)) ≤ 1 := by
    have h := hsa.sum_add_tsum_nat_add N
    have hn : 0 ≤ ∑ m ∈ Finset.range N, a m := Finset.sum_nonneg (fun m _ => ha m)
    linarith
  have hhead :
      (∑ m ∈ Finset.range N, k^m*a m) ≤ ∑ m ∈ Finset.range N, a m :=
    Finset.sum_le_sum (fun m _ => small m)
  have hh := hs.sum_add_tsum_nat_add N
  have ht' := mul_le_mul_of_nonneg_left ht (pow_nonneg hk N)
  linarith [hN N le_rfl]

#print axioms uniform_cutoff
end BKLMSmoothingCutoff
