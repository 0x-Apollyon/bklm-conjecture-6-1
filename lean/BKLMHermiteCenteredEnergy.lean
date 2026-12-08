module

public import BKLMHermiteGradeProjection

@[expose] public section


open MeasureTheory ProbabilityTheory
noncomputable section
namespace BKLMHermiteCenteredEnergy
open BKLMHermiteGradeProjection BKLMHermiteTensor BKLMHermiteComplete BKLMHermiteMehler
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

omit [DecidableEq ι] in
theorem series_energy (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    (∫ x : V, (series t c x.ofLp)^2 ∂γ) =
      ∑ z ∈ t, (c z)^2 * ∏ i, ((z i).factorial : ℝ) := by
  have hc : Continuous (series t c) := by
    unfold series
    exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_mode a)
  rw [← map_pi_eq_stdGaussian,
    integral_map (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → V)).aemeasurable]
  · simp only [pow_two]
    rw [series_pair]
    apply Finset.sum_congr rfl
    intro a ha
    simp_rw [integral_mode_mul_mode, mul_ite, mul_zero]
    simp [ha]
  · exact ((hc.comp (PiLp.continuous_ofLp _ _)).pow 2).aestronglyMeasurable

omit [DecidableEq ι] in
theorem mode_zero (x : ι → ℝ) : mode 0 x = 1 := by
  simp [mode,H,Polynomial.hermite_zero]

omit [DecidableEq ι] in
theorem series_mean (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    (∫ x : V, series t c x.ofLp ∂γ) = if 0 ∈ t then c 0 else 0 := by
  have hc : Continuous (series t c) := by
    unfold series
    exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_mode a)
  rw [← map_pi_eq_stdGaussian,
    integral_map (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → V)).aemeasurable
      (show Continuous (fun x : V => series t c x.ofLp) from hc.comp (PiLp.continuous_ofLp _ _)).aestronglyMeasurable]
  change (∫ x, series t c x ∂law ι) = _
  have h1 (x : ι → ℝ) : series ({0} : Finset (ι → ℕ)) (fun _ => 1) x = 1 := by simp [series,mode_zero]
  have ht := series_pair t ({0} : Finset (ι → ℕ)) c (fun _ => 1)
  simp_rw [h1,integral_mode_mul_mode] at ht
  simp only [mul_one,Finset.sum_singleton] at ht
  rw [ht]
  have he (a : ι → ℕ) : c a * (if a=0 then ∏ i, ((a i).factorial : ℝ) else 0) =
    if a=0 then c 0 else 0 := by
    split_ifs with h
    · subst a
      simp
    · rw [mul_zero]
  simp_rw [he]
  rw [Finset.sum_ite_eq']

omit [DecidableEq ι] in
theorem centered_energy (D : ℕ) (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ)
    (hD : ∀ a ∈ t, degree a ≤ D) :
    (∫ x : V, (series t c x.ofLp - (∫ y : V, series t c y.ofLp ∂γ))^2 ∂γ) =
      ∑ k ∈ (Finset.range (D+1)).erase 0,
        ∫ x : V, (series (band t k) c x.ofLp)^2 ∂γ := by
  have he (x : V) : series t c x.ofLp - (∫ y : V, series t c y.ofLp ∂γ) =
      series (t.erase 0) c x.ofLp := by
    rw [series_mean]
    by_cases h0 : 0 ∈ t
    · rw [if_pos h0]
      nth_rw 1 [← Finset.insert_erase h0]
      simp [series,Finset.sum_insert,mode_zero]
    · rw [if_neg h0,Finset.erase_eq_of_notMem h0,sub_zero]
  simp_rw [he, series_energy]
  have hm (a : ι → ℕ) : a ∈ t.erase 0 ↔ a ∈ t ∧ degree a ≠ 0 := by
    have hZ : degree a = 0 ↔ a = 0 := by
      rw [degree, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
      simp [funext_iff]
    simp [Finset.mem_erase,hZ,and_comm]
  symm
  rw [show (∑ k ∈ (Finset.range (D+1)).erase 0,
      ∑ z ∈ band t k, (c z)^2 * ∏ i, ((z i).factorial : ℝ)) =
      ∑ k ∈ (Finset.range (D+1)).erase 0,
      ∑ z ∈ (t.erase 0).filter (fun a => degree a = k), (c z)^2 * ∏ i, ((z i).factorial : ℝ) by
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    ext z
    simp only [band,Finset.mem_filter,hm]
    have hn := (Finset.mem_erase.mp hk).1
    constructor
    · rintro ⟨hz,rfl⟩
      exact ⟨⟨hz,hn⟩,rfl⟩
    · rintro ⟨⟨hz,_⟩,he⟩
      exact ⟨hz,he⟩]
  exact Finset.sum_fiberwise_of_maps_to (g := degree) (fun z hz =>
    Finset.mem_erase.mpr ⟨(hm z).mp hz |>.2, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hD z ((hm z).mp hz).1))⟩) _

#print axioms centered_energy
end BKLMHermiteCenteredEnergy
