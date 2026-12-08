module

public import BKLMTakagiSmoothedColumns

@[expose] public section


open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix
noncomputable section
namespace BKLMTakagiSmoothedMass

open BKLMModulatedHermiteDerivative BKLMModulatedHermiteEnergy
open BKLMHermitianRecurse BKLMHermitianCommonVector BKLMConditionalMehler
open BKLMActualHeadObservable BKLMTakagiSmoothedColumns BKLMHeadDerivativeBudget

variable {ι a b : Type*} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] {n : ℕ}
local notation "K" => (ι → Fin n)
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V


def smoothedColumn (r s : ℝ) (U : Matrix K K ℂ) (ξ : ι → ℝ) (k : K) :=
  smooth r s (observable ξ (BKLMTakagiSmoothedColumns.col U k))

theorem head_pointwise (r s : ℝ) (hrs : r^2+s^2=1)
    (U : unitary (Matrix K K ℂ)) (L : K → ℝ) (ξ : ι → ℝ)
    (e : a ⊕ b ≃ K) (v : a → ℂ) (hv : vecSq v = 1)
    (α : ℝ) (hα : 0 ≤ α) (hL : ∀ i : a, α ≤ L (e (Sum.inl i))) :
    ∀ᵐ x ∂γ,
      α^2 * ‖smooth r s (observable ξ (coefficients (↑U) e v)) x‖^2 ≤
        (∑ k, (L k)^2 * ‖smoothedColumn r s (↑U : Matrix K K ℂ) ξ k x‖^2) := by
  let H := smooth r s (observable ξ (coefficients (↑U) e v))
  let W := smoothedColumn r s (↑U : Matrix K K ℂ) ξ
  change ∀ᵐ x ∂γ, α^2 * ‖H x‖^2 ≤ (∑ k, (L k)^2 * ‖W k x‖^2)
  have hcoeff : (∑ i : a, ‖v i‖^2) ≤ 1 := by
    simp only [Complex.sq_norm]
    change vecSq v ≤ 1
    exact hv.le

  have hsmooth := smooth_mulVec r s hrs (↑U : Matrix K K ℂ) (onHead v ∘ e.symm) ξ
  filter_upwards [hsmooth] with x hx
  have hEq : H x = ∑ i : a, v i * W (e (Sum.inl i)) x := by
    change H x = ∑ k, (onHead v ∘ e.symm) k * W k x at hx
    rw [hx]
    let S : K → ℂ := fun k => (onHead v ∘ e.symm) k * W k x
    change (∑ k, S k) = _
    rw [← e.sum_comp S, Fintype.sum_sum_type]
    simp [S, onHead]
  have hsplit : (∑ k, (L k)^2 * ‖W k x‖^2) =
      (∑ i : a, (L (e (Sum.inl i)))^2 * ‖W (e (Sum.inl i)) x‖^2) +
      (∑ i : b, (L (e (Sum.inr i)))^2 * ‖W (e (Sum.inr i)) x‖^2) := by
    let S : K → ℝ := fun k => (L k)^2 * ‖W k x‖^2
    change (∑ k, S k) = _
    rw [← e.sum_comp S, Fintype.sum_sum_type]
  have hbound : ‖H x‖^2 ≤ ∑ i : a, ‖W (e (Sum.inl i)) x‖^2 := by
    rw [hEq]
    simpa only [smul_eq_mul] using
      BKLMSmoothingMass.finite_sum_mass Finset.univ v (fun i => W (e (Sum.inl i)) x) hcoeff
  calc
    _ ≤ α^2 * ∑ i : a, ‖W (e (Sum.inl i)) x‖^2 :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ ≤ ∑ i : a, (L (e (Sum.inl i)))^2 * ‖W (e (Sum.inl i)) x‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα (hL i) 2) (sq_nonneg _)
    _ ≤ _ := by rw [hsplit]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

omit [Fintype a] [Fintype b] in
theorem port_energy_ae (r s : ℝ) (hrs : r^2+s^2=1)
    (F : V → ℂ) (U : unitary (Matrix K K ℂ)) (L : K → ℝ) (ξ : ι → ℝ)
    (hF : ∀ x y : V, F (Real.sqrt (1/2 : ℝ) • x + Real.sqrt (1/2 : ℝ) • y) =
      ∑ k, (L k : ℂ) * observable ξ (BKLMTakagiSmoothedColumns.col U k) x * observable ξ (BKLMTakagiSmoothedColumns.col U k) y) :
    (fun x => ∫ z, ‖∫ y, BKLMRefreshIntegral.port r s F x z y ∂γ‖^2 ∂γ)
      =ᵐ[γ] fun x => ∑ k, (L k)^2 * ‖smoothedColumn r s (↑U : Matrix K K ℂ) ξ k x‖^2 := by
  let W := smoothedColumn r s (↑U : Matrix K K ℂ) ξ

  have hh := smoothed_port r s hrs F (↑U : Matrix K K ℂ) L ξ hF
  filter_upwards [hh] with x hx
  let u : K → ℂ := fun k => (L k : ℂ) * W k x
  have heq (z : V) : (∫ y, BKLMRefreshIntegral.port r s F x z y ∂γ) =
      observable ξ ((↑U : Matrix K K ℂ) *ᵥ u) z := hx z
  change (∫ z, ‖∫ y, BKLMRefreshIntegral.port r s F x z y ∂γ‖^2 ∂γ) = _
  have heq' : (∫ z, ‖∫ y, BKLMRefreshIntegral.port r s F x z y ∂γ‖^2 ∂γ) =
      (∫ z, ‖observable ξ ((↑U : Matrix K K ℂ) *ᵥ u) z‖^2 ∂γ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => congrArg (fun w : ℂ => ‖w‖^2) (heq z))
  rw [heq', observable_mass, vecSq_unitary U]
  unfold vecSq
  apply Finset.sum_congr rfl
  intro k _
  change Complex.normSq ((L k : ℂ) * W k x) = _
  simp only [← Complex.sq_norm, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, W]

omit [Fintype a] [Fintype b] in
theorem smooth_obs_lp (r s : ℝ) (hrs : r^2+s^2=1) (ξ : ι → ℝ) (c : K → ℂ) :
    MemLp (smooth r s (observable ξ c)) 2 γ := by
  have h : Continuous (observable ξ c) := (continuous_phase ξ).mul (continuous_series c)
  exact memLp_smooth r s hrs h.measurable (memLp_observable ξ c)

set_option maxHeartbeats 350000 in
theorem port_lower (r s : ℝ) (hrs : r^2+s^2=1)
    (F : V → ℂ) (U : unitary (Matrix K K ℂ)) (L : K → ℝ) (ξ : ι → ℝ)
    (hF : ∀ x y : V, F (Real.sqrt (1/2 : ℝ) • x + Real.sqrt (1/2 : ℝ) • y) =
      ∑ k, (L k : ℂ) * observable ξ (BKLMTakagiSmoothedColumns.col U k) x * observable ξ (BKLMTakagiSmoothedColumns.col U k) y)
    (e : a ⊕ b ≃ K) (v : a → ℂ) (hv : vecSq v = 1)
    (α : ℝ) (hα : 0 ≤ α) (hL : ∀ i : a, α ≤ L (e (Sum.inl i)))
    (hmass : (1/4 : ℝ) ≤ ∫ x, ‖smooth r s (observable ξ (coefficients (↑U) e v)) x‖^2 ∂γ) :
    α^2/4 ≤ ∫ x, ∫ z, ‖∫ y, BKLMRefreshIntegral.port r s F x z y ∂γ‖^2 ∂γ ∂γ := by
  let W := smoothedColumn r s (↑U : Matrix K K ℂ) ξ
  let H := smooth r s (observable ξ (coefficients (↑U) e v))
  have hW (k : K) : MemLp (W k) 2 γ :=
    smooth_obs_lp r s hrs ξ (BKLMTakagiSmoothedColumns.col (↑U : Matrix K K ℂ) k)
  have hH : MemLp H 2 γ :=
    smooth_obs_lp r s hrs ξ (coefficients (↑U : Matrix K K ℂ) e v)
  have hpoint := head_pointwise r s hrs U L ξ e v hv α hα hL
  have hPort := port_energy_ae r s hrs F U L ξ hF
  rw [integral_congr_ae hPort]
  have hs : Integrable (fun x => ∑ k, (L k)^2 * ‖W k x‖^2) γ :=
    integrable_finsetSum _ fun k _ =>
      ((memLp_two_iff_integrable_sq_norm (hW k).aestronglyMeasurable).1 (hW k)).const_mul _
  have hh : Integrable (fun x => α^2 * ‖H x‖^2) γ :=
    ((memLp_two_iff_integrable_sq_norm hH.aestronglyMeasurable).1 hH).const_mul _
  have hmono := integral_mono_ae hh hs hpoint
  rw [integral_const_mul] at hmono
  calc
    _ = α^2 * (1/4) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmass (sq_nonneg _)).trans hmono

theorem mehler_correlation_lower (r s : ℝ) (hrs : r^2+s^2=1)
    (F : V → ℂ) (hm : Measurable F) (hLp : MemLp F 2 γ)
    (U : unitary (Matrix K K ℂ)) (L : K → ℝ) (ξ : ι → ℝ)
    (hF : ∀ x y : V, F (Real.sqrt (1/2 : ℝ) • x + Real.sqrt (1/2 : ℝ) • y) =
      ∑ k, (L k : ℂ) * observable ξ (BKLMTakagiSmoothedColumns.col U k) x * observable ξ (BKLMTakagiSmoothedColumns.col U k) y)
    (e : a ⊕ b ≃ K) (v : a → ℂ) (hv : vecSq v = 1)
    (α : ℝ) (hα : 0 ≤ α) (hL : ∀ i : a, α ≤ L (e (Sum.inl i)))
    (hmass : (1/4 : ℝ) ≤ ∫ x, ‖smooth r s (observable ξ (coefficients (↑U) e v)) x‖^2 ∂γ) :
    let κ := (1+r^2)/2
    α^2/4 ≤ (∫ x, ∫ y, BKLMRefreshIntegral.twoPort κ F x y ∂γ ∂γ).re := by
  dsimp only
  rw [← BKLMRefreshIntegral.smoothing_identity_memLp r s hrs F hm hLp]
  simp_rw [integral_complex_ofReal, Complex.ofReal_re]
  exact port_lower r s hrs F U L ξ hF e v hv α hα hL hmass

#print axioms port_lower
#print axioms mehler_correlation_lower
end BKLMTakagiSmoothedMass
