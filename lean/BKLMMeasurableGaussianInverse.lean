module

public import BKLMPolynomialBoxInverse
public import BKLMBoxContinuityNorm

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ComplexConjugate
noncomputable section
namespace BKLMMeasurableGaussianInverse

open BKLMHermiteTensor BKLMHermiteKernelMatrix BKLMHermiteKernelBridge
open BKLMFullMehlerCutoff BKLMFullMehlerSpectrum BKLMModulatedCorrelation
open BKLMBoxDefinitions BKLMBoxContinuityNorm BKLMWeightedMidpointApprox BKLMUniformHeadEnergy BKLMPolynomialBoxInverse
variable {ι : Type*} [Fintype ι]
local notation "X" => (ι → ℝ)
local notation "γ" => law ι

theorem bounded_norm {f : X → ℂ} (hf : MemLp f 2 γ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x, ‖f x‖ ≤ B) : ‖hf.toLp f‖ ≤ B := by
  have hh : (∫ x, ‖f x‖^2 ∂γ) ≤ B^2 := by
    have hv := integral_mono ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
      (integrable_const (B^2)) (fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
    simpa only [integral_const, probReal_univ, one_smul] using hv
  have hs := (norm_sq_toLp hf).trans_le hh
  exact le_of_pow_le_pow_left₀ two_ne_zero hB hs

theorem modulation_dist (ξ : ι → ℝ) {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hFp : MemLp f 2 γ) (hGp : MemLp g 2 γ) :
    ‖(memLp_modulation ξ hf hFp).toLp (modulation ξ f) -
        (memLp_modulation ξ hg hGp).toLp (modulation ξ g)‖ =
      ‖hFp.toLp f - hGp.toLp g‖ := by
  rw [← MemLp.toLp_sub, ← MemLp.toLp_sub]
  have h := modulation_norm ξ (hf.sub hg) (hFp.sub hGp)
  have he : (modulation ξ f - modulation ξ g) =ᵐ[γ] modulation ξ (f-g) :=
    Filter.Eventually.of_forall (fun x => congrFun (modulation_difference ξ f g) x)
  have hh := MemLp.toLp_congr ((memLp_modulation ξ hf hFp).sub (memLp_modulation ξ hg hGp))
    (memLp_modulation ξ (hf.sub hg) (hFp.sub hGp)) he
  rw [hh]
  exact h

theorem corr_half (r s : ℝ) (hrs : r^2+s^2=1) (ξ : ι → ℝ) {f : X → ℂ}
    (hf : Measurable f) (hFp : MemLp f 2 γ) :
    let g := fun x => (1/2 : ℂ)*f x
    let hG := measurable_const.mul hf
    let hGp := hFp.const_mul (1/2 : ℂ)
    corr r s hrs ((memLp_modulation ξ hG hGp).toLp (modulation ξ g)) =
      corr r s hrs ((memLp_modulation ξ hf hFp).toLp (modulation ξ f))/4 := by
  dsimp only
  rw [corr_formula r s hrs, corr_formula r s hrs]
  have he (p : X × X) :
      modulation ξ (fun x => (1/2 : ℂ)*f x) p.1 *
        conj (modulation ξ (fun x => (1/2 : ℂ)*f x) (gaussianMix r s p)) =
      (1/4 : ℂ) * (modulation ξ f p.1 * conj (modulation ξ f (gaussianMix r s p))) := by
    simp only [modulation, map_mul, map_div₀, map_one, map_ofNat]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  simp [Complex.mul_re]
  ring

set_option maxHeartbeats 800000 in
/-- A fixed positive box value forces a dimension-uniform positive low
Hermite mass after one linear phase, for every bounded measurable input
on the actual finite product Gaussian, not just for polynomials. -/
theorem measurable_inverse (δ : ℝ) (hδ : 0 < δ) :
    ∃ (D : ℕ) (b : ℝ), 0 < b ∧
    ∀ (ι : Type*) [Fintype ι] (f : (ι → ℝ) → ℂ) (hf : Measurable f)
      (hFp : MemLp f 2 (law ι)),
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ boxValue f →
      ∃ ξ : ι → ℝ, b ≤ ∑ a ∈ low D, coeffMass
        ((memLp_modulation ξ hf hFp).toLp (modulation ξ f)) a := by
  classical
  let τ := δ/32
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (rankBound τ)
  let k := κ τ 3 N
  have hk : 0 ≤ k ∧ k < 1 := κ_bounds τ 3 hτ (by norm_num) N
  let s := Real.sqrt (1-k^2)
  have hrs : k^2+s^2=1 := by dsimp [s]; rw [Real.sq_sqrt (by nlinarith [hk.1,hk.2])]; ring
  let ρ := (α τ)^2/8
  have hρ : 0 < ρ := by dsimp [ρ]; positivity [α_pos hτ]
  obtain ⟨D,hD⟩ := exists_uniform_cutoff k ρ hk.1 hk.2 hρ
  refine ⟨D,ρ/2,by positivity,?_⟩
  intro J _ f hf hFp hb hbBox
  let g := fun x => (1/2 : ℂ)*f x
  have hg : Measurable g := measurable_const.mul hf
  have hGp : MemLp g 2 (law J) := hFp.const_mul _
  have hgb (x : J → ℝ) : ‖g x‖ ≤ 1/2 := by
    unfold g
    rw [norm_mul]
    norm_num [hb x]
  have hgb1 (x : J → ℝ) : ‖g x‖ ≤ 1 := (hgb x).trans (by norm_num)
  have hgBox : 2*τ ≤ boxValue g := by
    rw [show boxValue g = boxValue f/16 from box_half f]
    dsimp [τ]
    linarith
  let ε := min (1/2) (min (τ/4) (ρ/2))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε ≤ 1/2 := min_le_left _ _
  have hετ : ε ≤ τ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hερ : ε ≤ ρ/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨q,hW,hWbound,hQp,hErr⟩ := approx_real g hg hgb1 (ε^2) (sq_pos_of_pos hε)
  have hQ := measurable_eval q
  let Q := hQp.toLp (evalR q)
  let G := hGp.toLp g
  have hd : ‖Q-G‖ ≤ ε := by
    have he : Q-G = (hQp.sub hGp).toLp (evalR q - g) := MemLp.toLp_sub hQp hGp
    apply le_of_pow_le_pow_left₀ two_ne_zero hε.le
    rw [he,norm_sq_toLp]
    exact hErr
  have hGnorm : ‖G‖ ≤ 1/2 := bounded_norm hGp _ (by norm_num) hgb
  have hQnorm : ‖Q‖ ≤ 1 := by linarith [norm_le_insert' Q G]
  have hQm : (∫ p, ‖midpointKernel midpointScale q p‖^2 ∂(law J).prod (law J)) ≤ 1 := by
    change BKLMRectangleL2.energy _ (mid (evalR q)) ≤ _
    rw [mid_energy hQp]
    nlinarith [norm_nonneg Q]
  have hQbox : τ ≤ boxValue (evalR q) := by
    have hLip := box_distance hQp hGp hQnorm (hGnorm.trans (by norm_num))
    have h := (neg_abs_le (boxValue (evalR q) - boxValue g)).trans' (neg_le_neg hLip)
    linarith
  have hweight : ∀ v : J → ℂ,
      Integrable (fun p : (J → ℝ) × (J → ℝ) =>
        ‖BKLMTakagiActualFrame.linearTest v p.1‖^2 * ‖midpointKernel midpointScale q p‖^2)
        ((law J).prod (law J)) ∧
      (∫ p : (J → ℝ) × (J → ℝ),
        ‖BKLMTakagiActualFrame.linearTest v p.1‖^2 * ‖midpointKernel midpointScale q p‖^2
          ∂(law J).prod (law J)) ≤ 3 * ∑ j, ‖v j‖^2 := by
    intro v
    have he : (∫ x, weightedError g (evalR q) x ∂law J) ≤ 1 :=
      hWbound.trans (by nlinarith)
    simpa only [show (2:ℝ)+1=3 by norm_num, midpointKernel, midpointScale, BKLMGaussianPositionError.r] using
      BKLMCoordinateKernelWeight.coordinate_midpoint g (evalR q) hg hQ hgb1 hW 1 he v
  obtain ⟨ξ,hcorrQ⟩ := polynomial_corr q hQ hQp τ 3 hτ (by norm_num) N hN hQm hQbox hweight
  let U := (memLp_modulation ξ hQ hQp).toLp (modulation ξ (evalR q))
  let V := (memLp_modulation ξ hg hGp).toLp (modulation ξ g)
  let F := (memLp_modulation ξ hf hFp).toLp (modulation ξ f)
  have hd' : ‖U-V‖ ≤ ε := (modulation_dist ξ hQ hg hQp hGp).trans_le hd
  have hU : ‖U‖ ≤ 1 := (modulation_norm ξ hQ hQp).trans_le hQnorm
  have hV : ‖V‖ ≤ 1 := (modulation_norm ξ hg hGp).trans_le (hGnorm.trans (by norm_num))
  have hcorD := (corr_lipschitz k s hrs U V).trans
    (mul_le_mul (show ‖U‖+‖V‖ ≤ 2 by linarith) hd' (norm_nonneg _) (by norm_num))
  have hcorQ : 2*ρ ≤ corr k s hrs U := by dsimp [ρ]; nlinarith [hcorrQ]
  have hcorV : ρ ≤ corr k s hrs V := by
    linarith [le_abs_self (corr k s hrs U - corr k s hrs V)]
  have hhalf : corr k s hrs V = corr k s hrs F/4 := corr_half k s hrs ξ hf hFp
  have hcorF : ρ ≤ corr k s hrs F := by linarith
  have hF : ‖F‖ ≤ 1 := (modulation_norm ξ hf hFp).trans_le (bounded_norm hFp _ (by norm_num) hb)
  exact ⟨ξ,low_mass_of_mehler k s ρ hk.1 hk.2 hrs D hD F hF hcorF⟩

#print axioms measurable_inverse
end BKLMMeasurableGaussianInverse
