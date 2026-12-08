module

public import BKLMFeatureGradedTensors

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMFeatureTensorBudget
open BKLMHermiteKernelMatrix BKLMActualTensorRead BKLMHermiteTensor BKLMWickHermiteGrade
open BKLMFiniteSeedUpdate BKLMFeatureGradedTensors BKLMHermiteBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

omit [DecidableEq ι] in
theorem real_series_sq (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    (∫ x, (∑ a ∈ s, c a * mode a x)^2 ∂law ι) =
      ∑ a ∈ s, c a^2 * ∏ i, ((a i).factorial : ℝ) := by
  have h (a b : ι → ℕ) : Integrable (fun x => (c a*c b)*(mode a x*mode b x)) (law ι) :=
    ((BKLMHermiteComplete.memLp_mode a).integrable_mul (BKLMHermiteComplete.memLp_mode b)).const_mul _
  have he (x : ι → ℝ) : (∑ a ∈ s, c a * mode a x)^2 =
      ∑ a ∈ s, ∑ b ∈ s, (c a*c b)*(mode a x*mode b x) := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => h a b))]
  simp_rw [integral_finsetSum _ (fun b _ => h _ b),integral_const_mul,integral_mode_mul_mode]
  apply Finset.sum_congr rfl
  intro a ha
  simp_rw [mul_ite,mul_zero]
  rw [Finset.sum_ite_eq,if_pos ha,pow_two]

theorem role_energy_bound (D : ℕ) (p : MvPolynomial ι ℂ) (hp : degreeWitness D p)
    (R : ℂ →ₗ[ℝ] ℝ) (hR : ∀ z, |R z| ≤ ‖z‖) :
    ∃ A : ∀ k : Fin D, ST (ι := ι) k,
      (∀ᵐ x ∂γ, R (polynomialValue p x) = ∑ k : Fin D, (A k).eval x) ∧
      ∀ k : Fin D, ((k : ℕ).factorial : ℝ)*‖(A k).val‖^2 ≤ energy p := by
  obtain ⟨c,hc⟩ := hp
  have he (k : Fin D) := realize_grade k (piece D k c R) (piece_mem D k c R)
  choose A hA using he
  refine ⟨A,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hA] with x hx
    rw [show polynomialValue p x = _ from hc x.ofLp,← sum_pieces D c R x.ofLp]
    exact Finset.sum_congr rfl fun k _ => (hx k).symm
  · intro k
    let e := MeasurableEquiv.toLp 2 (ι → ℝ)
    have mp : MeasurePreserving e (law ι) γ := ⟨e.measurable,map_pi_eq_stdGaussian⟩
    let s := BKLMFullMehlerCutoff.low (ι := ι) D
    let coeff (a : ι → ℕ) := R (c a * (scal a : ℂ))
    have hh (x : ι → ℝ) : R (evalR p x) = ∑ a ∈ s, coeff a * mode a x := by
      rw [hc,map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [φ,← mul_assoc]
      have h : (mode a x) • (c a * (scal a : ℂ)) =
          c a * (scal a : ℂ) * (mode a x : ℂ) := by
        rw [Complex.real_smul]
        ring
      rw [← h,map_smul,smul_eq_mul,mul_comm]
    have hF : (∫ x, (∑ a ∈ s, coeff a * mode a x)^2 ∂law ι) ≤ energy p := by
      have hp' : MemLp (evalR p) 2 (law ι) := by
        rw [funext hc]
        exact memLp_finsetSum _ fun a _ => (BKLMHermiteKernelGram.memLp_φ a).const_mul _
      have hq : MemLp (fun x => ∑ a ∈ s, coeff a * mode a x) 2 (law ι) :=
        memLp_finsetSum _ fun a _ => (BKLMHermiteComplete.memLp_mode a).const_mul _
      rw [BKLMFeaturePhaseInterface.feature_energy_eq]
      apply integral_mono_ae hq.integrable_sq
        ((memLp_two_iff_integrable_sq_norm hp'.aestronglyMeasurable).mp hp')
      filter_upwards with x
      change (∑ a ∈ s, coeff a * mode a x)^2 ≤ ‖evalR p x‖^2
      rw [← hh, ← sq_abs (R (evalR p x))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hR _) _
    have hpiece : (∫ x, (A k).eval x^2 ∂γ) =
        ∫ x, (∑ a ∈ s.filter (fun a => degree a = (k : ℕ)), coeff a * mode a x)^2 ∂law ι := by
      calc
        _ = ∫ x, (piece D k c R x.ofLp)^2 ∂γ := integral_congr_ae ((hA k).mono fun x hx => by rw [hx])
        _ = _ := (mp.integral_comp' (fun z : V => (piece D k c R z.ofLp)^2)).symm
    rw [← ST.eval_sq,hpiece,real_series_sq]
    rw [real_series_sq] at hF
    apply le_trans _ hF
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun a _ _ => by positivity)

#print axioms real_series_sq
#print axioms role_energy_bound
end BKLMFeatureTensorBudget
