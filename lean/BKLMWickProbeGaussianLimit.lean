module

public import BKLMWickActualStein
public import BKLMWickJointCenteredError

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMWickProbeGaussianLimit
open BKLMWickPureTensor BKLMWickTensorRealization BKLMWickProbeMean BKLMPlaneWaveStein
open BKLMWickActualStein BKLMWickJointCenteredError BKLMWickTensorProjection BKLMGradientProperL1

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] {S : K → Type*} [∀ j, Fintype (S j)]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

omit [DecidableEq ι] in
theorem probe_memLp (p : K → ℕ) (c : ∀ j, S j → ℝ) (u : ∀ j, S j → V) (θ : K → ℝ) :
    MemLp (probe p c u θ) 2 γ := by
  unfold probe
  exact memLp_finsetSum _ fun j _ => (wick_memLp_two _ _ _).const_mul (θ j)

omit [DecidableEq ι] in
theorem probe_measurable (p : K → ℕ) (c : ∀ j, S j → ℝ) (u : ∀ j, S j → V) (θ : K → ℝ) :
    Measurable (probe p c u θ) := by
  unfold probe wick
  apply Finset.measurable_sum
  intro j _
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro k _
  apply measurable_const.mul
  change Measurable (fun x : V => BKLMWickJetLeibniz.direction (p j+1) (u j k) x)
  simp_rw [← BKLMWickGradientPolynomial.jetPolynomial_eval]
  exact ((MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp _ _)).measurable

theorem factor_integrable (p : K → ℕ) (c : ∀ j, S j → ℝ) (u : ∀ j, S j → V) (θ : K → ℝ) :
    Integrable (steinFactor p c u θ) γ := by
  unfold steinFactor
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    ((gradient_memLp _ _ _ _ _ _).integrable (by norm_num)).const_mul _

variable {L : Type*} (δ : L → Type*) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
variable (A : L → K → Type*) [∀ i j, Fintype (A i j)]
local notation "Vi" => fun i => EuclideanSpace ℝ (δ i)
local notation "γi" => fun i => stdGaussian (Vi i)

/-- Finite-probe characteristic limit for the actual Wick sums on common
Gaussian seed spaces. The second moments specify the target quadratic
form; pairwise centered gradient convergence controls the error. -/
theorem characteristic_limit
    (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → Vi i) (θ : K → ℝ)
    {F : Filter L} (v t : ℝ) (ht : 0 ≤ t)
    (hv : Tendsto (fun i => ∫ x, (probe p (c i) (u i) θ x)^2 ∂γi i) F (𝓝 v))
    (h : ∀ j k,
      let g := fun i (x : Vi i) => ⟪wickGradient (p j) (c i j) (u i j) x,
        wickGradient (p k) (c i k) (u i k) x⟫
      Tendsto (fun i => ∫ x, ‖g i x - (∫ y, g i y ∂γi i)‖ ∂γi i) F (𝓝 0)) :
    Tendsto (fun i => characteristic (γi i) (probe p (c i) (u i) θ) t)
      F (𝓝 (Real.exp (-(v*t^2/2)) : ℂ)) := by
  let a : L → ℝ := fun i => ∫ x, (probe p (c i) (u i) θ x)^2 ∂γi i
  let b : L → ℂ := fun i => ↑(Real.exp (-(a i*t^2/2)))
  let P : L → ℂ := fun i => characteristic (γi i) (probe p (c i) (u i) θ) t
  have hB : Tendsto b F (𝓝 (Real.exp (-(v*t^2/2)) : ℂ)) := by
    have hc : Continuous (fun a : ℝ => (Real.exp (-(a*t^2/2)) : ℂ)) := by fun_prop
    exact hc.continuousAt.tendsto.comp hv
  have hE := joint_error δ A p c u θ h
  have hupper : Tendsto (fun i => t^2/2 *
      (∫ x, ‖steinFactor p (c i) (u i) θ x-a i‖ ∂γi i)) F (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hE
  have herr : Tendsto (fun i => P i-b i) F (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun i => norm_nonneg _) _ hupper
    intro i
    exact compare_of_stein (γi i) (probe_measurable p (c i) (u i) θ)
      ((probe_memLp p (c i) (u i) θ).integrable (by norm_num))
      (factor_integrable p (c i) (u i) θ) (a i) t
      (integral_nonneg fun _ => sq_nonneg _) ht (wick_stein p (c i) (u i) θ)
  simpa only [sub_add_cancel,zero_add,P] using herr.add hB

#print axioms characteristic_limit
end BKLMWickProbeGaussianLimit
