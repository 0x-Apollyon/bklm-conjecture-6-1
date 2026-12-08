module

public import BKLMBoxDefinitions
public import BKLMUniformHeadEnergy
public import BKLMTakagiSmoothedMass
public import BKLMModulatedCorrelation
public import BKLMCoordinateKernelWeight

@[expose] public section


open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace BKLMPolynomialBoxInverse

open BKLMHermiteTensor BKLMHermiteKernelMatrix BKLMHermiteKernelBridge BKLMHermiteBoxIntertwining
open BKLMUniformHeadEnergy BKLMModulatedHermiteEnergy BKLMModulatedHermiteDerivative
open BKLMActualHeadObservable BKLMConditionalMehler BKLMTakagiSmoothedColumns
open BKLMTakagiSmoothedMass BKLMModulatedCorrelation BKLMBoxDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "X" => (ι → ℝ)
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

def angle (δ C : ℝ) (N : ℕ) :=
  min (Real.pi/4) ((1/2)/Real.sqrt (energyCap δ C N+1))

theorem angle_bounds (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C) (N : ℕ) :
    0 < angle δ C N ∧ angle δ C N < Real.pi/2 ∧
      (angle δ C N)^2 * energyCap δ C N ≤ 1/4 := by
  have hE := energyCap_nonneg hδ hC N
  let d := Real.sqrt (energyCap δ C N+1)
  have hd : 0 < d := by unfold d; positivity
  have hdsq : d^2 = energyCap δ C N+1 := Real.sq_sqrt (by positivity)
  have hθ : 0 < angle δ C N := by unfold angle; positivity [Real.pi_pos]
  have hθd : angle δ C N*d ≤ 1/2 := (le_div_iff₀ hd).mp (min_le_right _ _)
  have hs := pow_le_pow_left₀ (mul_nonneg hθ.le hd.le) hθd 2
  rw [mul_pow, hdsq] at hs
  refine ⟨hθ,(min_le_left _ _).trans_lt (by linarith [Real.pi_pos]),?_⟩
  nlinarith [sq_nonneg (angle δ C N)]

def κ (δ C : ℝ) (N : ℕ) := (1+Real.cos (angle δ C N)^2)/2

theorem κ_bounds (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C) (N : ℕ) :
    0 ≤ κ δ C N ∧ κ δ C N < 1 := by
  obtain ⟨ha,haπ,_⟩ := angle_bounds δ C hδ hC N
  have hcos := Real.cos_pos_of_mem_Ioo (show angle δ C N ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
    constructor <;> linarith [Real.pi_pos])
  have hc1 := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (le_refl _) haπ.le ha
  rw [Real.cos_zero] at hc1
  unfold κ
  constructor
  · positivity
  · nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < 1+Real.cos (angle δ C N) by positivity)]

set_option maxHeartbeats 800000 in
theorem polynomial_corr (q : MvPolynomial ι ℂ)
    (hq : Measurable (evalR q)) (hqLp : MemLp (evalR q) 2 (law ι))
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C) (N : ℕ) (hN : rankBound δ < (N : ℝ))
    (hm : (∫ p, ‖midpointKernel midpointScale q p‖^2 ∂(law ι).prod (law ι)) ≤ 1)
    (hbox : δ ≤ boxValue (evalR q))
    (hkernel : ∀ v : ι → ℂ, Integrable (fun p : X × X =>
      ‖BKLMTakagiActualFrame.linearTest v p.1‖^2 * ‖midpointKernel midpointScale q p‖^2) ((law ι).prod (law ι)) ∧
      ∫ p : X × X, ‖BKLMTakagiActualFrame.linearTest v p.1‖^2 * ‖midpointKernel midpointScale q p‖^2
        ∂(law ι).prod (law ι) ≤ C * ∑ j, ‖v j‖^2) :
    let k := κ δ C N
    let s := Real.sqrt (1-k^2)
    let hrs : k^2+s^2=1 := by
      have h := κ_bounds δ C hδ hC N
      dsimp [s,k]; rw [Real.sq_sqrt (by nlinarith [h.1,h.2])]; ring
    ∃ η : ι → ℝ, (α δ)^2/4 ≤ corr k s hrs
      ((memLp_modulation η hq hqLp).toLp (modulation η (evalR q))) := by
  dsimp only
  obtain ⟨n,A,U,hLval,hU₁,hU₂,hL,hA,hrow,hK,hD,h₂,h₄⟩ :=
    BKLMPaddedMidpointSpectrum.padded_spectrum midpointScale q
  let VU : unitary (Matrix (ι → Fin n) (ι → Fin n) ℂ) := ⟨U,⟨hU₁,hU₂⟩⟩
  have hk (p : X × X) : midpointKernel midpointScale q p = kernel (modes n) A p.1 p.2 :=
    hK _ _
  simp_rw [hk] at hkernel
  rw [h₂] at hm
  change δ ≤ _ at hbox
  unfold boxValue at hbox
  change δ ≤ (BKLMRectangleContinuity.value (law ι) (law ι) (midpointKernel midpointScale q)
      (fun p => conj (midpointKernel midpointScale q p)) (fun p => conj (midpointKernel midpointScale q p))
        (midpointKernel midpointScale q)).re at hbox
  rw [h₄] at hbox
  obtain ⟨t,e,v,ξ,hv,hhead,henergy⟩ :=
    head_direction A VU hLval hL hA hrow hD δ C hδ hC N hN hm hbox hkernel
  let θ := angle δ C N
  let r := Real.cos θ
  let s := Real.sin θ
  have hrs : r^2+s^2=1 := Real.cos_sq_add_sin_sq θ
  let h := observable ξ (coefficients (↑VU) e v)
  obtain ⟨ha,_,he⟩ := angle_bounds δ C hδ hC N
  have hh := actual_head_mehler VU e v ξ θ ha
  have hmass : (1/4:ℝ) ≤ ∫ x, ‖smooth r s h x‖^2 ∂γ := by
    apply enough_mass r s hrs ((continuous_phase ξ).mul (continuous_series _)).measurable
      (memLp_observable ξ _) (hh.1.trans hv)
    exact hh.2.trans ((mul_le_mul_of_nonneg_left henergy (sq_nonneg θ)).trans he)
  let η := fun j => (2*midpointScale)*ξ j
  let F : V → ℂ := fun z => modulation η (evalR q) z.ofLp
  have hSplit (x y : V) : F (Real.sqrt (1/2 : ℝ) • x + Real.sqrt (1/2 : ℝ) • y) =
      ∑ k, (hLval k : ℂ) * observable ξ (BKLMTakagiSmoothedColumns.col U k) x * observable ξ (BKLMTakagiSmoothedColumns.col U k) y := by
    let z : V := midpointScale • x + midpointScale • y
    have hz : z.ofLp = BKLMHermiteKernelMatrix.midpoint midpointScale x.ofLp y.ofLp := by
      funext i
      simp only [z, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, BKLMHermiteKernelMatrix.midpoint]
      ring
    change phase η (WithLp.toLp 2 z.ofLp) * evalR q z.ofLp = _
    rw [WithLp.toLp_ofLp, hz]
    change phase η (midpointScale • x + midpointScale • y) *
      evalR q (BKLMHermiteKernelMatrix.midpoint midpointScale x.ofLp y.ofLp) = _
    rw [phase_midpoint ξ midpointScale midpointScale_sq, ← show
      midpointKernel midpointScale q (x.ofLp,y.ofLp) = evalR q (midpoint midpointScale x.ofLp y.ofLp) from rfl,
      hk,hA,kernel_takagi]
    rw [Finset.mul_sum]
    simp only [observable, series_eval, BKLMTakagiSmoothedColumns.col]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmF : Measurable F := (measurable_modulation η hq).comp (MeasurableEquiv.toLp 2 X).symm.measurable
  have hF : MemLp F 2 γ := (memLp_modulation η hq hqLp).comp_measurePreserving
    (show MeasurePreserving (MeasurableEquiv.toLp 2 X) (law ι) γ from
      ⟨(MeasurableEquiv.toLp 2 X).measurable,map_pi_eq_stdGaussian⟩).symm
  have hc := mehler_correlation_lower r s hrs F hmF hF VU hLval ξ hSplit e v hv _ (α_pos hδ).le hhead hmass
  refine ⟨η,?_⟩
  have hb := κ_bounds δ C hδ hC N
  rw [corr_euclidean _ hb.1 hb.2.le (memLp_modulation η hq hqLp)]
  exact hc

#print axioms angle_bounds
#print axioms κ_bounds
#print axioms polynomial_corr
end BKLMPolynomialBoxInverse
