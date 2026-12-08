module

public import BKLMActualHeadObservable
public import BKLMConditionalMehler
public import BKLMRefreshIntegral
public import BKLMSmoothingMass

@[expose] public section


open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix
noncomputable section
namespace BKLMTakagiSmoothedColumns

open BKLMModulatedHermiteDerivative BKLMModulatedHermiteEnergy
open BKLMHermiteBoxIntertwining BKLMHermiteKernelMatrix BKLMHermitianRecurse
open BKLMHermitianCommonVector BKLMConditionalMehler BKLMActualHeadObservable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
local notation "K" => (ι → Fin n)
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

def col (U : Matrix K K ℂ) (k : K) : K → ℂ := fun i => U i k

theorem observable_mulVec (U : Matrix K K ℂ) (w : K → ℂ) (ξ : ι → ℝ) (x : V) :
    observable ξ (U *ᵥ w) x = ∑ k, w k * observable ξ (col U k) x := by
  simp only [observable, series, Matrix.mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum, col]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem smooth_mulVec (r s : ℝ) (hrs : r^2+s^2=1)
    (U : Matrix K K ℂ) (w : K → ℂ) (ξ : ι → ℝ) :
    (fun x => smooth r s (observable ξ (U *ᵥ w)) x) =ᵐ[γ]
       fun x => ∑ k, w k * smooth r s (observable ξ (col U k)) x := by
  have H := Filter.eventually_all.mpr
    (fun k : K => ae_integrable_refresh r s hrs (memLp_observable ξ (col U k)))
  filter_upwards [H] with x hx
  unfold smooth
  simp_rw [observable_mulVec U w, integral_finsetSum _ (fun k _ => (hx k).const_mul _),
    integral_const_mul]

theorem kernel_takagi (U : Matrix K K ℂ) (L : K → ℝ) (x y : ι → ℝ) :
    kernel (modes n) ((U * diagonal (fun k => (L k : ℂ))) * Uᵀ) x y =
      ∑ k, (L k : ℂ) * (∑ i, U i k * φ (modes n i) x) *
        (∑ j, U j k * φ (modes n j) y) := by
  unfold kernel
  have he (i j : K) : (((U * diagonal (fun k => (L k : ℂ))) * Uᵀ) i j) =
      ∑ k, U i k * (L k : ℂ) * U j k := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [he, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, ∑ k, ∑ i, U i k * (L k : ℂ) * U j k * φ (modes n i) x * φ (modes n j) y := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

omit [DecidableEq ι] in
theorem phase_midpoint (ξ : ι → ℝ) (t : ℝ) (ht : t*t+t*t=1) (x y : V) :
    phase (fun j => (2*t)*ξ j) (t • x + t • y) = phase ξ x * phase ξ y := by
  unfold phase BKLMModulatedHermiteDerivative.moment
  rw [← Complex.exp_add]
  congr 1
  simp only [linear_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  norm_num only [Complex.ofReal_ofNat]
  have hs : (2 : ℂ) * (t : ℂ) * (t : ℂ) = 1 := by
    exact_mod_cast (show (2 : ℝ)*t*t=1 by linarith)
  ring_nf
  linear_combination (-(ξ j : ℂ) * Complex.I * ((x.ofLp j : ℂ) + (y.ofLp j : ℂ))) * hs

theorem port_split (r s : ℝ) (F : V → ℂ) (U : Matrix K K ℂ) (L : K → ℝ) (ξ : ι → ℝ)
    (hF : ∀ x y : V, F (Real.sqrt (1/2 : ℝ) • x + Real.sqrt (1/2 : ℝ) • y) =
      ∑ k, (L k : ℂ) * observable ξ (col U k) x * observable ξ (col U k) y)
    (x z y : V) :
    BKLMRefreshIntegral.port r s F x z y =
      ∑ k, (L k : ℂ) * observable ξ (col U k) (r • x + s • y) * observable ξ (col U k) z := by
  unfold BKLMRefreshIntegral.port
  rw [show ((Real.sqrt (1/2 : ℝ))*r) • x + (Real.sqrt (1/2 : ℝ)) • z +
       ((Real.sqrt (1/2 : ℝ))*s) • y =
      Real.sqrt (1/2 : ℝ) • (r • x + s • y) + Real.sqrt (1/2 : ℝ) • z by
    simp only [smul_add, smul_smul]
    abel]
  exact hF _ _

theorem smoothed_port (r s : ℝ) (hrs : r^2+s^2=1)
    (F : V → ℂ) (U : Matrix K K ℂ) (L : K → ℝ) (ξ : ι → ℝ)
    (hF : ∀ x y : V, F (Real.sqrt (1/2 : ℝ) • x + Real.sqrt (1/2 : ℝ) • y) =
      ∑ k, (L k : ℂ) * observable ξ (col U k) x * observable ξ (col U k) y) :
    ∀ᵐ x ∂γ, ∀ z, (∫ y, BKLMRefreshIntegral.port r s F x z y ∂γ) =
      observable ξ (U *ᵥ (fun k => (L k : ℂ) * smooth r s (observable ξ (col U k)) x)) z := by
  have H := Filter.eventually_all.mpr
    (fun k : K => ae_integrable_refresh r s hrs (memLp_observable ξ (col U k)))
  filter_upwards [H] with x hx
  intro z
  simp_rw [port_split r s F U L ξ hF,
    integral_finsetSum _ (fun k _ => ((hx k).const_mul (L k : ℂ)).mul_const _),
    integral_mul_const, integral_const_mul, observable_mulVec, smooth]

#print axioms kernel_takagi
#print axioms phase_midpoint
#print axioms smoothed_port
end BKLMTakagiSmoothedColumns
