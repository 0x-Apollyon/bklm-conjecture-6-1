module

public import BKLMHermiteActualStein
public import BKLMFiniteSteinSum

@[expose] public section


open MeasureTheory Complex
noncomputable section
namespace BKLMHermiteJointStein
open BKLMHermiteTensor BKLMHermiteActualStein BKLMHermiteHomogeneousAdjoint
open BKLMPlaneWaveStein BKLMFiniteSteinSum

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype K]

def probeDerivative (a : K → J → ι → ℕ) (c : K → J → ℝ) (θ : K → ℝ) (i : ι)
    (x : ι → ℝ) : ℝ := ∑ j, θ j * partialExpansion (a j) (c j) i x

def contraction (a : K → J → ι → ℕ) (c : K → J → ℝ) (θ : K → ℝ)
    (k : K → ℕ) (j : K) (x : ι → ℝ) : ℝ :=
  ((k j : ℝ)⁻¹) * ∑ i, partialExpansion (a j) (c j) i x * probeDerivative a c θ i x

/-- The plane-wave Stein identity for a finite joint list of actual homogeneous
Gaussian Hermite polynomials, all evaluated on the same independent standard
Gaussian seeds. No independence between the list entries is required. -/
theorem joint_stein (a : K → J → ι → ℕ) (c : K → J → ℝ) (θ : K → ℝ)
    (k : K → ℕ) (hk : ∀ j, k j ≠ 0) (ha : ∀ j l, degree (a j l) = k j) (t : ℝ) :
    let W := fun j => expansion (a j) (c j)
    let Y := linearProbe θ W
    response (law ι) Y Y t =
      (t : ℂ) * I * response (law ι) Y (contractionSum θ (contraction a c θ k)) t := by
  dsimp only
  let W := fun j => expansion (a j) (c j)
  let Y := linearProbe θ W
  let dY := probeDerivative a c θ
  have hW : ∀ j, MemLp (W j) 2 (law ι) := fun j => expansion_memLp (a j) (c j)
  have hY : Measurable Y := by
    unfold Y linearProbe W expansion
    exact (continuous_finsetSum _ fun j _ => continuous_const.mul
      (continuous_finsetSum _ fun l _ => continuous_const.mul
        (BKLMHermiteComplete.continuous_mode (a j l)))).measurable
  have hDY (i : ι) : MemLp (dY i) 2 (law ι) := by
    unfold dY probeDerivative
    exact memLp_finsetSum _ fun j _ => (partialExpansion_memLp (a j) (c j) i).const_mul (θ j)
  have hder (i : ι) (x : ι → ℝ) :
      HasDerivAt (fun z => Y (Function.update x i z)) (dY i x) (x i) := by
    unfold Y linearProbe dY probeDerivative W
    exact HasDerivAt.fun_sum fun j _ => (expansion_hasDerivAt (a j) (c j) i x).const_mul (θ j)
  have hP (j : K) : Integrable
      (fun x => ∑ i, partialExpansion (a j) (c j) i x * dY i x) (law ι) :=
    integrable_finsetSum _ fun i _ => (partialExpansion_memLp (a j) (c j) i).integrable_mul (hDY i)
  have hB (j : K) : Integrable (contraction a c θ k j) (law ι) := (hP j).const_mul ((k j : ℝ)⁻¹)
  apply probe_stein (law ι) θ W (contraction a c θ k) hY (fun j => (hW j).integrable (by norm_num)) hB t
  intro j
  have h := homogeneous_wave (a j) (c j) (k j) (ha j) Y dY hY hDY hder t
  have hk' : (k j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hk j)
  unfold response at h
  unfold response contraction
  simp only [ofReal_mul, ofReal_inv, ofReal_natCast]
  simp_rw [mul_assoc, integral_const_mul]
  apply (mul_left_cancel₀ hk')
  rw [h]
  dsimp only [Y,dY]
  field_simp [hk']

#print axioms joint_stein
end BKLMHermiteJointStein
