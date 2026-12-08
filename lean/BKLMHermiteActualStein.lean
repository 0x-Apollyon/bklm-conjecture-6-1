module

public import BKLMHermiteHomogeneousAdjoint
public import BKLMHermiteComplete
public import BKLMPlaneWaveStein

@[expose] public section


open MeasureTheory Complex
noncomputable section
namespace BKLMHermiteActualStein
open BKLMHermiteTensor BKLMHermiteComplete BKLMHermiteHomogeneousAdjoint BKLMPlaneWaveStein

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

omit [DecidableEq ι] in
theorem expansion_memLp (a : J → ι → ℕ) (c : J → ℝ) : MemLp (expansion a c) 2 (law ι) := by
  unfold expansion
  exact memLp_finsetSum _ fun j _ => (memLp_mode (a j)).const_mul (c j)

theorem partialExpansion_memLp (a : J → ι → ℕ) (c : J → ℝ) (i : ι) :
    MemLp (partialExpansion a c i) 2 (law ι) := by
  unfold partialExpansion
  exact memLp_finsetSum _ fun j _ =>
    ((memLp_mode (Function.update (a j) i (a j i - 1))).const_mul (a j i : ℝ) ).const_mul (c j)

theorem homogeneous_wave (a : J → ι → ℕ) (c : J → ℝ) (k : ℕ)
    (ha : ∀ j, degree (a j) = k) (Y : (ι → ℝ) → ℝ) (dY : ι → (ι → ℝ) → ℝ)
    (hY : Measurable Y) (hdYi : ∀ i, MemLp (dY i) 2 (law ι))
    (hD : ∀ (i : ι) (x : ι → ℝ),
      HasDerivAt (fun t => Y (Function.update x i t)) (dY i x) (x i)) (t : ℝ) :
    (k : ℂ) * response (law ι) Y (expansion a c) t =
    (t : ℂ) * I * response (law ι) Y
      (fun x => ∑ i, partialExpansion a c i x * dY i x) t := by
  let f (x : ι → ℝ) := wave (t * Y x)
  let df (i : ι) (x : ι → ℝ) := ((dY i x : ℝ) : ℂ) * ((t : ℂ) * I) * f x
  have hD' (i : ι) (x : ι → ℝ) :
      HasDerivAt (fun z => f (Function.update x i z)) (df i x) (x i) := by
    have hw := wave_mul_deriv t (Y x)
    rw [← Function.update_eq_self i x] at hw
    have h := hw.scomp (x i) (hD i x)
    apply (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv
    · simp only [df, f, Complex.real_smul]
      rw [Function.update_eq_self, mul_comm (Y x) t]; ring
    · dsimp [f, Function.comp_def]
      rw [mul_comm t]
  have hFi (b : ι → ℕ) :
      Integrable (fun x => (mode b x : ℂ) * f x) (law ι) :=
    integrable_response _ hY ((memLp_mode b).integrable (by norm_num)) t
  have hP (b : ι → ℕ) (i : ι) :
      Integrable (fun x => mode b x * dY i x) (law ι) :=
    (memLp_mode b).integrable_mul (hdYi i)
  have hDFi (b : ι → ℕ) (i : ι) :
      Integrable (fun x => (mode b x : ℂ) * df i x) (law ι) := by
    apply ((integrable_response _ hY (hP b i) t).const_mul ((t : ℂ)*I)).congr
    exact ae_of_all _ fun x => by dsimp [df, f]; push_cast; ring
  have h := homogeneous_adjoint a c k ha f df hD' (fun j => hFi (a j))
    (fun j i _ => hFi (Function.update (a j) i (a j i-1)))
    (fun j i => hDFi (Function.update (a j) i (a j i-1)) i)
  change (k : ℂ) * response (law ι) Y (expansion a c) t = _ at h
  rw [h]
  unfold response
  rw [← integral_const_mul]
  simp only [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [df, f]; push_cast; ring
  · intro i _
    exact (integrable_response _ hY ((partialExpansion_memLp a c i).integrable_mul (hdYi i)) t).const_mul _

#print axioms expansion_memLp
#print axioms partialExpansion_memLp
#print axioms homogeneous_wave
end BKLMHermiteActualStein
