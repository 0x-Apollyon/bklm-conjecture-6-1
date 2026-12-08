module

public import BKLMPlaneWaveStein

@[expose] public section


open MeasureTheory Complex
noncomputable section
namespace BKLMFiniteSteinSum
open BKLMPlaneWaveStein

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

def linearProbe (c : J → ℝ) (W : J → Ω → ℝ) (x : Ω) : ℝ := ∑ j, c j * W j x

def contractionSum (c : J → ℝ) (B : J → Ω → ℝ) :=
  linearProbe c B

theorem response_linearProbe (μ : Measure Ω) (c : J → ℝ) (Y : Ω → ℝ)
    (W : J → Ω → ℝ) (hY : Measurable Y) (hW : ∀ j, Integrable (W j) μ) (t : ℝ) :
    response μ Y (linearProbe c W) t = ∑ j, (c j : ℂ) * response μ Y (W j) t := by
  unfold response
  have he (x : Ω) : ((linearProbe c W x : ℝ) : ℂ) * wave (t * Y x) =
      ∑ j, (c j : ℂ) * ((W j x : ℂ) * wave (t * Y x)) := by
    simp only [linearProbe, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
  · exact fun j _ => (integrable_response μ hY (hW j) t).const_mul _

/-- Assemble the Stein identity for a linear probe from the adjoint identities
of its individual homogeneous components. The entry B j is the dot product
of the gradient of W j with the probe gradient, divided by its degree. -/
theorem probe_stein (μ : Measure Ω) (c : J → ℝ) (W B : J → Ω → ℝ)
    (hY : Measurable (linearProbe c W)) (hW : ∀ j, Integrable (W j) μ)
    (hB : ∀ j, Integrable (B j) μ) (t : ℝ)
    (h : ∀ j, response μ (linearProbe c W) (W j) t =
       (t : ℂ) * I * response μ (linearProbe c W) (B j) t) :
    response μ (linearProbe c W) (linearProbe c W) t =
      (t : ℂ) * I * response μ (linearProbe c W) (contractionSum c B) t := by
  rw [contractionSum, response_linearProbe μ c _ W hY hW,
    response_linearProbe μ c _ B hY hB, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]; ring

#print axioms response_linearProbe
#print axioms probe_stein
end BKLMFiniteSteinSum
