module

public import BKLMHermiteAdjoint
public import BKLMPlaneWaveStein

@[expose] public section


open MeasureTheory ProbabilityTheory Polynomial Complex
open scoped NNReal

noncomputable section
namespace BKLMHermitePlaneWave
open BKLMHermiteMehler BKLMHermiteOrthogonal BKLMHermiteAdjoint BKLMPlaneWaveStein

local notation "γ" => gaussianReal 0 1

theorem wave_deriv (y : ℝ) : HasDerivAt wave (I * wave y) y := by
  have h := wave_mul_deriv 1 y
  simpa using h

theorem polynomial_adjoint (n : ℕ) (p : Polynomial ℝ) (t : ℝ) :
    (∫ x, (H (n+1) x : ℂ) * wave (t*p.eval x) ∂γ) =
      (t:ℂ) * I * ∫ x, ((H n x * p.derivative.eval x : ℝ) : ℂ) * wave (t*p.eval x) ∂γ := by
  let f (x : ℝ) := wave (t*p.eval x)
  let f' (x : ℝ) := (t:ℂ) * I * ((p.derivative.eval x : ℝ) : ℂ) * wave (t*p.eval x)
  have hder (x : ℝ) : HasDerivAt f (f' x) x := by
    have h := (wave_deriv (t*p.eval x)).scomp x ((p.hasDerivAt x).const_mul t)
    change HasDerivAt f _ x at h
    exact h.congr_deriv (by simp [f', Complex.real_smul]; ring)
  have hp : Measurable (fun x : ℝ => p.eval x) := by fun_prop
  have hi (m : ℕ) : Integrable (H m) γ := by
    simpa using polynomial_integrable (hpoly m) 0 1
  have h0 (m : ℕ) : Integrable (fun x => (H m x : ℂ) * f x) γ :=
    integrable_response γ hp (hi m) t
  have h1 : Integrable (fun x => H n x * p.derivative.eval x) γ := by
    simpa using polynomial_integrable (hpoly n * p.derivative) 0 1
  have h2 : Integrable (fun x => (H n x : ℂ) * f' x) γ := by
    apply ((integrable_response γ hp h1 t).const_mul ((t : ℂ)*I)).congr
    exact ae_of_all _ fun x => by dsimp [f']; push_cast; ring
  rw [hermite_adjoint n f f' hder (h0 n) (h0 (n+1)) h2, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp [f']; push_cast; ring)

#print axioms polynomial_adjoint
end BKLMHermitePlaneWave
