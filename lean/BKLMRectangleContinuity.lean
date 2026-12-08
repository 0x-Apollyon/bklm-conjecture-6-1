module

public import BKLMRectangleL2

@[expose] public section


open MeasureTheory
noncomputable section
namespace BKLMRectangleContinuity
open BKLMRectangleL2

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
local notation "σ" => μ.prod ν

def value (f g h k : X × Y → ℂ) : ℂ :=
  ∫ p, (f p.1*k p.2)*(g (p.1.1,p.2.2)*h (p.2.1,p.1.2)) ∂(Measure.prod σ σ)

theorem integrable_kernel {f g h k : X × Y → ℂ}
    (hf : MemLp f 2 σ) (hg : MemLp g 2 σ) (hh : MemLp h 2 σ) (hk : MemLp k 2 σ) :
    Integrable (fun p : (X × Y) × (X × Y) =>
      (f p.1*k p.2)*(g (p.1.1,p.2.2)*h (p.2.1,p.1.2))) ((Measure.prod σ σ)) := by
  let B := fun p : (X × Y) × (X × Y) => g p.1 * h p.2
  have hC : MemLp (B ∘ cross (X := X) (Y := Y)) 2 ((Measure.prod σ σ)) :=
    (prod_memLp σ hg hh).comp_measurePreserving (cross_preserving μ ν)
  exact (prod_memLp σ hf hk).integrable_mul hC

theorem telescope (f f' g g' h h' k k' : X × Y → ℂ)
    (hf : MemLp f 2 σ) (hf' : MemLp f' 2 σ)
    (hg : MemLp g 2 σ) (hg' : MemLp g' 2 σ)
    (hh : MemLp h 2 σ) (hh' : MemLp h' 2 σ)
    (hk : MemLp k 2 σ) (hk' : MemLp k' 2 σ) :
    value μ ν f g h k - value μ ν f' g' h' k' =
    value μ ν (f-f') g h k + value μ ν f' (g-g') h k +
    value μ ν f' g' (h-h') k + value μ ν f' g' h' (k-k') := by
  let F (a b c d : X × Y → ℂ) (p : (X × Y) × (X × Y)) :=
    (a p.1*d p.2)*(b (p.1.1,p.2.2)*c (p.2.1,p.1.2))
  let A := F (f-f') g h k
  let B := F f' (g-g') h k
  let C := F f' g' (h-h') k
  let D := F f' g' h' (k-k')
  change (∫ p, F f g h k p ∂(Measure.prod σ σ)) -
      (∫ p, F f' g' h' k' p ∂(Measure.prod σ σ)) =
    (∫ p, A p ∂(Measure.prod σ σ)) + (∫ p, B p ∂(Measure.prod σ σ)) +
    (∫ p, C p ∂(Measure.prod σ σ)) + (∫ p, D p ∂(Measure.prod σ σ))
  have ai : Integrable A (Measure.prod σ σ) := integrable_kernel μ ν (hf.sub hf') hg hh hk
  have bi : Integrable B (Measure.prod σ σ) := integrable_kernel μ ν hf' (hg.sub hg') hh hk
  have ci : Integrable C (Measure.prod σ σ) := integrable_kernel μ ν hf' hg' (hh.sub hh') hk
  have di : Integrable D (Measure.prod σ σ) := integrable_kernel μ ν hf' hg' hh' (hk.sub hk')
  refine (integral_sub (integrable_kernel μ ν hf hg hh hk)
    (integrable_kernel μ ν hf' hg' hh' hk')).symm.trans ?_
  have he : F f g h k - F f' g' h' k' = A+B+C+D := by
    funext p
    dsimp [A,B,C,D,F]
    ring
  change (∫ p, (F f g h k - F f' g' h' k') p ∂(Measure.prod σ σ)) = _
  rw [he]
  exact (integral_add ((ai.add bi).add ci) di).trans
    (congrArg (· + _) ((integral_add (ai.add bi) ci).trans (congrArg (· + _) (integral_add ai bi))))

theorem perturbation (f f' g g' h h' k k' : X × Y → ℂ)
    (hf : MemLp f 2 σ) (hf' : MemLp f' 2 σ)
    (hg : MemLp g 2 σ) (hg' : MemLp g' 2 σ)
    (hh : MemLp h 2 σ) (hh' : MemLp h' 2 σ)
    (hk : MemLp k 2 σ) (hk' : MemLp k' 2 σ) :
    let N := fun u => Real.sqrt (energy σ u)
    ‖value μ ν f g h k - value μ ν f' g' h' k'‖ ≤
    N (f-f') * N g * N h * N k + N f' * N (g-g') * N h * N k +
    N f' * N g' * N (h-h') * N k + N f' * N g' * N h' * N (k-k') := by
  dsimp only
  rw [telescope μ ν f f' g g' h h' k k' hf hf' hg hg' hh hh' hk hk']
  have h₁ := rectangle_bound μ ν (f-f') g h k (hf.sub hf') hg hh hk
  have h₂ := rectangle_bound μ ν f' (g-g') h k hf' (hg.sub hg') hh hk
  have h₃ := rectangle_bound μ ν f' g' (h-h') k hf' hg' (hh.sub hh') hk
  have h₄ := rectangle_bound μ ν f' g' h' (k-k') hf' hg' hh' (hk.sub hk')
  refine (norm_add_le _ _).trans (add_le_add ?_ h₄)
  refine (norm_add_le _ _).trans (add_le_add ?_ h₃)
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

#print axioms telescope
#print axioms perturbation
end BKLMRectangleContinuity
