module

public import BKLMBoxContinuityNorm
public import BKLMContinuousBox

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
noncomputable section
namespace BKLMBoxExactCompatibility
open BKLMBoxDefinitions BKLMBoxContinuityNorm BKLMHermiteTensor
variable {ι : Type*} [Fintype ι]
local notation "X" => (ι → ℝ)
local notation "γ" => law ι

def middleSwap (p : (X × X) × (X × X)) : (X × X) × (X × X) :=
  ((p.1.1,p.2.1),(p.1.2,p.2.2))

theorem middleSwap_preserving : MeasurePreserving (middleSwap (ι := ι))
    (((Measure.prod γ γ)).prod ((Measure.prod γ γ))) (((Measure.prod γ γ)).prod ((Measure.prod γ γ))) := by
  let μ := law ι
  have A := measurePreserving_prodAssoc μ μ (μ.prod μ)
  have B₁ := (measurePreserving_prodAssoc μ μ μ).symm MeasurableEquiv.prodAssoc
  have B₂ := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id μ)
  have B₃ := measurePreserving_prodAssoc μ μ μ
  have B := (MeasurePreserving.id μ).prod (B₃.comp (B₂.comp B₁))
  exact (A.symm MeasurableEquiv.prodAssoc).comp (B.comp A)

theorem standard_box (f : X → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    BKLMContinuousBox.box (law ι) (law ι) (mid f) = boxValue f := by
  have hm : Measurable (mid f) := hf.comp (mid_preserving (ι := ι)).measurable
  have H := BKLMContinuousBox.box_cast_eq_quad (law ι) (law ι) hm
    (fun z => hb (BKLMHermiteKernelMatrix.midpoint midpointScale z.1 z.2))
  apply_fun Complex.re at H
  rw [Complex.ofReal_re] at H
  rw [H]
  apply congrArg Complex.re
  let F := mid f
  let Q : (X × X) × (X × X) → ℂ := fun p =>
    (F p.1 * F p.2)*(conj (F (p.1.1,p.2.2))*conj (F (p.2.1,p.1.2)))
  have hQ : Measurable Q := by
    dsimp [Q]
    have hFM : Measurable F := hm
    fun_prop
  change (∫ p, (F (p.2.1,p.1.1) * conj (F (p.2.1,p.1.2))) *
        conj (F (p.2.2,p.1.1) * conj (F (p.2.2,p.1.2))) ∂((Measure.prod γ γ)).prod ((Measure.prod γ γ))) =
    ∫ p, Q p ∂((Measure.prod γ γ)).prod ((Measure.prod γ γ))
  have ht := middleSwap_preserving (ι := ι)
  have he : (∫ p, Q p ∂((Measure.prod γ γ)).prod ((Measure.prod γ γ))) =
      ∫ p, Q (middleSwap p) ∂((Measure.prod γ γ)).prod ((Measure.prod γ γ)) := by
    nth_rw 1 [← ht.map_eq]
    exact integral_map ht.measurable.aemeasurable hQ.aestronglyMeasurable
  rw [he]
  apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have swap (x y : X) : F (x,y) = F (y,x) := by
    unfold F mid BKLMHermiteKernelMatrix.midpoint
    congr 1
    funext i
    rw [add_comm]
  simp only [Q, middleSwap, map_mul, Complex.conj_conj,
    swap p.2.1 p.1.1, swap p.2.2 p.1.2, swap p.2.1 p.1.2, swap p.2.2 p.1.1]
  ring

#print axioms standard_box
end BKLMBoxExactCompatibility
