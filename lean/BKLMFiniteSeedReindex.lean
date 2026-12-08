module

public import BKLMFiniteSeedRecurrence
public import Mathlib.Probability.ProductMeasure

@[expose] public section


open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace BKLMFiniteSeedReindex
open BKLMCanonicalFlatHead

variable {L Q : Type*} [Fintype L] [Fintype Q]

theorem uncurry_standard :
    MeasurePreserving (MeasurableEquiv.curry L Q ℝ).symm
      (Measure.pi (fun _ : L => stdPi Q)) (stdPi (L × Q)) := by
  refine ⟨(MeasurableEquiv.curry L Q ℝ).symm.measurable, ?_⟩
  apply Eq.symm
  unfold stdPi
  apply Measure.pi_eq
  intro s hs
  have hp : (MeasurableEquiv.curry L Q ℝ).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : L => Set.univ.pi (fun q : Q => s (i,q))) := by
    ext x
    simp [MeasurableEquiv.curry, Set.mem_pi]
  rw [Measure.map_apply (MeasurableEquiv.curry L Q ℝ).symm.measurable (MeasurableSet.univ_pi hs),
    hp, Measure.pi_pi, Fintype.prod_prod_type]
  simp [Measure.pi_pi]

end BKLMFiniteSeedReindex
