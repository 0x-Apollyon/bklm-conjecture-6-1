module

public import BKLMCanonicalHeadPositivity

@[expose] public section


open MeasureTheory ProbabilityTheory TopologicalSpace Set
open scoped NNReal ENNReal
noncomputable section
namespace BKLMCanonicalFlatHead
open BKLMHigherResidualPSD BKLMHigherCoefficient BKLMCanonicalHeadPositivity

def stdPi (A : Type*) [Fintype A] : Measure (A → ℝ) :=
  Measure.pi (fun _ : A => gaussianReal 0 1)

instance (A : Type*) [Fintype A] : IsProbabilityMeasure (stdPi A) := by
  unfold stdPi
  infer_instance

def scale (A : Type*) (x : A → ℝ) : A → ℝ :=
  fun i => Real.sqrt (1/12) * x i

theorem scale_map (A : Type*) [Fintype A] :
    (stdPi A).map (scale A) = Measure.pi (fun _ : A => gaussianReal 0 (1/12)) := by
  unfold stdPi scale
  rw [Measure.pi_map_pi (fun _ : A => by fun_prop)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/12)

variable {L H : Type*} [Fintype L] [AddCommGroup H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [CompactSpace H] [PseudoMetrizableSpace H]
variable (S : H →+ H) (hS : Continuous S) (ν : Measure H)
variable [IsProbabilityMeasure ν] [Measure.IsAddHaarMeasure ν]

def flatRole (d : L → ℕ) (r : Fin 3) (p : ((L × I → ℝ) × H) × ((L × Fin 3 → ℝ) × H)) :
    (L × Fin 3 → ℝ) × H :=
  (scale _ p.2.1, p.2.2) + shift S d p.1 r

include hS in
theorem flat_head_hit (d : L → ℕ) (B : Set ((L × Fin 3 → ℝ) × H))
    (hB : MeasurableSet B) (hBpos : 0 < ((stdPi (L × Fin 3)).prod ν) B) :
    0 < (((stdPi (L × I)).prod ν).prod ((stdPi (L × Fin 3)).prod ν))
      {p | ∀ j, flatRole S d j p ∈ B} := by
  let f : (L × Fin 3 → ℝ) × H → (L × Fin 3 → ℝ) × H :=
    Prod.map (scale _) id
  have hscale : Measurable (scale (L × Fin 3)) := by unfold scale; fun_prop
  have hf : Measurable f := hscale.prodMap measurable_id
  have hm : (((stdPi (L × Fin 3)).prod ν).map f) =
      (Measure.pi (fun _ : L × Fin 3 => gaussianReal 0 (1/12))).prod ν := by
    unfold f
    rw [← Measure.map_prod_map _ _ hscale measurable_id, scale_map, Measure.map_id]
  have hs := (shift_continuous S hS d).measurable
  have hhit := mixed_head_hit S hS d ν B hB hBpos
  change 0 < ((((stdPi (L × I)).prod ν).map (shift S d)).prod _) _ at hhit
  rw [← hm, Measure.map_prod_map _ _ hs hf] at hhit
  let P := (Fin 3 → (L × Fin 3 → ℝ) × H) × ((L × Fin 3 → ℝ) × H)
  have hA : MeasurableSet {p : P | ∀ j, p.2 + p.1 j ∈ B} := by
    rw [show {p : P | ∀ j, p.2 + p.1 j ∈ B} =
      ⋂ j : Fin 3, (fun p : P => p.2 + p.1 j) ⁻¹' B by ext p; simp]
    refine MeasurableSet.iInter fun j => hB.preimage ?_
    dsimp [P]
    fun_prop
  rw [Measure.map_apply (hs.prodMap hf) hA] at hhit
  exact hhit

#print axioms flat_head_hit
end BKLMCanonicalFlatHead
