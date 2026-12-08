module

public import BKLMCanonicalFlatHead

@[expose] public section


open MeasureTheory ProbabilityTheory TopologicalSpace Set
open scoped ENNReal
noncomputable section
namespace BKLMFiniteSeedRecurrence
open BKLMHigherResidualPSD BKLMHigherCoefficient BKLMCanonicalPaddedMarginal
open BKLMCanonicalHeadPositivity BKLMCanonicalFlatHead

variable {A C H : Type*} [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace H]
variable (μA : Measure A) (μC : Measure C) (ν : Measure H)
variable [IsProbabilityMeasure μA] [IsProbabilityMeasure μC] [IsProbabilityMeasure ν]

/-- A and C are the independent common and residual Gaussian streams;
the two H coordinates are the common and shift phase variables. -/
theorem regroup_prod :
    MeasurePreserving
      (fun p : (A × C) × (H × H) => ((p.1.2,p.2.2), (p.1.1,p.2.1)))
      ((μA.prod μC).prod (ν.prod ν)) ((μC.prod ν).prod (μA.prod ν)) := by
  have a := measurePreserving_prodAssoc μA μC (ν.prod ν)
  have b1 := Measure.measurePreserving_swap (μ := μC) (ν := ν.prod ν)
  have b2 := measurePreserving_prodAssoc ν ν μC
  have b3 := (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := ν) (ν := μC))
  have b := (MeasurePreserving.id μA).prod (b3.comp (b2.comp b1))
  have c := ((measurePreserving_prodAssoc μA ν (μC.prod ν)).symm MeasurableEquiv.prodAssoc)
  have d := Measure.measurePreserving_swap (μ := μA.prod ν) (ν := μC.prod ν)
  exact d.comp (c.comp (b.comp a))

variable {L : Type*} [Fintype L]

theorem flat_split :
    MeasurePreserving
      (fun x : L × Seed → ℝ => ((fun p : L × Fin 3 => x (p.1,.inl p.2)),
        (fun p : L × I => x (p.1,.inr p.2))))
      (stdPi (L × Seed)) ((stdPi (L × Fin 3)).prod (stdPi (L × I))) := by
  let e := Equiv.prodSumDistrib L (Fin 3) I
  have a := measurePreserving_piCongrLeft (α := fun _ : (L × Fin 3) ⊕ (L × I) => ℝ)
    (fun _ => gaussianReal 0 1) e
  have b := measurePreserving_sumPiEquivProdPi (X := fun _ : (L × Fin 3) ⊕ (L × I) => ℝ)
    (fun _ => gaussianReal 0 1)
  exact b.comp a

section Phase
variable [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [T2Space H] [BorelSpace H] [SecondCountableTopology H] [CompactSpace H] [PseudoMetrizableSpace H]
variable (S : H →+ H) (hS : Continuous S)
variable [Measure.IsAddHaarMeasure ν]

def flatJointRead (d : L → ℕ) (r : Fin 3) (x : (L × Seed → ℝ) × (H × H)) :
    (L × Fin 3 → ℝ) × H :=
  (fun p => unmaskedRole (d p.1) r (fun u => x.1 (p.1,u)) p.2,
    x.2.1 + (![0,id,S] : Fin 3 → H → H) r x.2.2)

include hS in
theorem raw_seed_head_hit (d : L → ℕ) (B : Set ((L × Fin 3 → ℝ) × H))
    (hB : MeasurableSet B) (hBpos : 0 < ((stdPi (L × Fin 3)).prod ν) B) :
    0 < ((stdPi (L × Seed)).prod (ν.prod ν)) {p | ∀ j, flatJointRead S d j p ∈ B} := by
  have mp := (regroup_prod (stdPi (L × Fin 3)) (stdPi (L × I)) ν).comp
    ((flat_split (L := L)).prod (MeasurePreserving.id (ν.prod ν)))
  let P := ((L × I → ℝ) × H) × ((L × Fin 3 → ℝ) × H)
  let Q := {p : P | ∀ j, flatRole S d j p ∈ B}
  have hQ : MeasurableSet Q := by
    unfold Q
    rw [show {p : P | ∀ j, flatRole S d j p ∈ B} =
      ⋂ j : Fin 3, (fun p : P => flatRole S d j p) ⁻¹' B by ext p; simp]
    refine MeasurableSet.iInter fun j => hB.preimage ?_
    dsimp [P]
    unfold flatRole
    have hc (r : Fin 3) : Continuous (fun p => shift S d p r) :=
      (continuous_apply r).comp (shift_continuous S hS d)
    exact (by unfold scale; fun_prop : Continuous (fun p : P => (scale _ p.2.1, p.2.2))).measurable.add
      ((hc j).measurable.comp measurable_fst)
  have hh := flat_head_hit S hS ν d B hB hBpos
  change 0 < (((stdPi (L × I)).prod ν).prod ((stdPi (L × Fin 3)).prod ν)) Q at hh
  rw [← mp.map_eq, Measure.map_apply mp.measurable hQ] at hh
  convert hh using 2
  ext p
  change (∀ j, flatJointRead S d j p ∈ B) ↔
    (∀ j, flatRole S d j (((fun i : L × I => p.1 (i.1,.inr i.2)),p.2.2),
      ((fun i : L × Fin 3 => p.1 (i.1,.inl i.2)),p.2.1)) ∈ B)
  apply forall_congr'
  intro j
  have he : flatJointRead S d j p = flatRole S d j
    (((fun i : L × I => p.1 (i.1,.inr i.2)),p.2.2),
      ((fun i : L × Fin 3 => p.1 (i.1,.inl i.2)),p.2.1)) := by
    apply Prod.ext
    · funext i
      simpa [flatJointRead, flatRole, shift, scale] using
        unmaskedRole_split (d i.1) j i.2 (fun e => p.1 (i.1,e))
    · simp [flatJointRead, flatRole, shift]
  rw [he]

#print axioms raw_seed_head_hit
end Phase
end BKLMFiniteSeedRecurrence
