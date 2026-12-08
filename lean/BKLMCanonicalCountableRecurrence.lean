module

public import BKLMFiniteSeedReindex
public import BKLMCountableRecurrence

@[expose] public section


open MeasureTheory ProbabilityTheory TopologicalSpace Set
open scoped ENNReal
noncomputable section
namespace BKLMCanonicalCountableRecurrence
open BKLMHigherCoefficient BKLMCanonicalPaddedMarginal BKLMCanonicalFlatHead BKLMFiniteSeedRecurrence
open BKLMFiniteSeedReindex

variable {H : Type} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [T2Space H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [CompactSpace H] [PseudoMetrizableSpace H]
variable (ν : Measure H) [IsProbabilityMeasure ν] [Measure.IsAddHaarMeasure ν]
variable (S : H →+ H) (hS : Continuous S)

def PhaseRead (r : Fin 3) (p : H × H) : H :=
  p.1 + (![0,id,S] : Fin 3 → H → H) r p.2

omit [T2Space H] [PseudoMetrizableSpace H] in
include hS in
theorem phase_measurePreserving (r : Fin 3) :
    MeasurePreserving (PhaseRead S r) (ν.prod ν) ν := by
  have hd : Continuous ((![0,id,S] : Fin 3 → H → H) r) := by
    fin_cases r
    · exact continuous_const
    · exact continuous_id
    · exact hS
  have hm : Measurable (PhaseRead S r) := measurable_fst.add (hd.measurable.comp measurable_snd)
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hm hB, Measure.prod_apply_symm (hm hB)]
  have he (δ : H) :
      ν ((fun x => (x,δ)) ⁻¹' ((PhaseRead S r) ⁻¹' B)) = ν B := by
    change ν ((fun x => x + (![(0 : H → H),id,S] : Fin 3 → H → H) r δ) ⁻¹' B) = _
    rw [← Measure.map_apply (by fun_prop) hB, map_add_right_eq_self]
  simp [he]

def D (H : Type) : ℕ → Type | 0 => H | _+1 => Fin 3 → ℝ
def Z (H : Type) : ℕ → Type | 0 => H × H | _+1 => Seed → ℝ

instance (n : ℕ) : MeasurableSpace (D H n) := by
  cases n <;> unfold D <;> infer_instance

instance (n : ℕ) : MeasurableSpace (Z H n) := by
  cases n <;> unfold Z <;> infer_instance

def μ : (n : ℕ) → Measure (Z H n)
  | 0 => ν.prod ν
  | _+1 => stdPi Seed

def nu : (n : ℕ) → Measure (D H n)
  | 0 => ν
  | _+1 => stdPi (Fin 3)

instance (n : ℕ) : IsProbabilityMeasure (μ ν n) := by
  cases n with
  | zero => change IsProbabilityMeasure (ν.prod ν); infer_instance
  | succ n => change IsProbabilityMeasure (stdPi Seed); infer_instance
instance (n : ℕ) : IsProbabilityMeasure (nu ν n) := by
  cases n with
  | zero => change IsProbabilityMeasure ν; infer_instance
  | succ n => change IsProbabilityMeasure (stdPi (Fin 3)); infer_instance

def read (d : ℕ → ℕ) : (n : ℕ) → Fin 3 → Z H n → D H n
  | 0, r => PhaseRead S r
  | n+1, r => unmaskedRole (d n) r

omit [T2Space H] [PseudoMetrizableSpace H] in
include hS in
theorem read_preserving (d : ℕ → ℕ) (n : ℕ) (r : Fin 3) :
    MeasurePreserving (read S d n r) (μ ν n) (nu ν n) := by
  cases n with
  | zero => exact phase_measurePreserving ν S hS r
  | succ n =>
    change MeasurePreserving (unmaskedRole (d n) r) (stdPi Seed) (stdPi (Fin 3))
    refine ⟨?_, unmaskedRole_law (d n) r⟩
    unfold unmaskedRole
    fun_prop

def marginalFin (m : ℕ) :
    ((i : Fin (m+1)) → D H i.val) ≃ᵐ (Fin m × Fin 3 → ℝ) × H :=
  (MeasurableEquiv.piFinSuccAbove (fun i => D H i.val) 0).trans
    (MeasurableEquiv.prodComm.trans ((MeasurableEquiv.curry (Fin m) (Fin 3) ℝ).symm.prodCongr
      (MeasurableEquiv.refl H)))

def jointFin (m : ℕ) :
    ((i : Fin (m+1)) → Z H i.val) ≃ᵐ (Fin m × Seed → ℝ) × (H × H) :=
  (MeasurableEquiv.piFinSuccAbove (fun i => Z H i.val) 0).trans
    (MeasurableEquiv.prodComm.trans ((MeasurableEquiv.curry (Fin m) Seed ℝ).symm.prodCongr
      (MeasurableEquiv.refl (H × H))))

omit [IsTopologicalAddGroup H] [T2Space H] [BorelSpace H] [SecondCountableTopology H]
  [PseudoMetrizableSpace H] in
theorem marginalFin_mp (m : ℕ) :
    MeasurePreserving (marginalFin (H := H) m)
      (Measure.pi fun i : Fin (m+1) => nu ν i.val)
      ((stdPi (Fin m × Fin 3)).prod ν) := by
  have a := measurePreserving_piFinSuccAbove (fun i : Fin (m+1) => nu ν i.val) 0
  have b := Measure.measurePreserving_swap (μ := ν)
    (ν := Measure.pi (fun _ : Fin m => stdPi (Fin 3)))
  have c := (uncurry_standard (L := Fin m) (Q := Fin 3)).prod (MeasurePreserving.id ν)
  exact c.comp (b.comp a)

omit [IsTopologicalAddGroup H] [T2Space H] [BorelSpace H] [SecondCountableTopology H]
  [PseudoMetrizableSpace H] in
theorem jointFin_mp (m : ℕ) :
    MeasurePreserving (jointFin (H := H) m)
      (Measure.pi fun i : Fin (m+1) => μ ν i.val)
      ((stdPi (Fin m × Seed)).prod (ν.prod ν)) := by
  have a := measurePreserving_piFinSuccAbove (fun i : Fin (m+1) => μ ν i.val) 0
  have b := Measure.measurePreserving_swap (μ := ν.prod ν)
    (ν := Measure.pi (fun _ : Fin m => stdPi Seed))
  have c := (uncurry_standard (L := Fin m) (Q := Seed)).prod (MeasurePreserving.id (ν.prod ν))
  exact c.comp (b.comp a)

omit [TopologicalSpace H] [IsTopologicalAddGroup H] [T2Space H] [BorelSpace H]
  [SecondCountableTopology H] [CompactSpace H] [PseudoMetrizableSpace H] in
theorem finite_commute (d : ℕ → ℕ) (m : ℕ) (r : Fin 3)
    (x : (i : Fin (m+1)) → Z H i.val) :
    marginalFin m (fun i => read S d i.val r (x i)) =
      flatJointRead S (fun i : Fin m => d i.val) r (jointFin m x) := by
  apply Prod.ext
  · funext i
    rfl
  · rfl

include hS in
theorem fin_hit (d : ℕ → ℕ) (m : ℕ) (B : Set ((i : Fin (m+1)) → D H i.val))
    (hB : MeasurableSet B)
    (hp : 0 < (Measure.pi fun i : Fin (m+1) => nu ν i.val) B) :
    0 < (Measure.pi fun i : Fin (m+1) => μ ν i.val)
      {x | ∀ r, (fun i : Fin (m+1) => read S d i.val r (x i)) ∈ B} := by
  let F := marginalFin (H := H) m
  let B' := F.symm ⁻¹' B
  have hB' : MeasurableSet B' := F.symm.measurable hB
  have hpre : F ⁻¹' B' = B := by ext x; simp [B']
  have hm := marginalFin_mp ν m
  change MeasurePreserving F _ _ at hm
  have hp' : 0 < ((stdPi (Fin m × Fin 3)).prod ν) B' := by
    rw [← hm.map_eq, Measure.map_apply hm.measurable hB', hpre]
    exact hp
  have hh := raw_seed_head_hit ν S hS (fun i : Fin m => d i.val) B' hB' hp'
  let E := {x : (Fin m × Seed → ℝ) × (H × H) |
    ∀ r, flatJointRead S (fun i : Fin m => d i.val) r x ∈ B'}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ r : Fin 3, flatJointRead S (fun i : Fin m => d i.val) r ⁻¹' B' by ext x; simp [E]]
    refine MeasurableSet.iInter fun r => hB'.preimage ?_
    unfold flatJointRead
    refine (measurable_pi_lambda _ fun i => ?_).prodMk ?_
    · unfold unmaskedRole
      fun_prop
    · fin_cases r
      · exact measurable_snd.fst.add measurable_const
      · exact measurable_snd.fst.add measurable_snd.snd
      · exact measurable_snd.fst.add (hS.measurable.comp measurable_snd.snd)
  change 0 < ((stdPi (Fin m × Seed)).prod (ν.prod ν)) E at hh
  have hj := jointFin_mp ν m
  rw [← hj.map_eq, Measure.map_apply hj.measurable hE] at hh
  convert hh using 2
  ext x
  change (∀ r, _) ↔ (∀ r, flatJointRead S (fun i : Fin m => d i.val) r (jointFin m x) ∈ B')
  apply forall_congr'
  intro r
  rw [← finite_commute S d m r]
  change _ ↔ (fun i : Fin (m+1) => read S d i.val r (x i)) ∈ F ⁻¹' B'
  rw [hpre]

include hS in
theorem fin_hit_any (d : ℕ → ℕ) (n : ℕ) (B : Set ((i : Fin n) → D H i.val))
    (hB : MeasurableSet B) (hp : 0 < (Measure.pi fun i : Fin n => nu ν i.val) B) :
    0 < (Measure.pi fun i : Fin n => μ ν i.val)
      {x | ∀ r, (fun i : Fin n => read S d i.val r (x i)) ∈ B} := by
  cases n with
  | zero =>
    have hn : Set.Nonempty B := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty] at hp
      exact lt_irrefl _ hp
    obtain ⟨x,hx⟩ := hn
    have he : {z : (i : Fin 0) → Z H i.val |
        ∀ r, (fun i : Fin 0 => read S d i.val r (z i)) ∈ B} = Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro r
      convert hx using 1
    rw [he, measure_univ]
    exact zero_lt_one
  | succ n => exact fin_hit ν S hS d n B hB hp

def finSetEquiv (n : ℕ) : Fin n ≃ {i : ℕ // i < n} :=
  ⟨fun j => ⟨j.val,j.isLt⟩, fun i => ⟨i.val,i.property⟩,
    fun _ => Fin.ext rfl, fun _ => Subtype.ext rfl⟩

include hS in
theorem finite_head_hit (d : ℕ → ℕ) (n : ℕ)
    (B : Set (∀ i : {i : ℕ // i < n}, D H i.val)) (hB : MeasurableSet B)
    (hp : 0 < (Measure.infinitePi fun i : {i : ℕ // i < n} => nu ν i.val) B) :
    0 < (Measure.infinitePi fun i : {i : ℕ // i < n} => μ ν i.val)
      {x | ∀ r, (fun i : {i : ℕ // i < n} => read S d i.val r (x i)) ∈ B} := by
  let : Fintype {i : ℕ // i < n} := Fintype.ofEquiv (Fin n) (finSetEquiv n)
  rw [Measure.infinitePi_eq_pi] at hp ⊢
  let f : ((i : Fin n) → D H i.val) ≃ᵐ ((i : {i : ℕ // i < n}) → D H i.val) :=
    MeasurableEquiv.piCongrLeft (fun i : {i : ℕ // i < n} => D H i.val) (finSetEquiv n)
  let g : ((i : Fin n) → Z H i.val) ≃ᵐ ((i : {i : ℕ // i < n}) → Z H i.val) :=
    MeasurableEquiv.piCongrLeft (fun i : {i : ℕ // i < n} => Z H i.val) (finSetEquiv n)
  have hf : MeasurePreserving f (Measure.pi fun i : Fin n => nu ν i.val)
      (Measure.pi fun i : {i : ℕ // i < n} => nu ν i.val) := measurePreserving_piCongrLeft
    (fun i : {i : ℕ // i < n} => nu ν i.val) (finSetEquiv n)
  have hg : MeasurePreserving g (Measure.pi fun i : Fin n => μ ν i.val)
      (Measure.pi fun i : {i : ℕ // i < n} => μ ν i.val) := measurePreserving_piCongrLeft
    (fun i : {i : ℕ // i < n} => μ ν i.val) (finSetEquiv n)
  have hp' : 0 < (Measure.pi fun i : Fin n => nu ν i.val) (f ⁻¹' B) := by
    rw [← hf.map_eq, Measure.map_apply hf.measurable hB] at hp
    exact hp
  have hhit := fin_hit_any ν S hS d n (f ⁻¹' B) (hf.measurable hB) hp'
  let E := {x : (i : {i : ℕ // i < n}) → Z H i.val |
    ∀ r, (fun i : {i : ℕ // i < n} => read S d i.val r (x i)) ∈ B}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ r : Fin 3, (fun (x : (i : {i : ℕ // i < n}) → Z H i.val) (i : {i : ℕ // i < n}) => read S d i.val r (x i)) ⁻¹' B by
      ext x; simp [E]]
    exact MeasurableSet.iInter fun r => hB.preimage (measurable_pi_lambda _ fun i =>
      (read_preserving ν S hS d i.val r).measurable.comp (measurable_pi_apply i))
  change 0 < (Measure.pi fun i : {i : ℕ // i < n} => μ ν i.val) E
  rw [← hg.map_eq, Measure.map_apply hg.measurable hE]
  exact hhit

include hS in
theorem countable_head_recurrence (d : ℕ → ℕ)
    (A : Set ((n : ℕ) → D H n)) (hA : MeasurableSet A)
    (hpos : 0 < (Measure.infinitePi (nu ν)) A) :
    0 < (Measure.infinitePi (μ ν)) (BKLMHeadMartingale.hit
      (BKLMHeadMartingale.roles (read S d)) A) :=
  BKLMHeadMartingale.countable_product_of_finite_heads (μ ν) (nu ν) (read S d)
    (read_preserving ν S hS d) (finite_head_hit ν S hS d) hA hpos

#print axioms countable_head_recurrence
#print axioms read_preserving
end BKLMCanonicalCountableRecurrence
