module

public import BKLMHeadMartingale
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section


open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal

namespace BKLMHeadMartingale
section Countable

variable {D : ℕ → Type*} [∀ i, MeasurableSpace (D i)]

def takeHead (n : ℕ) (x : ∀ i, D i) : ∀ i : {i // i < n}, D i := fun i => x i

def suffix (n : ℕ) (x : ∀ i, D i) : ∀ i : {i // n ≤ i}, D i := fun i => x i

def join (n : ℕ) (p : ∀ i : {i // i < n}, D i)
    (t : ∀ i : {i // n ≤ i}, D i) (i : ℕ) : D i :=
  if h : i < n then p ⟨i,h⟩ else t ⟨i,Nat.le_of_not_gt h⟩

omit [∀ i, MeasurableSpace (D i)] in
@[simp] theorem join_split (n : ℕ) (x : ∀ i, D i) :
    join n (takeHead n x) (suffix n x) = x := by
  funext i
  by_cases h : i < n <;> simp [join, takeHead, suffix, h]

theorem measurable_join (n : ℕ) :
    Measurable (fun z : (∀ i : {i // i < n}, D i) × (∀ i : {i // n ≤ i}, D i) =>
      join n z.1 z.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i < n
  · simp only [join, dif_pos h]
    exact (measurable_pi_apply (⟨i,h⟩ : {i // i < n})).comp measurable_fst
  · simp only [join, dif_neg h]
    exact (measurable_pi_apply (⟨i,Nat.le_of_not_gt h⟩ : {i // n ≤ i})).comp measurable_snd

theorem measurable_prefix (n : ℕ) : Measurable (takeHead (D := D) n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

theorem measurable_suffix (n : ℕ) : Measurable (suffix (D := D) n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

theorem comap_prefix (n : ℕ) :
    MeasurableSpace.comap (takeHead (D := D) n) inferInstance =
      ⨆ (i : ℕ) (_ : i < n), MeasurableSpace.comap (fun x : ∀ j, D j => x i) inferInstance := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_subtype

theorem comap_suffix (n : ℕ) :
    MeasurableSpace.comap (suffix (D := D) n) inferInstance =
      ⨆ (i : ℕ) (_ : n ≤ i), MeasurableSpace.comap (fun x : ∀ j, D j => x i) inferInstance := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_subtype

def heads : Filtration ℕ (inferInstance : MeasurableSpace (∀ i, D i)) where
  seq n := MeasurableSpace.comap (takeHead (D := D) n) inferInstance
  mono' := by
    intro n m h
    change MeasurableSpace.comap (takeHead n) _ ≤ MeasurableSpace.comap (takeHead m) _
    rw [comap_prefix, comap_prefix]
    exact iSup_le fun i => iSup_le fun hi => le_iSup_of_le i
      (le_iSup_of_le (hi.trans_le h) le_rfl)
  le' n := (measurable_prefix n).comap_le

@[simp] theorem heads_apply (n : ℕ) :
    heads (D := D) n = MeasurableSpace.comap (takeHead (D := D) n) inferInstance := rfl

theorem iSup_heads : (⨆ n, heads (D := D) n) = (inferInstance : MeasurableSpace (∀ i, D i)) := by
  apply le_antisymm (iSup_le heads.le)
  change (⨆ i, MeasurableSpace.comap (fun x : ∀ j, D j => x i) inferInstance) ≤ _
  exact iSup_le fun i => le_iSup_of_le (i+1) (by
    rw [heads_apply, comap_prefix]
    exact le_iSup_of_le i (le_iSup_of_le (Nat.lt_succ_self i) le_rfl))

theorem prefix_suffix_indep (ρ : ∀ i, Measure (D i))
    [∀ i, IsProbabilityMeasure (ρ i)] (n : ℕ) :
    IndepFun (takeHead n) (suffix n) (Measure.infinitePi ρ) := by
  change Indep (MeasurableSpace.comap (takeHead n) _) (MeasurableSpace.comap (suffix n) _) _
  rw [comap_prefix, comap_suffix]
  exact indep_iSup_of_disjoint (S := {i | i < n}) (T := {i | n ≤ i})
    (fun i => (measurable_pi_apply i).comap_le)
    (iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id))
    (Set.disjoint_left.mpr fun i hi hj => (not_lt_of_ge (show n ≤ i from hj) (show i < n from hi)))

#print axioms join_split
#print axioms iSup_heads
#print axioms prefix_suffix_indep

end Countable
end BKLMHeadMartingale
