module

public import BKLMActualFeatureClass
public import Mathlib.Data.Nat.Pairing
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMFeatureSelection
open BKLMActualFeatureClass BKLMSeedScore BKLMFiniteSeedUpdate

variable {I : Type*} (ι : I → Type*) [∀ i, Fintype (ι i)]

def merge (F : ℕ → Feature ι) : Feature ι where
  polynomial n := (F (Nat.unpair n).1).polynomial (Nat.unpair n).2
  phaseVector n := (F (Nat.unpair n).1).phaseVector (Nat.unpair n).2
  degree n := (F (Nat.unpair n).1).degree (Nat.unpair n).2
  degree_bound n := (F (Nat.unpair n).1).degree_bound (Nat.unpair n).2
  energy_bound n := (F (Nat.unpair n).1).energy_bound (Nat.unpair n).2

def select (j : ℕ) (v : CompactFeatures) : CompactFeatures :=
  (fun n => v.1 (Nat.pair j n),fun n => v.2 (Nat.pair j n))

theorem continuous_select (j : ℕ) : Continuous (select j) :=
  (continuous_pi fun n => (continuous_apply (Nat.pair j n)).comp continuous_fst).prodMk
    (continuous_pi fun n => (continuous_apply (Nat.pair j n)).comp continuous_snd)

theorem select_merge (F : ℕ → Feature ι) (j : ℕ) (i : I) (x : EuclideanSpace ℝ (ι i)) :
    select j (readFeatures ι (merge ι F) i x) = readFeatures ι (F j) i x := by
  simp [select,readFeatures,merge]

theorem common_features (a : ℕ → Samples ι) (ha : ∀ n, a n ∈ admissible ι) :
    ∃ (F : Feature ι) (r : ℕ → CompactFeatures → ℝ),
      (∀ n, Continuous (r n)) ∧ (∀ n v, r n v ∈ Set.Icc 0 1) ∧
      ∀ n i x, a n i x = r n (readFeatures ι F i x) := by
  classical
  have h (n : ℕ) := ha n
  choose F r hc hv hr using h
  refine ⟨merge ι F,fun j => r j ∘ select j,fun j => (hc j).comp (continuous_select j),
    fun j v => hv j (select j v),?_⟩
  intro j i x
  simpa only [Function.comp_apply,select_merge] using hr j i x

theorem admissible_midpoint {a b : Samples ι} (ha : a ∈ admissible ι) (hb : b ∈ admissible ι) :
    (fun i x => (a i x+b i x)/2) ∈ admissible ι := by
  let u : ℕ → Samples ι := fun n => if n = 0 then a else b
  have hu (n : ℕ) : u n ∈ admissible ι := by unfold u; split <;> assumption
  obtain ⟨F,r,hc,hv,he⟩ := common_features ι u hu
  refine ⟨F,fun v => (r 0 v+r 1 v)/2,(hc 0 |>.add (hc 1)).div_const _,?_,?_⟩
  · intro v
    exact ⟨by linarith [(hv 0 v).1,(hv 1 v).1],by linarith [(hv 0 v).2,(hv 1 v).2]⟩
  · intro i x
    have h0 := he 0 i x
    have h1 := he 1 i x
    simp only [u,if_pos rfl,one_ne_zero,if_false] at h0 h1
    simp only [h0,h1]

def zeroFeature : Feature ι where
  polynomial _ _ := 0
  phaseVector _ _ := 0
  degree _ := 0
  degree_bound _ _ := degreeWitness_zero 0
  energy_bound _ := ⟨0,fun _ => energy_zero.le⟩

theorem admissible_const (c : ℝ) (hc : c ∈ Set.Icc 0 1) :
    (fun _ _ => c) ∈ admissible ι :=
  ⟨zeroFeature ι,fun _ => c,continuous_const,fun _ => hc,fun _ _ => rfl⟩

#print axioms common_features
#print axioms admissible_midpoint
end BKLMFeatureSelection
