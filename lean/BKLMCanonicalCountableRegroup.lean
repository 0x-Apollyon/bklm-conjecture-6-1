module

public import BKLMCanonicalObservable
public import BKLMCanonicalObservationLaw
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


open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace BKLMCanonicalCountableRegroup
open BKLMCanonicalCountableRecurrence BKLMCanonicalFlatHead
open BKLMHigherCoefficient

section
variable {H : Type} [MeasurableSpace H]
variable (ν : Measure H) [IsProbabilityMeasure ν]

def grouped (x : BKLMCanonicalObservationLaw.S → ℝ) (n : ℕ) (e : Seed) : ℝ :=
  x (Nat.unpair n,e)

theorem grouped_law :
    (Measure.infinitePi (fun _ : BKLMCanonicalObservationLaw.S => gaussianReal 0 1)).map grouped =
      Measure.infinitePi (fun _ : ℕ => stdPi Seed) := by
  let e := Nat.pairEquiv
  let f := MeasurableEquiv.curry (ℕ × ℕ) Seed ℝ
  let g := MeasurableEquiv.piCongrLeft (fun _ : ℕ => Seed → ℝ) e
  have h1 : (Measure.infinitePi (fun _ : BKLMCanonicalObservationLaw.S => gaussianReal 0 1)).map f =
      Measure.infinitePi (fun _ : ℕ × ℕ => stdPi Seed) := by
    have h := Measure.infinitePi_map_curry
      (fun (_ : ℕ × ℕ) (_ : Seed) => gaussianReal 0 1)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have h2 : (Measure.infinitePi (fun _ : ℕ × ℕ => stdPi Seed)).map g =
      Measure.infinitePi (fun _ : ℕ => stdPi Seed) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => stdPi Seed) e
  rw [← h2, ← h1, Measure.map_map g.measurable f.measurable]
  congr 1
  funext x n u
  simp [grouped,g,f,e,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,Nat.pairEquiv,
    MeasurableEquiv.curry, Equiv.curry]
  rfl

def consSeed (p : (H × H) × (ℕ → Seed → ℝ)) : (n : ℕ) → Z H n
  | 0 => p.1
  | n+1 => p.2 n

theorem measurable_consSeed : Measurable (consSeed (H := H)) := by
  refine Measurable.of_eval fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

theorem consSeed_law :
    ((ν.prod ν).prod (Measure.infinitePi fun _ : ℕ => stdPi Seed)).map consSeed =
      Measure.infinitePi (μ ν) := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  let z : Set (H × H) := if 0 ∈ s then t 0 else Set.univ
  let r := (s.erase 0).image Nat.pred
  let tt : ℕ → Set (Seed → ℝ) := fun n : ℕ => t (n+1)
  have hpre : consSeed ⁻¹' (s : Set ℕ).pi t = z ×ˢ (r : Set ℕ).pi tt := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro hp
      constructor
      · by_cases h : 0 ∈ s
        · rw [show z = t 0 by simp [z,h]; rfl]
          exact hp 0 h
        · simp [z,h]
      · intro n hn
        obtain ⟨j,hj,hjn⟩ := Finset.mem_image.mp hn
        have hjne : j ≠ 0 := (Finset.mem_erase.mp hj).1
        change Nat.pred j = n at hjn
        have hjm : j = n+1 := by
          exact (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hjne)).symm.trans (congrArg Nat.succ hjn)
        subst j
        exact hp (n+1) ((Finset.mem_erase.mp hj).2)
    · rintro ⟨hp0,hps⟩ j hj
      cases j with
      | zero =>
        rw [show z = t 0 by simp [z,hj]; rfl] at hp0
        exact hp0
      | succ n => exact hps n (Finset.mem_image.mpr ⟨n+1,Finset.mem_erase.mpr
          ⟨Nat.succ_ne_zero n,hj⟩,rfl⟩)
  rw [Measure.map_apply measurable_consSeed (.pi s.countable_toSet fun i _ => ht i),
    hpre, Measure.prod_prod]
  rw [Measure.infinitePi_pi (fun _ : ℕ => stdPi Seed) (t := tt)
    (fun i _ => ht (i+1))]
  have hinj : Set.InjOn Nat.pred ↑(s.erase 0) := by
    intro i hi j hj he
    have h1 := (Finset.mem_erase.mp hi).1
    have h2 := (Finset.mem_erase.mp hj).1
    exact (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h1)).symm.trans
      ((congrArg Nat.succ he).trans (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h2)))
  have hprod : (∏ i ∈ r, stdPi Seed (tt i)) = ∏ i ∈ s.erase 0, μ ν i (t i) := by
    unfold r
    rw [Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro i hi
    have hi0 := (Finset.mem_erase.mp hi).1
    cases i with
    | zero => exact (hi0 rfl).elim
    | succ i => rfl
  rw [hprod]
  by_cases h : 0 ∈ s
  · rw [show z = t 0 by simp [z,h]; rfl, ← Finset.mul_prod_erase _ _ h]
    rfl
  · rw [show z = Set.univ by simp [z,h], measure_univ, one_mul, Finset.erase_eq_of_notMem h]

def regroup (p : (H × H) × (BKLMCanonicalObservationLaw.S → ℝ)) :
    (n : ℕ) → Z H n := consSeed (p.1, grouped p.2)

theorem regroup_law :
    ((ν.prod ν).prod (Measure.infinitePi (fun _ : BKLMCanonicalObservationLaw.S =>
      gaussianReal 0 1))).map regroup = Measure.infinitePi (μ ν) := by
  have hmeas : Measurable grouped := by unfold grouped; fun_prop
  have h1 := Measure.map_prod_map (ν.prod ν)
    (Measure.infinitePi (fun _ : BKLMCanonicalObservationLaw.S => gaussianReal 0 1))
    measurable_id hmeas
  rw [Measure.map_id, grouped_law] at h1
  rw [← consSeed_law ν, h1, Measure.map_map measurable_consSeed (measurable_id.prodMap hmeas)]
  rfl

#print axioms regroup_law
end
end BKLMCanonicalCountableRegroup
