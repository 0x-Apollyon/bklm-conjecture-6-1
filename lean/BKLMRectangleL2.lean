module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory

noncomputable section
namespace BKLMRectangleL2

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def cross : ((X × Y) × (X × Y)) ≃ᵐ ((X × Y) × (X × Y)) where
  toFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  invFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun p : (X × Y) × (X × Y) => ((p.1.1,p.2.2),(p.2.1,p.1.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : (X × Y) × (X × Y) => ((p.1.1,p.2.2),(p.2.1,p.1.2)))
    fun_prop

theorem cross_preserving (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν] :
    MeasurePreserving (cross (X := X) (Y := Y)) ((μ.prod ν).prod (μ.prod ν))
      ((μ.prod ν).prod (μ.prod ν)) := by
  have r₁ := (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ν μ ν))
  have r₂ := Measure.measurePreserving_swap (μ := ν.prod μ) (ν := ν)
  have r₃ := (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  have hr := r₃.comp (r₂.comp r₁)
  have h₁ := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have h₂ := (MeasurePreserving.id μ).prod hr
  have h₃ := MeasurePreserving.symm MeasurableEquiv.prodAssoc h₁
  exact h₃.comp (h₂.comp h₁)

variable {Z : Type*} [MeasurableSpace Z]

def energy (μ : Measure Z) (f : Z → ℂ) : ℝ := ∫ x, ‖f x‖^2 ∂μ

theorem energy_nonneg (μ : Measure Z) (f : Z → ℂ) : 0 ≤ energy μ f :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem prod_memLp (μ : Measure Z) [SigmaFinite μ] {f g : Z → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun p : Z × Z => f p.1 * g p.2) 2 (μ.prod μ) := by
  have hA := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hB := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hfs : AEStronglyMeasurable (fun p : Z × Z => f p.1) (μ.prod μ) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hgs : AEStronglyMeasurable (fun p : Z × Z => g p.2) (μ.prod μ) :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hF := hfs.mul hgs
  apply (memLp_two_iff_integrable_sq_norm hF).2
  simpa only [Pi.mul_apply, norm_mul, mul_pow] using hA.mul_prod hB

theorem prod_energy (μ : Measure Z) [SigmaFinite μ] (f g : Z → ℂ) :
    energy (μ.prod μ) (fun p : Z × Z => f p.1 * g p.2) = energy μ f * energy μ g := by
  unfold energy
  simp only [norm_mul, mul_pow]
  exact integral_prod_mul (fun x => ‖f x‖^2) (fun x => ‖g x‖^2)

/-- General rectangular four-kernel bound with no pointwise boundedness.
The opposite corner pairs are independent in the product measure;
one Cauchy--Schwarz inequality then handles the whole rectangle. -/
theorem rectangle_bound (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (f g h k : X × Y → ℂ)
    (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (hh : MemLp h 2 (μ.prod ν)) (hk : MemLp k 2 (μ.prod ν)) :
    let σ := μ.prod ν
    ‖∫ p, (f p.1*k p.2)*(g (p.1.1,p.2.2)*h (p.2.1,p.1.2)) ∂σ.prod σ‖ ≤
      Real.sqrt (energy σ f) * Real.sqrt (energy σ g) *
        Real.sqrt (energy σ h) * Real.sqrt (energy σ k) := by
  let σ := μ.prod ν
  let A := fun p : (X × Y) × (X × Y) => f p.1*k p.2
  let B := fun p : (X × Y) × (X × Y) => g p.1*h p.2
  let C := B ∘ (cross (X := X) (Y := Y))
  have hc := cross_preserving μ ν
  have hA : MemLp A 2 (σ.prod σ) := prod_memLp σ hf hk
  have hC : MemLp C 2 (σ.prod σ) := (prod_memLp σ hg hh).comp_measurePreserving hc
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := A) (g := C) (by simpa using hA) (by simpa using hC)
  simp only [Real.rpow_two] at hcs
  have hE : energy (σ.prod σ) C = energy σ g * energy σ h := by
    unfold energy
    change (∫ p, ‖B (cross p)‖^2 ∂σ.prod σ) = _
    exact (hc.integral_comp cross.measurableEmbedding (fun p => ‖B p‖^2)).trans
      (prod_energy σ g h)
  have hD : energy (σ.prod σ) A = energy σ f * energy σ k := prod_energy σ f k
  have hnorm : ‖∫ p, A p * C p ∂σ.prod σ‖ ≤ ∫ p, ‖A p‖ * ‖C p‖ ∂σ.prod σ := by
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun p => A p * C p)
  refine hnorm.trans (hcs.trans_eq ?_)
  change (energy (σ.prod σ) A) ^ (1/2:ℝ) * (energy (σ.prod σ) C) ^ (1/2:ℝ) = _
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hD, hE,
    Real.sqrt_mul (energy_nonneg _ _), Real.sqrt_mul (energy_nonneg _ _)]
  ring

#print axioms cross_preserving
#print axioms rectangle_bound
end BKLMRectangleL2
