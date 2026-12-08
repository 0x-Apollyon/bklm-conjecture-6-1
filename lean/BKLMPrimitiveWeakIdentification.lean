module

public import BKLMCompat
public import BKLMPlaneWaveStein
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.RCLike.BoundedContinuous
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.RCLike
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Star.Real
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology

noncomputable section
namespace BKLMPrimitiveWeakIdentification

open BKLMPlaneWaveStein
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def probe (q : StrongDual ℝ E) : E →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => wave (q x), continuous_wave.comp q.continuous⟩ 2
    (fun x y => by
      change dist (wave (q x)) (wave (q y)) ≤ 2
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans_eq (by simp [norm_wave]; norm_num))

theorem weak_charFunDual {I : Type*} {L : Filter I} {ξ : I → ProbabilityMeasure E}
    {ν : ProbabilityMeasure E} (hlim : Tendsto ξ L (𝓝 ν)) (q : StrongDual ℝ E) :
    Tendsto (fun i => charFunDual (ξ i).toMeasure q) L (𝓝 (charFunDual ν.toMeasure q)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim (probe q)



/-- Identify an existing weak limit by every real linear projection. In the
BKLM application the `X i` are finite lists on the same coupled seeds, not
independently sampled marginal coordinates. No invertibility of the target
covariance is assumed. -/
theorem identify [SecondCountableTopology E] [CompleteSpace E] {I : Type*} {L : Filter I} [L.NeBot]
    (Ω : I → Type*) [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : ∀ i, Ω i → E) (hX : ∀ i, Measurable (X i))
    (ν G : ProbabilityMeasure E)
    (hlim : Tendsto (fun i => ProbabilityMeasure.map ⟨μ i, inferInstance⟩ (hX i).fn)
      L (𝓝 ν))
    (v : StrongDual ℝ E → ℝ)
    (hG : ∀ q, charFunDual G.toMeasure q = (Real.exp (-(v q / 2)) : ℂ))
    (S : ∀ (_q : StrongDual ℝ E) (i : I), Ω i → ℝ)
    (a : StrongDual ℝ E → I → ℝ)
    (hYi : ∀ (q : StrongDual ℝ E) i, Integrable (fun x => q (X i x)) (μ i))
    (hS : ∀ q i, Integrable (S q i) (μ i))
    (ha : ∀ q i, 0 ≤ a q i)
    (hav : ∀ q, Tendsto (a q) L (𝓝 (v q)))
    (hδ : ∀ q, Tendsto (fun i => ∫ x, ‖S q i x - a q i‖ ∂μ i) L (𝓝 0))
    (hstein : ∀ (q : StrongDual ℝ E) (i : I) (s : ℝ),
       response (μ i) (fun x => q (X i x)) (fun x => q (X i x)) s =
       (s : ℂ) * Complex.I * response (μ i) (fun x => q (X i x)) (S q i) s) : ν = G := by
  apply Subtype.ext
  let : IsProbabilityMeasure ν.toMeasure := ν.prop
  let : IsProbabilityMeasure G.toMeasure := G.prop
  change ν.toMeasure = G.toMeasure
  apply Measure.ext_of_charFunDual
  funext q
  have h1 (i : I) : charFunDual
      (ProbabilityMeasure.map ⟨μ i, inferInstance⟩ (hX i).fn).toMeasure q =
      characteristic (μ i) (fun x => q (X i x)) 1 := by
    change charFunDual ((μ i).map (X i)) q = _
    rw [charFunDual_apply, integral_map (hX i).aemeasurable]
    · simp [characteristic, wave]
    · exact (continuous_wave.comp q.continuous).measurable.aestronglyMeasurable
  have hc := weak_charFunDual hlim q
  simp only [h1] at hc
  let b (i : I) : ℂ := (Real.exp (-(a q i / 2)) : ℂ)
  have hb : Tendsto b L (𝓝 (Real.exp (-(v q / 2)) : ℂ)) := by
    have hcont : Continuous (fun x : ℝ => (Real.exp (-(x/2)) : ℂ)) := by fun_prop
    exact hcont.continuousAt.tendsto.comp (hav q)
  have herr : Tendsto (fun i => characteristic (μ i) (fun x => q (X i x)) 1 - b i)
      L (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun i => (1/2 : ℝ) * ∫ x, ‖S q i x - a q i‖ ∂μ i) (.of_forall fun _ => norm_nonneg _) (.of_forall fun i => ?_) ?_
    · simpa [b, Function.comp_def] using compare_of_stein (μ i) (q.continuous.measurable.comp (hX i))
        (hYi q i) (hS q i) (a q i) 1 (ha q i) zero_le_one (hstein q i)
    · simpa using (tendsto_const_nhds (x := (1/2 : ℝ))).mul (hδ q)
  have hfin := herr.add hb
  rw [hG]
  apply tendsto_nhds_unique hc
  simpa only [sub_add_cancel, zero_add] using hfin

#print axioms weak_charFunDual
#print axioms identify
end BKLMPrimitiveWeakIdentification
