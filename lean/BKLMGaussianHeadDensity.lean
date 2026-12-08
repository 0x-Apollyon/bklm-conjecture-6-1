module

public import BKLMFiniteHeadCompact
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Haar.Basic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Gaps
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.RCLike.BoundedContinuous
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecificLimits.RCLike
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Slope
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Order.Monotone.Extension
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Independence.Integration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal NNReal

noncomputable section
namespace BKLMGaussianHeadDensity

variable {ι : Type*} [Fintype ι]

def density (v : ι → ℝ≥0) (x : ι → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 (v i) (x i)

theorem continuous_density (v : ι → ℝ≥0) : Continuous (density v) := by
  unfold density
  apply continuous_finsetProd
  intro i _
  unfold gaussianPDFReal
  fun_prop

theorem density_pos (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) (x : ι → ℝ) : 0 < density v x :=
  Finset.prod_pos (fun i _ => gaussianPDFReal_pos 0 (v i) (x i) (hv i))

/-- Independent Gaussian coordinates of positive variances have their exact
continuous positive density relative to Lebesgue product measure. -/
theorem law_density (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Measure.pi (fun i => gaussianReal 0 (v i)) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (density v x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  let m : ι → Measure ℝ := fun i => volume.restrict (s i)
  have hi (i : ι) : Integrable (gaussianPDFReal 0 (v i)) (m i) :=
    (integrable_gaussianPDFReal _ _).restrict
  have hi' : Integrable (density v) (Measure.pi m) := Integrable.fintype_prod hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ (fun x => (density_pos v hv x).le))]
  unfold density
  rw [integral_fintype_prod_eq_prod (fun i x => gaussianPDFReal 0 (v i) x),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg 0 (v i)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (gaussianPDFReal_nonneg 0 (v i))),
    gaussianReal_of_var_ne_zero 0 (hv i), withDensity_apply _ (hs i)]
  rfl

/-- Every open nonempty set has positive mass for a coordinate Gaussian with
positive variances. -/
theorem law_open_pos (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Measure.IsOpenPosMeasure (Measure.pi (fun i => gaussianReal 0 (v i))) := by
  rw [law_density v hv]
  constructor
  intro U hU hne
  have hac : (volume : Measure (ι → ℝ)) ≪
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (density v x)) :=
    withDensity_absolutelyContinuous' ((continuous_density v).measurable.ennreal_ofReal.aemeasurable)
      (ae_of_all _ (fun x => (ENNReal.ofReal_pos.mpr (density_pos v hv x)).ne'))
  exact fun h0 => (hU.measure_pos (μ := volume) hne).ne' (hac h0)

section Residual

variable {H G : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [Zero H] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [Zero G]

/-- A singular residual obtained by continuous pushforward of independent
full-support Gaussian and phase seeds still has positive mass in every
simultaneous neighborhood of zero if the readout maps zero to zero. -/
theorem residual_at_zero (ν : Measure H) [Measure.IsOpenPosMeasure ν] [SFinite ν]
    (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0)
    (R : (ι → ℝ) × H → Fin 3 → G) (hR : Continuous R) (hR0 : R (0,0) = 0)
    {V : Set G} (hV : IsOpen V) (hV0 : (0:G) ∈ V) :
    0 < ((Measure.pi (fun i => gaussianReal 0 (v i))).prod ν).map R
      {t | ∀ j, t j ∈ V} := by
  let := law_open_pos v hv
  let A : Set (Fin 3 → G) := {t | ∀ j, t j ∈ V}
  have hA : IsOpen A := by
    rw [show A = ⋂ j : Fin 3, (fun t => t j) ⁻¹' V by ext t; simp [A]]
    exact isOpen_iInter_of_finite (fun j => hV.preimage (continuous_apply j))
  rw [Measure.map_apply hR.measurable hA.measurableSet]
  exact (hA.preimage hR).measure_pos (μ := ((Measure.pi (fun i => gaussianReal 0 (v i))).prod ν)) ⟨(0,0),by simp [A,hR0,hV0]⟩

end Residual

section Head
variable {H : Type*} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [T2Space H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Concrete Gaussian–Haar finite-head common-base model. The independent
residual seeds may map to a singular triple. The theorem permits distinct
positive variances in the common Gaussian coordinates. -/
theorem independent_base_head_hit (ν : Measure H) [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure ν]
    [Measure.IsAddRightInvariant ((volume : Measure (ι → ℝ)).prod ν)]
    [Measure.InnerRegular ((volume : Measure (ι → ℝ)).prod ν)]
    [IsLocallyFiniteMeasure ((volume : Measure (ι → ℝ)).prod ν)]
    (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0)
    {κ : Type*} [Fintype κ] (w : κ → ℝ≥0) (hw : ∀ i, w i ≠ 0)
    (R : (κ → ℝ) × H → Fin 3 → ((ι → ℝ) × H)) (hR : Continuous R)
    (hR0 : R (0,0) = 0) (B : Set ((ι → ℝ) × H)) (hB : MeasurableSet B)
    (hBpos : 0 < ((Measure.pi (fun i => gaussianReal 0 (v i))).prod ν) B) :
    0 < ((((Measure.pi (fun i => gaussianReal 0 (w i))).prod ν).map R).prod
      ((Measure.pi (fun i => gaussianReal 0 (v i))).prod ν))
      {p | ∀ j, p.2+p.1 j ∈ B} := by
  let ρ := (volume : Measure (ι → ℝ)).prod ν
  let f : ((ι → ℝ) × H) → ℝ := fun p => density v p.1
  let γ := (Measure.pi (fun i => gaussianReal 0 (v i))).prod ν
  have he : γ = ρ.withDensity (fun p => ENNReal.ofReal (f p)) := by
    dsimp [γ,ρ,f]
    rw [law_density v hv,
      prod_withDensity_left ((continuous_density v).measurable.ennreal_ofReal)]
  have : SigmaFinite (ρ.withDensity fun p => ENNReal.ofReal (f p)) := he ▸ inferInstance
  change 0 < (((((Measure.pi (fun i => gaussianReal 0 (w i))).prod ν).map R)).prod γ) _
  rw [he]
  exact BKLMFiniteHeadCompact.common_base_hit_withDensity ρ f
    ((continuous_density v).comp continuous_fst) (fun p => density_pos v hv p.1)
    _ B hB (he ▸ hBpos) (fun V hV hV0 => residual_at_zero ν w hw R hR hR0 hV hV0)

/-- In particular the reference hypotheses are automatic for a compact
metrizable phase group equipped with normalized Haar measure. -/
theorem gaussian_haar_head_hit [CompactSpace H] [PseudoMetrizableSpace H]
    (ν : Measure H) [IsProbabilityMeasure ν] [Measure.IsAddHaarMeasure ν]
    (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0)
    {κ : Type*} [Fintype κ] (w : κ → ℝ≥0) (hw : ∀ i, w i ≠ 0)
    (R : (κ → ℝ) × H → Fin 3 → ((ι → ℝ) × H)) (hR : Continuous R)
    (hR0 : R (0,0) = 0) (B : Set ((ι → ℝ) × H)) (hB : MeasurableSet B)
    (hBpos : 0 < ((Measure.pi (fun i => gaussianReal 0 (v i))).prod ν) B) :
    0 < ((((Measure.pi (fun i => gaussianReal 0 (w i))).prod ν).map R).prod
      ((Measure.pi (fun i => gaussianReal 0 (v i))).prod ν))
      {p | ∀ j, p.2+p.1 j ∈ B} :=
  independent_base_head_hit ν v hv w hw R hR hR0 B hB hBpos

end Head

#print axioms gaussian_haar_head_hit
#print axioms independent_base_head_hit
#print axioms law_density
#print axioms law_open_pos
#print axioms residual_at_zero
end BKLMGaussianHeadDensity
