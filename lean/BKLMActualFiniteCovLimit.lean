module

public import BKLMActualFiniteRoleLaw
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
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


open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMActualFiniteCovLimit
open BKLMActualTensorRead BKLMApproximantParts BKLMActualSplitSpan
open BKLMRolePolynomialPhase BKLMWickRoleCLT BKLMActualFiniteRoleLaw
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable {J : Type*} [Fintype J]
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "W" => fun i => WithLp 2 (V i × V i)
local notation "E" => EuclideanSpace ℝ J

variable (d : J → ℕ) (A : (j : J) → Seq (ω := ω) (d j+1))
variable (Q : ∀ i : ℕ, J → EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))

def observe (i : ℕ) (j : J) (x : W i) : ℝ := (A j i).eval (roleMap (Q i j) x)

def entry (i : ℕ) (j l : J) : ℝ :=
  ∫ x, observe d A Q i j x * observe d A Q i l x ∂stdGaussian (W i)

omit [∀ i, DecidableEq (ω i)] in
theorem probe_second (i : ℕ) (θ : J → ℝ) :
    (∫ x, (roleProbe d (fun j => (A j i).coeff) (fun j => (A j i).basis) (Q i) θ x)^2
      ∂stdGaussian (W i)) = ∑ j, ∑ l, θ j * θ l * entry d A Q i j l := by
  have hX (j : J) : MemLp (observe d A Q i j) 2 (stdGaussian (W i)) := by
    have hm : MeasurePreserving (roleMap (Q i j)) (stdGaussian (W i)) (stdGaussian (V i)) :=
      ⟨(roleMap (Q i j)).measurable, role_map_law _⟩
    exact (A j i).memLp_eval.comp_measurePreserving hm
  have he (x : W i) :
      (roleProbe d (fun j => (A j i).coeff) (fun j => (A j i).basis) (Q i) θ x)^2 =
      ∑ j, ∑ l, (θ j*θ l) * (observe d A Q i j x * observe d A Q i l x) := by
    simp only [roleProbe, pow_two, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    unfold observe ST.eval
    ring
  simp_rw [he]
  have hI (j l : J) : Integrable (fun x => (θ j*θ l) *
      (observe d A Q i j x * observe d A Q i l x)) (stdGaussian (W i)) :=
    ((hX j).integrable_mul (hX l)).const_mul _
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => hI j l))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun l _ => hI j l)]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul ..

omit [∀ i, DecidableEq (ω i)] in
theorem second_limit (U : Ultrafilter ℕ) (C : Matrix J J ℝ)
    (hC : ∀ j l, Tendsto (fun i => entry d A Q i j l) (U : Filter ℕ) (𝓝 (C j l)))
    (θ : J → ℝ) :
    Tendsto (fun i => ∫ x,
      (roleProbe d (fun j => (A j i).coeff) (fun j => (A j i).basis) (Q i) θ x)^2
      ∂stdGaussian (W i)) (U : Filter ℕ) (𝓝 (θ ⬝ᵥ C *ᵥ θ)) := by
  have h := tendsto_finsetSum Finset.univ fun j _ =>
    tendsto_finsetSum Finset.univ fun l _ => (hC j l).const_mul (θ j * θ l)
  have he : θ ⬝ᵥ C *ᵥ θ = ∑ j, ∑ l, θ j * θ l * C j l := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [he]
  exact h.congr fun i => (probe_second d A Q i θ).symm

omit [∀ i, DecidableEq (ω i)] in
theorem cov_posSemidef (U : Ultrafilter ℕ) (C : Matrix J J ℝ)
    (hC : ∀ j l, Tendsto (fun i => entry d A Q i j l) (U : Filter ℕ) (𝓝 (C j l))) :
    C.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, fun θ => ?_⟩
  · ext j l
    change C l j = C j l
    apply tendsto_nhds_unique (hC l j)
    exact (hC j l).congr fun i => by simp only [entry, mul_comm]
  · change 0 ≤ θ ⬝ᵥ C *ᵥ θ
    exact ge_of_tendsto (second_limit d A Q U C hC θ)
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)

theorem actual_from_covariance [DecidableEq J] (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hu : ∀ j, Uniform (A j))
    (hA : ∀ j ε, 0 < ε → ∀ᶠ i in (U : Filter ℕ), FlatGood (d j+1) (A j i).val ε)
    (C : Matrix J J ℝ)
    (hC : ∀ j l, Tendsto (fun i => entry d A Q i j l) (U : Filter ℕ) (𝓝 (C j l))) :
    Tendsto (law d A Q) (U : Filter ℕ)
      (𝓝 (⟨multivariateGaussian (0 : E) C, inferInstance⟩ : ProbabilityMeasure E)) := by
  let v (q : StrongDual ℝ E) :=
    BKLMWickWeakLimit.weights q ⬝ᵥ C *ᵥ BKLMWickWeakLimit.weights q
  apply actual_weak_gaussian d A Q U hU hu hA _ v
  · intro q
    change charFunDual (multivariateGaussian (0 : E) C) q = _
    rw [← charFun_toDual_symm_eq_charFunDual, charFun_multivariateGaussian (cov_posSemidef d A Q U C hC)]
    simp [v, BKLMWickWeakLimit.weights, Complex.ofReal_exp]
  · exact fun q => second_limit d A Q U C hC (BKLMWickWeakLimit.weights q)

#print axioms cov_posSemidef
#print axioms actual_from_covariance
end BKLMActualFiniteCovLimit
