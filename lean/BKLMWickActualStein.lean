module

public import Mathlib.Topology.Algebra.MvPolynomial
public import BKLMWickCoordinateExpansion
public import BKLMWickProbeMean
public import BKLMFiniteSteinSum
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory Complex
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickActualStein
open BKLMWickPureTensor BKLMWickTensorProjection BKLMWickProbeMean BKLMWickCoordinateExpansion
open BKLMHermiteTensor BKLMHermiteHomogeneousAdjoint BKLMHermiteActualStein BKLMPlaneWaveStein
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] {S : K → Type*} [∀ j, Fintype (S j)]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

omit [DecidableEq ι] in
theorem response_map (Y S : V → ℝ) (hY : Measurable Y) (hS : Measurable S) (t : ℝ) :
    response γ Y S t =
    response (law ι) (fun x => Y (WithLp.toLp 2 x)) (fun x => S (WithLp.toLp 2 x)) t := by
  unfold response
  rw [← map_pi_eq_stdGaussian]
  exact integral_map (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → V)).aemeasurable
    ((Complex.continuous_ofReal.measurable.comp hS).mul
      (continuous_wave.measurable.comp (measurable_const.mul hY))).aestronglyMeasurable

/-- The Stein identity for concrete Wick tensors evaluated on their actual
common Euclidean Gaussian seed, with the intrinsic gradient error factor. -/
theorem wick_stein (p : K → ℕ) (c : ∀ j, S j → ℝ) (u : ∀ j, S j → V) (θ : K → ℝ) (t : ℝ) :
    response γ (probe p c u θ) (probe p c u θ) t =
      (t : ℂ)*I*response γ (probe p c u θ) (steinFactor p c u θ) t := by
  classical
  choose s b hs using fun j => expansion_exists (p j+1) (c j) (u j)
  let a (j : K) (r : s j) : ι → ℕ := r.val.val
  let W (j : K) (x : ι → ℝ) := wick (p j+1) (c j) (u j) (WithLp.toLp 2 x)
  let U (j : K) (x : ι → ℝ) := wickGradient (p j) (c j) (u j) (WithLp.toLp 2 x)
  let Y := BKLMFiniteSteinSum.linearProbe θ W
  let dY (i : ι) (x : ι → ℝ) := ∑ j, θ j * (U j x) i
  let B (j : K) (x : ι → ℝ) := (((p j+1 : ℕ) : ℝ)⁻¹) * ∑ i, (U j x) i * dY i x
  have hW (j : K) : MemLp (W j) 2 (law ι) := by
    have he : W j = expansion (a j) (b j) := funext (fun x => (hs j x).symm)
    rw [he]
    exact expansion_memLp _ _
  have hD (j : K) (i : ι) : MemLp (fun x => (U j x) i) 2 (law ι) := by
    have he : (fun x => (U j x) i) = partialExpansion (a j) (b j) i :=
      funext fun x => (partial_eq _ _ _ _ _ (hs j) i x).symm
    rw [he]
    exact partialExpansion_memLp _ _ _
  have hY : Continuous Y := by
    have hc (j : K) : Continuous (W j) := by
      have he : W j = expansion (a j) (b j) := funext (fun x => (hs j x).symm)
      rw [he]
      exact continuous_finsetSum _ fun z _ =>
        continuous_const.mul (BKLMHermiteComplete.continuous_mode (a j z))
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hc j)
  have hdY (i : ι) : MemLp (dY i) 2 (law ι) :=
    memLp_finsetSum _ fun j _ => (hD j i).const_mul (θ j)
  have hYD (i : ι) (x : ι → ℝ) :
      HasDerivAt (fun t => Y (Function.update x i t)) (dY i x) (x i) :=
    HasDerivAt.fun_sum fun j _ => (derivative (p j) (c j) (u j) x i).const_mul (θ j)
  have hI (j : K) : Integrable (B j) (law ι) :=
    (integrable_finsetSum _ fun i _ => (hD j i).integrable_mul (hdY i)).const_mul _
  have hStein (j : K) :
      response (law ι) Y (W j) t = (t : ℂ)*I*response (law ι) Y (B j) t := by
    have h := homogeneous_wave (a j) (b j) (p j+1) (fun r => r.val.property)
      Y dY hY.measurable hdY hYD t
    have hp (i : ι) (x : ι → ℝ) : partialExpansion (a j) (b j) i x = (U j x) i :=
      partial_eq _ _ _ _ _ (hs j) i x
    have he : expansion (a j) (b j) = W j := funext (hs j)
    rw [he] at h
    simp_rw [hp] at h
    unfold response B at *
    simp only [ofReal_mul,ofReal_inv,ofReal_natCast, mul_assoc] at *
    rw [integral_const_mul]
    have hn : (((p j+1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p j)
    apply mul_left_cancel₀ hn
    rw [h]
    field_simp [hn]
  have ht := BKLMFiniteSteinSum.probe_stein (law ι) θ W B hY.measurable
    (fun j => (hW j).integrable (by norm_num)) hI t hStein
  have hYeq : Y = fun x => probe p c u θ (WithLp.toLp 2 x) := rfl
  have hBeq : BKLMFiniteSteinSum.contractionSum θ B =
      fun x => steinFactor p c u θ (WithLp.toLp 2 x) := by
    funext x
    unfold BKLMFiniteSteinSum.contractionSum BKLMFiniteSteinSum.linearProbe B steinFactor dY U
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.star_apply, star_trivial, div_eq_mul_inv]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset K))]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hμY : Measurable (probe p c u θ) := by
    have he : probe p c u θ = fun x : V => Y x.ofLp := rfl
    rw [he]
    exact hY.measurable.comp (PiLp.continuous_ofLp _ _).measurable
  have hμS : Measurable (steinFactor p c u θ) := by
    unfold steinFactor
    apply Finset.measurable_sum
    intro j _
    apply Finset.measurable_sum
    intro k _
    apply measurable_const.mul
    simp_rw [← BKLMWickGradientPolynomial.gradientProduct_eval]
    have hcont : Continuous (fun x : ι → ℝ => MvPolynomial.eval x
        (BKLMWickGradientPolynomial.gradientProduct (p j) (p k) (c j) (c k) (u j) (u k))) := by
      exact MvPolynomial.continuous_eval _
    exact hcont.measurable.comp (PiLp.continuous_ofLp _ _).measurable
  rw [response_map _ _ hμY hμY, response_map _ _ hμY hμS, ← hYeq, ← hBeq]
  exact ht

#print axioms wick_stein
end BKLMWickActualStein
