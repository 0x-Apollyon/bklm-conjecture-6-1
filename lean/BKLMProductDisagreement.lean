module

public import Mathlib.MeasureTheory.Order.Group.Lattice
public import BKLMWeakDisagreement
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory Filter

namespace BKLMProductDisagreement

def delta (x y : ℝ) : ℝ := min 1 |x - y|

theorem delta_nonneg (x y : ℝ) : 0 ≤ delta x y :=
  le_min (by norm_num) (abs_nonneg _)

theorem delta_le_one (x y : ℝ) : delta x y ≤ 1 := min_le_left _ _

/-- The truncated product error uses moments of the original factors only. -/
theorem product_pointwise {R : ℝ} (hR : 0 < R) (x y u v : ℝ) :
    delta (x*y) (u*v) ≤ (R+1) * (delta x u + delta y v) +
      x^2 / R^2 + y^2 / R^2 := by
  have hcoef : 0 ≤ R+1 := by positivity
  have hquad (a : ℝ) : 0 ≤ a^2 / R^2 := by positivity
  have herr : 0 ≤ (R+1) * (delta x u + delta y v) :=
    mul_nonneg hcoef (add_nonneg (delta_nonneg _ _) (delta_nonneg _ _))
  have htail (a : ℝ) (ha : R ≤ |a|) : 1 ≤ a^2 / R^2 := by
    rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs a]
    exact pow_le_pow_left₀ hR.le ha 2
  by_cases hx : |x| ≤ R
  swap
  · have h := htail x (le_of_not_ge hx)
    linarith [delta_le_one (x*y) (u*v), hquad y]
  by_cases hy : |y| ≤ R
  swap
  · have h := htail y (le_of_not_ge hy)
    linarith [delta_le_one (x*y) (u*v), hquad x]
  by_cases hu : |x-u| ≤ 1
  swap
  · have hd : delta x u = 1 := min_eq_left (le_of_not_ge hu)
    rw [hd]
    have := mul_nonneg hcoef (delta_nonneg y v)
    nlinarith [delta_le_one (x*y) (u*v), hquad x, hquad y]
  by_cases hv : |y-v| ≤ 1
  swap
  · have hd : delta y v = 1 := min_eq_left (le_of_not_ge hv)
    rw [hd]
    have := mul_nonneg hcoef (delta_nonneg x u)
    nlinarith [delta_le_one (x*y) (u*v), hquad x, hquad y]
  have hnorm : |u| ≤ R+1 := by
    have he : u = x - (x-u) := by ring
    calc
      |u| = |x-(x-u)| := congrArg abs he
      _ ≤ |x| + |x-u| := abs_sub _ _
      _ ≤ R+1 := add_le_add hx hu
  have hmul : x*y-u*v = (x-u)*y + u*(y-v) := by ring
  calc
    delta (x*y) (u*v) ≤ |x*y-u*v| := min_le_right _ _
    _ ≤ (R+1) * (delta x u + delta y v) := by
      rw [hmul, delta, delta, min_eq_right hu, min_eq_right hv, mul_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hy' : |y| ≤ R + 1 := by linarith
      have hm₁ := mul_le_mul_of_nonneg_left hy' (abs_nonneg (x-u))
      rw [mul_comm |x-u| (R+1)] at hm₁
      exact add_le_add hm₁ (mul_le_mul_of_nonneg_right hnorm (abs_nonneg (y-v)))
    _ ≤ _ := by linarith [hquad x, hquad y]

theorem integrable_delta {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun z => delta (f z) (g z)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (measurable_const.min (hf.sub hg).abs).aestronglyMeasurable
  · exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (delta_nonneg _ _)]
      exact delta_le_one _ _

/-- No integrability of the approximant products is needed. -/
theorem product_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {R : ℝ} (hR : 0 < R) {x y u v : Ω → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hu : Measurable u) (hv : Measurable v)
    (hx₂ : Integrable (fun z => x z ^ 2) μ) (hy₂ : Integrable (fun z => y z ^ 2) μ) :
    (∫ z, delta (x z*y z) (u z*v z) ∂μ) ≤
      (R+1) * ((∫ z, delta (x z) (u z) ∂μ) + (∫ z, delta (y z) (v z) ∂μ)) +
        (∫ z, x z^2 ∂μ) / R^2 + (∫ z, y z^2 ∂μ) / R^2 := by
  have hu' := integrable_delta (μ := μ) hx hu
  have hv' := integrable_delta (μ := μ) hy hv
  have h₁ : Integrable (fun z => (R+1) * (delta (x z) (u z) + delta (y z) (v z))) μ := (hu'.add hv').const_mul (R+1)
  have h₂ := hx₂.div_const (R^2)
  have h₃ := hy₂.div_const (R^2)
  calc
    _ ≤ ∫ z, (R+1) * (delta (x z) (u z) + delta (y z) (v z)) +
        x z^2 / R^2 + y z^2 / R^2 ∂μ :=
      integral_mono (integrable_delta (hx.mul hy) (hu.mul hv)) ((h₁.add h₂).add h₃)
        (fun z => product_pointwise hR (x z) (y z) (u z) (v z))
    _ = _ := by
      have eq₁ := integral_add (h₁.add h₂) h₃
      have eq₂ := integral_add h₁ h₂
      simp only [Pi.add_apply] at eq₁ eq₂
      rw [eq₁, eq₂, integral_const_mul, integral_add hu' hv', integral_div, integral_div]

#print axioms product_integral
#print axioms product_pointwise
end BKLMProductDisagreement
