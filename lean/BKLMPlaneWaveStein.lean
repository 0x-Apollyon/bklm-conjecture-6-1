module

public import Mathlib.Analysis.Calculus.Deriv.Linear
public import BKLMCharacteristicODE
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.RealDeriv
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory Filter Set Complex
open scoped Topology

noncomputable section
namespace BKLMPlaneWaveStein

variable {Ω : Type*} [MeasurableSpace Ω]

def wave (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * I)

theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem continuous_wave : Continuous wave := by
  unfold wave
  fun_prop

theorem wave_mul_deriv (y t : ℝ) :
    HasDerivAt (fun s : ℝ => wave (s*y)) ((y:ℂ) * I * wave (t*y)) t := by
  have L := Complex.ofRealCLM.hasDerivAt (x := t*y)
  have h₀ : HasDerivAt (fun s : ℝ => s*y) y t := by simpa using (hasDerivAt_id t).mul_const y
  have h := (L.scomp t h₀).mul_const I
  have d := Complex.hasDerivAt_exp (((t*y:ℝ):ℂ)*I)
  have hd := (d.scomp t h)
  change HasDerivAt (fun s : ℝ => wave (s*y)) _ t at hd
  exact hd.congr_deriv (by simp [wave, mul_comm])

def response (μ : Measure Ω) (Y S : Ω → ℝ) (t : ℝ) : ℂ :=
  ∫ x, (S x : ℂ) * wave (t * Y x) ∂μ

theorem integrable_response (μ : Measure Ω) {Y S : Ω → ℝ}
    (hY : Measurable Y) (hS : Integrable S μ) (t : ℝ) :
    Integrable (fun x => (S x : ℂ) * wave (t * Y x)) μ := by
  refine hS.norm.mono ?_ ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hS.aestronglyMeasurable).mul (continuous_wave.measurable.comp
      (measurable_const.mul hY)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by rw [norm_mul, norm_wave, mul_one, norm_real, norm_norm]

theorem norm_response (μ : Measure Ω) (Y S : Ω → ℝ) (t : ℝ) :
    ‖response μ Y S t‖ ≤ ∫ x, ‖S x‖ ∂μ := by
  unfold response
  simpa only [norm_mul, norm_wave, norm_real, mul_one] using
    norm_integral_le_integral_norm (μ := μ) (fun x => (S x : ℂ) * wave (t * Y x))

theorem continuous_response (μ : Measure Ω) {Y S : Ω → ℝ}
    (hY : Measurable Y) (hS : Integrable S μ) : Continuous (response μ Y S) := by
  apply continuous_of_dominated (bound := fun x => ‖S x‖)
  · exact fun t => (integrable_response μ hY hS t).aestronglyMeasurable
  · exact fun t => Eventually.of_forall fun x => by rw [norm_mul, norm_wave, norm_real, mul_one]
  · exact hS.norm
  · exact Eventually.of_forall fun x => continuous_const.mul
      (continuous_wave.comp (continuous_id.mul continuous_const))

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def characteristic (Y : Ω → ℝ) (t : ℝ) : ℂ := ∫ x, wave (t*Y x) ∂μ

theorem characteristic_zero (Y : Ω → ℝ) : characteristic μ Y 0 = 1 := by
  simp [characteristic, wave]

theorem characteristic_deriv {Y : Ω → ℝ} (hY : Measurable Y) (hYi : Integrable Y μ)
    (t : ℝ) : HasDerivAt (characteristic μ Y) (I * response μ Y Y t) t := by
  let F (s : ℝ) (x : Ω) := wave (s * Y x)
  let D (s : ℝ) (x : Ω) := (Y x : ℂ) * I * wave (s * Y x)
  have hFm (s : ℝ) : Integrable (F s) μ := by
    simpa [F] using integrable_response μ hY (integrable_const (1 : ℝ)) s
  have hDm : AEStronglyMeasurable (D t) μ := by
    unfold D
    exact ((Complex.continuous_ofReal.measurable.comp hY).mul measurable_const |>.mul
      ((continuous_wave.measurable).comp (measurable_const.mul hY))).aestronglyMeasurable
  have hDn (s : ℝ) (x : Ω) : ‖D s x‖ ≤ ‖Y x‖ := by
    simp [D, norm_wave, norm_real]
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := D) (s := Set.univ) (bound := fun x => ‖Y x‖) univ_mem
    (Eventually.of_forall fun s => (hFm s).aestronglyMeasurable) (hFm t)
    hDm (Eventually.of_forall fun x s _ => hDn s x) hYi.norm
    (Eventually.of_forall fun x s _ => wave_mul_deriv (Y x) s)).2
  change HasDerivAt (characteristic μ Y) _ t at h
  apply h.congr_deriv
  unfold response
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp [D]; ring

/-- Quantitative one-dimensional comparison on a fixed probability law.
The hypothesis is the plane-wave Stein identity. For BKLM, apply this to
real finite linear probes on the original shared Gaussian seeds. -/
theorem compare_of_stein {Y S : Ω → ℝ} (hY : Measurable Y)
    (hYi : Integrable Y μ) (hS : Integrable S μ) (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hstein : ∀ s : ℝ, response μ Y Y s = (s:ℂ) * I * response μ Y S s) :
    ‖characteristic μ Y t - (Real.exp (-(a*t^2/2)) : ℂ)‖ ≤
      t^2/2 * (∫ x, ‖S x-a‖ ∂μ) := by
  let R (s : ℝ) := -(s : ℂ) * response μ Y (fun x => S x-a) s
  have hSi : Integrable (fun x => S x-a) μ := hS.sub (integrable_const a)
  have hRs (s : ℝ) : response μ Y (fun x => S x-a) s =
      response μ Y S s - (a:ℂ)*characteristic μ Y s := by
    unfold response characteristic
    rw [← integral_const_mul, ← integral_sub (integrable_response μ hY hS s)
      (integrable_response μ hY (integrable_const a) s)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by push_cast; ring
  have hR : Continuous R := by
    exact Complex.continuous_ofReal.neg.mul (continuous_response μ hY hSi)
  have hODE (s : ℝ) : I * response μ Y Y s =
      -(a*s) • characteristic μ Y s + R s := by
    rw [hstein s]
    dsimp [R]
    rw [hRs]
    push_cast
    linear_combination ((s:ℂ)*response μ Y S s) * Complex.I_sq
  have hbd (s : ℝ) (hs : 0 ≤ s) :
      ‖R s‖ ≤ s * (∫ x, ‖S x-a‖ ∂μ) := by
    dsimp [R]
    rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (norm_response μ Y (fun x => S x-a) s) hs
  simpa [characteristic_zero, Complex.real_smul] using
    BKLMCharacteristicODE.compare (characteristic μ Y) (fun s => I * response μ Y Y s) R
      a (∫ x, ‖S x-a‖ ∂μ) t ha ht (characteristic_deriv μ hY hYi) hODE hR hbd

#print axioms wave_mul_deriv
#print axioms continuous_response
#print axioms characteristic_deriv
#print axioms compare_of_stein
end BKLMPlaneWaveStein
