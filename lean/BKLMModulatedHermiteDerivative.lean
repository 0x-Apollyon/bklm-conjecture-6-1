module

public import BKLMTakagiActualFrame
public import BKLMGaussianPath
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators
noncomputable section
namespace BKLMModulatedHermiteDerivative
open BKLMHermiteBoxMomentum BKLMNormalizedHermiteLadder BKLMHermiteBoxIntertwining
open BKLMHermiteKernelMatrix BKLMHermiteTensor BKLMHermiteKernelGram

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

def coord (i : ι) : V →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : ι => ℝ) i)

omit [Fintype ι] in
@[simp] theorem coord_apply (i : ι) (x : V) : coord i x = (x.ofLp i : ℂ) := rfl

def linear (c : ι → ℂ) : V →L[ℝ] ℂ := ∑ i, c i • coord i

theorem linear_apply (c : ι → ℂ) (x : V) :
    linear c x = ∑ i, c i * (x.ofLp i : ℂ) := by
  simp [linear, smul_eq_mul]

variable {n : ℕ}

def moment (ξ : ι → ℝ) : V →L[ℝ] ℂ := linear (fun i => -(ξ i : ℂ) * Complex.I)

def phase (ξ : ι → ℝ) (x : V) : ℂ := Complex.exp (moment ξ x)

theorem phase_norm (ξ : ι → ℝ) (x : V) : ‖phase ξ x‖ = 1 := by
  rw [phase, Complex.norm_exp, moment, linear_apply, Complex.re_sum]
  simp [Complex.mul_re, Complex.mul_im]

theorem continuous_phase (ξ : ι → ℝ) : Continuous (phase ξ) :=
  Complex.continuous_exp.comp (moment ξ).continuous

theorem hasFDerivAt_phase (ξ : ι → ℝ) (x : V) :
    HasFDerivAt (phase ξ) (phase ξ x • moment ξ) x :=
  (Complex.hasDerivAt_exp _).comp_hasFDerivAt _ (moment ξ).hasFDerivAt

variable [DecidableEq ι]

def series (c : (ι → Fin n) → ℂ) (x : V) : ℂ :=
  ∑ a, c a * evalBox n a x.ofLp

theorem series_eval (c : (ι → Fin n) → ℂ) (x : V) :
    series c x = ∑ a, c a * φ (modes n a) x.ofLp := by
  simp_rw [series, evalBox_eq]
  rfl


def modeSlope (a : ι → Fin n) (x : V) (i : ι) : ℂ :=
  (∏ j ∈ Finset.univ.erase i, phi1 (a j).val (x.ofLp j)) *
    coefficient (a i).val * phi1 ((a i).val - 1) (x.ofLp i)

theorem modeSlope_eq (a : ι → Fin n) (x : V) (i : ι) :
    modeSlope a x i = ∑ k : ι → Fin n, deriv n i k a * evalBox n k x.ofLp := by
  have h := derivative_action n a i x.ofLp
  let R := ∏ j ∈ Finset.univ.erase i, phi1 (a j).val (x.ofLp j)
  have hf (t : ℝ) : evalBox n a (Function.update x.ofLp i t) = phi1 (a i).val t * R := by
    unfold evalBox
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    unfold R
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hf] at h
  apply HasDerivAt.unique ?_ h
  have h' := (phi1_deriv (a i).val (x.ofLp i)).mul_const R
  refine h'.congr_deriv ?_
  unfold modeSlope R
  ring

theorem hasFDerivAt_mode (a : ι → Fin n) (x : V) :
    HasFDerivAt (fun y : V => evalBox n a y.ofLp) (linear (modeSlope a x)) x := by
  have hd (i : ι) : HasFDerivAt (fun y : V => phi1 (a i).val (y.ofLp i))
      ((coefficient (a i).val * phi1 ((a i).val-1) (x.ofLp i)) • coord i) x := by
    have h := ((phi1_deriv (a i).val (x.ofLp i)).hasFDerivAt.comp x
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => ℝ) i).hasFDerivAt)
    refine h.congr_fderiv ?_
    ext y
    change y.ofLp i • (_ : ℂ) = _
    simp [Algebra.smul_def, smul_eq_mul]
    ring
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => hd i)
  simpa only [evalBox, linear, modeSlope, mul_smul] using h

theorem hasFDerivAt_series (c : (ι → Fin n) → ℂ) (x : V) :
    HasFDerivAt (series c) (linear (fun i => series (deriv n i *ᵥ c) x)) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => (hasFDerivAt_mode a x).const_mul (c a))
  change HasFDerivAt (series c) _ x at h
  refine h.congr_fderiv ?_
  symm
  ext y
  simp only [linear_apply, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp only [series, Matrix.mulVec, dotProduct, modeSlope_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring

def shifted (ξ : ι → ℝ) (c : (ι → Fin n) → ℂ) (i : ι) : (ι → Fin n) → ℂ :=
  (deriv n i *ᵥ c) - ((ξ i : ℂ) * Complex.I) • c

def observable (ξ : ι → ℝ) (c : (ι → Fin n) → ℂ) (x : V) : ℂ :=
  phase ξ x * series c x

def derivative (ξ : ι → ℝ) (c : (ι → Fin n) → ℂ) (x : V) : V →L[ℝ] ℂ :=
  linear fun i => phase ξ x * series (shifted ξ c i) x

theorem hasFDerivAt_observable (ξ : ι → ℝ) (c : (ι → Fin n) → ℂ) (x : V) :
    HasFDerivAt (observable ξ c) (derivative ξ c x) x := by
  have h := (hasFDerivAt_phase ξ x).mul (hasFDerivAt_series c x)
  change HasFDerivAt (observable ξ c) _ x at h
  refine h.congr_fderiv ?_
  symm
  ext y
  simp only [derivative, moment, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, linear_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have K : series (shifted ξ c i) x =
      series (deriv n i *ᵥ c) x - (ξ i : ℂ) * Complex.I * series c x := by
    simp only [series, shifted, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [K]
  ring

theorem continuous_series (c : (ι → Fin n) → ℂ) : Continuous (series c) :=
  continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_series c x).continuousAt

theorem continuous_derivative (ξ : ι → ℝ) (c : (ι → Fin n) → ℂ) :
    Continuous (derivative ξ c) := by
  unfold derivative linear
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_phase ξ).mul (continuous_series (shifted ξ c i))).smul continuous_const

#print axioms hasFDerivAt_observable
#print axioms continuous_derivative
end BKLMModulatedHermiteDerivative
