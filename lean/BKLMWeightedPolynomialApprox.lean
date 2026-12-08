module

public import BKLMGaussianWeighted
public import Mathlib.Tactic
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
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace BKLMWeightedPolynomialApprox
open BKLMHermiteComplete BKLMHermiteTensor BKLMHermiteCorrelation BKLMGaussianWeighted

variable {ι : Type*} [Fintype ι]

theorem finite_series_approx (f : (ι → ℝ) → ℂ) (hf : MemLp f 2 (law ι))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (t : Finset (ι → ℕ)) (a : (ι → ℕ) → ℂ),
      eLpNorm (f - series t a) 2 (law ι) < ENNReal.ofReal ε := by
  classical
  obtain ⟨g,hg,hdist⟩ := dense_cmodes.exists_dist_lt (hf.toLp f) hε
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  refine ⟨a.support,a,?_⟩
  have he : g = ∑ i ∈ a.support, a i • cmode i := by
    exact ha.symm
  have hfun (i : ι → ℕ) : (cmode i : (ι → ℝ) → ℂ) =ᵐ[law ι] fun x => (mode i x : ℂ) :=
    (show MemLp (fun x => (mode i x : ℂ)) 2 (law ι) from (memLp_mode i).ofReal).coeFn_toLp
  have hscalar (i : ι → ℕ) : ⇑(a i • cmode i : Lp ℂ 2 (law ι)) =ᵐ[law ι]
      fun x => a i * (mode i x : ℂ) :=
    (Lp.coeFn_smul (a i) (cmode i)).trans ((hfun i).mono (fun x hx => by
      change a i * cmode i x = a i * _
      rw [hx]))
  have hge : (g : (ι → ℝ) → ℂ) =ᵐ[law ι] series a.support a := by
    rw [he]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr hscalar] with x hx
    simp [series, hx]
  have hval : dist (hf.toLp f) g = (eLpNorm (f - series a.support a) 2 (law ι)).toReal := by
    rw [Lp.dist_def, eLpNorm_congr_ae (hf.coeFn_toLp.sub hge)]
  have htop : eLpNorm (f - series a.support a) 2 (law ι) ≠ ∞ := by
    have he' : (((hf.toLp f) - g : Lp ℂ 2 (law ι)) : (ι → ℝ) → ℂ) =ᵐ[law ι]
        f - series a.support a := (Lp.coeFn_sub _ _).trans (hf.coeFn_toLp.sub hge)
    rw [← eLpNorm_congr_ae he']
    exact Lp.eLpNorm_ne_top _
  apply (ENNReal.toReal_lt_toReal htop ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hε.le, ← hval]
  exact hdist

theorem plain_sq_error_approx (f : (ι → ℝ) → ℂ) (hf : MemLp f 2 (law ι))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (t : Finset (ι → ℕ)) (a : (ι → ℕ) → ℂ),
      (∫⁻ x, ‖f x - series t a x‖ₑ ^ (2:ℕ) ∂law ι) < ENNReal.ofReal (ε^2) := by
  obtain ⟨t,a,ha⟩ := finite_series_approx f hf ε hε
  refine ⟨t,a,?_⟩
  have hs : Continuous (series t a) := by
    unfold series
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_mode i))
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := law ι) (f := f - series t a)
    (p := 2) (by norm_num) (hf.aestronglyMeasurable.sub hs.aestronglyMeasurable)
  have he' : (eLpNorm (f - series t a) 2 (law ι))^2 =
      ∫⁻ x, ‖f x - series t a x‖ₑ ^ (2:ℕ) ∂law ι := by
    simpa [ENNReal.rpow_two] using he
  rw [← he', ENNReal.ofReal_pow hε.le]
  exact ENNReal.pow_lt_pow_left (by decide) ha

/-- Real scaling of a finite Hermite polynomial. The algebraic coordinate
polynomial is still finite, so approximation introduces no extra variables. -/
def rescaled (t : Finset (ι → ℕ)) (a : (ι → ℕ) → ℂ) (x : ι → ℝ) :=
  series t a (fun i => (Real.sqrt 2)⁻¹ * x i)

/-- Every complex observable square integrable at variance two can be
approximated by actual polynomials in quadratic-weighted variance-one L². -/
theorem weighted_approx (f : (ι → ℝ) → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 (law2 ι))
    (η : ℝ) (hη : 0 < η) :
    ∃ (t : Finset (ι → ℕ)) (a : (ι → ℕ) → ℂ),
      (∫⁻ x, weight ι x * ‖f x - rescaled t a x‖ₑ ^ (2:ℕ) ∂law ι) < ENNReal.ofReal η := by
  let C := 4*c^(Fintype.card ι)
  have hC : 0 < C := by dsimp [C]; positivity [c_pos]
  let ε := Real.sqrt (η/(2*C))
  have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε2 : ε^2 = η/(2*C) := Real.sq_sqrt (by positivity)
  let T : (ι → ℝ) → (ι → ℝ) := fun x i => Real.sqrt 2 * x i
  have hT : Measurable T := by unfold T; fun_prop
  have mp : MeasurePreserving T (law ι) (law2 ι) := ⟨hT, (law2_eq_map ι).symm⟩
  obtain ⟨t,a,h⟩ := plain_sq_error_approx (f ∘ T) (hf2.comp_measurePreserving mp) ε hε
  refine ⟨t,a,?_⟩
  let q := rescaled t a
  have hm0 : Measurable (series t a) := by
    unfold series
    exact Finset.measurable_sum _ (fun i _ =>
      measurable_const.mul ((continuous_mode i).measurable.complex_ofReal))
  have hq : Measurable q := by
    apply hm0.comp
    fun_prop
  let err : (ι → ℝ) → ℝ≥0∞ := fun x => ‖f x - q x‖ₑ ^ (2:ℕ)
  have he : Measurable err := (hf.sub hq).enorm.pow_const _
  have hsame (x : ι → ℝ) : q (T x) = series t a x := by
    dsimp [q, rescaled, T]
    congr 1
    funext i
    have hn : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have herr : (∫⁻ x, err x ∂law2 ι) < ENNReal.ofReal (ε^2) := by
    rw [← mp.map_eq, lintegral_map he hT]
    simpa only [err, hsame, Function.comp_apply] using h
  apply (weighted_error_le ι err he).trans_lt
  change ENNReal.ofReal C * (∫⁻ x, err x ∂law2 ι) < ENNReal.ofReal η
  have hb : ENNReal.ofReal C * (∫⁻ x, err x ∂law2 ι) <
      ENNReal.ofReal C * ENNReal.ofReal (ε^2) := by
    rw [mul_comm (ENNReal.ofReal C) _, mul_comm (ENNReal.ofReal C) _]
    exact ENNReal.mul_lt_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr hC)) ENNReal.ofReal_ne_top herr
  refine hb.trans_le ?_
  rw [← ENNReal.ofReal_mul hC.le, hε2]
  apply ENNReal.ofReal_le_ofReal
  rw [show C * (η/(2*C)) = η/2 by field_simp]
  linarith

#print axioms weighted_approx
#print axioms finite_series_approx
#print axioms plain_sq_error_approx
end BKLMWeightedPolynomialApprox
