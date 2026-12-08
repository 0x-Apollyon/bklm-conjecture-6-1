module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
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


open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace BKLMContinuousBox

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]

theorem norm_mul_le_unit {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u * v‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hu (norm_nonneg v)).trans (by simpa using hv)

theorem bounded_integrable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {f : Z → E} (hf : Measurable f)
    (c : ℝ) (h : ∀ z, ‖f z‖ ≤ c) :
    Integrable f μ :=
  (integrable_const c).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall h)

theorem norm_average_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {f : Z → ℂ} (h : ∀ z, ‖f z‖ ≤ 1) :
    ‖∫ z, f z ∂μ‖ ≤ 1 := by
  simpa using (norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall h))

theorem sq_average_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {f : Z → ℝ} (hf : Measurable f) (h : ∀ z, |f z| ≤ 1) :
    (∫ z, f z ∂μ)^2 ≤ ∫ z, f z ^ 2 ∂μ := by
  let m := ∫ z, f z ∂μ
  have hi : Integrable f μ := bounded_integrable hf 1 (by simpa only [Real.norm_eq_abs] using h)
  have hs : Integrable (fun z => f z ^ 2) μ := by
    refine bounded_integrable (hf.pow_const 2) 1 fun z => ?_
    rw [norm_pow, Real.norm_eq_abs]
    nlinarith [h z, abs_nonneg (f z), mul_nonneg (sub_nonneg.mpr (h z)) (abs_nonneg (f z))]
  have hlin : Integrable (fun z => (2 * m) * f z) μ := hi.const_mul _
  have heq : (∫ z, (f z - m) ^ 2 ∂μ) =
      (∫ z, f z ^ 2 ∂μ) - (2 * m) * (∫ z, f z ∂μ) + m^2 := by
    have he : (fun z => (f z - m)^2) = fun z => (f z^2 - (2*m)*f z) + m^2 := by
      funext z
      ring
    rw [he]
    have ha := integral_add (hs.sub hlin) (integrable_const (m^2) (μ := μ))
    simpa only [Pi.sub_apply, integral_sub hs hlin, integral_const_mul, integral_const,
      probReal_univ, one_smul] using ha
  have hnon : 0 ≤ ∫ z, (f z - m)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [heq] at hnon
  change m^2 ≤ ∫ z, f z ^ 2 ∂μ
  change 0 ≤ (∫ z, f z ^ 2 ∂μ) - (2*m)*m + m^2 at hnon
  nlinarith

/-- The continuous rectangular box functional, in its manifestly nonnegative form. -/
noncomputable def box (μ : Measure X) (ν : Measure Y) (F : X × Y → ℂ) : ℝ :=
  ∫ p, ‖∫ x, F (x,p.1) * conj (F (x,p.2)) ∂μ‖^2 ∂ν.prod ν

/-- Twice applying Cauchy–Schwarz to any probability-space rectangle. -/
theorem rectangular_bound (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : X × Y → ℂ} {g : X → ℂ} {h : Y → ℂ}
    (hF : Measurable F) (_hg : Measurable g) (hh : Measurable h)
    (bF : ∀ z, ‖F z‖ ≤ 1) (bg : ∀ x, ‖g x‖ ≤ 1) (bh : ∀ y, ‖h y‖ ≤ 1) :
    ‖∫ x, g x * (∫ y, F (x,y) * h y ∂ν) ∂μ‖^4 ≤ box μ ν F := by
  let K : Y × Y → ℂ := fun p => ∫ x, F (x,p.1) * conj (F (x,p.2)) ∂μ
  let k : X → ℂ := fun x => ∫ y, F (x,y) * h y ∂ν
  let v : ℝ := ∫ x, ‖k x‖^2 ∂μ
  let L : ℂ := ∫ x, g x * k x ∂μ
  have hk : Measurable k :=
    ((hF.mul (hh.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  have hKr : Measurable (fun z : (Y × Y) × X =>
        F (z.2,z.1.1) * conj (F (z.2,z.1.2))) := by
    exact (hF.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (continuous_star.measurable.comp
        (hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  have hK : Measurable K := hKr.stronglyMeasurable.integral_prod_right'.measurable
  have bk (x : X) : ‖k x‖ ≤ 1 :=
    norm_average_le (fun y => norm_mul_le_unit (bF (x,y)) (bh y))
  have bK (p : Y × Y) : ‖K p‖ ≤ 1 := by
    apply norm_average_le
    intro x
    exact norm_mul_le_unit (bF (x,p.1)) (by simpa using bF (x,p.2))
  have hleft : ‖L‖^2 ≤ v := by
    have hvn : Integrable (fun x => ‖k x‖) μ :=
      bounded_integrable hk.norm 1 (by simpa [Real.norm_eq_abs, abs_of_nonneg] using bk)
    have hi : ‖L‖ ≤ ∫ x, ‖k x‖ ∂μ := by
      refine norm_integral_le_of_norm_le hvn (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (bg x)
    exact (by gcongr : ‖L‖^2 ≤ (∫ x, ‖k x‖ ∂μ)^2).trans
      (sq_average_le hk.norm (by simpa [abs_of_nonneg] using bk))
  let Q : X × (Y × Y) → ℂ := fun z =>
    (F (z.1,z.2.1) * h z.2.1) * conj (F (z.1,z.2.2) * h z.2.2)
  have hQ : Integrable Q (μ.prod (ν.prod ν)) := by
    refine bounded_integrable ?_ 1 ?_
    · have hm₁ := hF.comp (measurable_fst.prodMk
          (measurable_fst.comp (measurable_snd : Measurable (Prod.snd : X × (Y × Y) → Y × Y))))
      have hm₂ := hF.comp (measurable_fst.prodMk
          (measurable_snd.comp (measurable_snd : Measurable (Prod.snd : X × (Y × Y) → Y × Y))))
      have hm₃ := hh.comp (measurable_fst.comp
        (measurable_snd : Measurable (Prod.snd : X × (Y × Y) → Y × Y)))
      have hm₄ := hh.comp (measurable_snd.comp
        (measurable_snd : Measurable (Prod.snd : X × (Y × Y) → Y × Y)))
      exact (hm₁.mul hm₃).mul (continuous_star.measurable.comp (hm₂.mul hm₄))
    · intro z
      exact norm_mul_le_unit (norm_mul_le_unit (bF _) (bh _))
        (by simpa using norm_mul_le_unit (bF (z.1,z.2.2)) (bh z.2.2))
  have hv : (v : ℂ) = ∫ p, K p * (h p.1 * conj (h p.2)) ∂ν.prod ν := by
    calc
      (v : ℂ) = ∫ x, ((‖k x‖^2 : ℝ) : ℂ) ∂μ := by
        exact (integral_complex_ofReal (μ := μ) (f := fun x => ‖k x‖^2)).symm
      _ = ∫ x, ∫ p, Q (x,p) ∂ν.prod ν ∂μ := by
        apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change ((‖k x‖^2 : ℝ) : ℂ) =
          ∫ p, (F (x,p.1) * h p.1) * conj (F (x,p.2) * h p.2) ∂ν.prod ν
        rw [integral_prod_mul (μ := ν) (ν := ν) (fun y => F (x,y) * h y)
              (fun y => conj (F (x,y) * h y)), integral_conj, Complex.ofReal_pow]
        exact (Complex.mul_conj' (k x)).symm
      _ = ∫ p, ∫ x, Q (x,p) ∂μ ∂ν.prod ν := by
        rw [← integral_prod _ hQ, integral_prod_symm _ hQ]
      _ = ∫ p, K p * (h p.1 * conj (h p.2)) ∂ν.prod ν := by
        apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        rw [← integral_mul_const]
        apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change (F (x,p.1) * h p.1) * conj (F (x,p.2) * h p.2) =
          (F (x,p.1) * conj (F (x,p.2))) * (h p.1 * conj (h p.2))
        rw [map_mul]
        ring
  have hvpos : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hmiddle : v ≤ ∫ p, ‖K p‖ ∂ν.prod ν := by
    have hi : Integrable (fun p => ‖K p‖) (ν.prod ν) :=
      bounded_integrable hK.norm 1 (by simpa [Real.norm_eq_abs, abs_of_nonneg] using bK)
    have ht := norm_integral_le_of_norm_le hi
      (Filter.Eventually.of_forall fun p => show ‖K p * (h p.1 * conj (h p.2))‖ ≤ ‖K p‖ from by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_mul_le_unit (bh p.1) (by simpa using bh p.2)))
    rwa [← hv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvpos] at ht
  change ‖L‖^4 ≤ _
  calc
    ‖L‖^4 = (‖L‖^2)^2 := by ring
    _ ≤ v^2 := by gcongr
    _ ≤ (∫ p, ‖K p‖ ∂ν.prod ν)^2 := by gcongr
    _ ≤ box μ ν F := sq_average_le hK.norm (by simpa [abs_of_nonneg] using bK)

/-- Fubini identifies the positive box with its four-function expansion. -/
theorem box_cast_eq_quad (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : X × Y → ℂ}
    (hF : Measurable F) (bF : ∀ z, ‖F z‖ ≤ 1) :
    (box μ ν F : ℂ) =
      ∫ z : (Y × Y) × (X × X),
        (F (z.2.1,z.1.1) * conj (F (z.2.1,z.1.2))) *
          conj (F (z.2.2,z.1.1) * conj (F (z.2.2,z.1.2)))
        ∂(ν.prod ν).prod (μ.prod μ) := by
  let Q : (Y × Y) × (X × X) → ℂ := fun z =>
    (F (z.2.1,z.1.1) * conj (F (z.2.1,z.1.2))) *
      conj (F (z.2.2,z.1.1) * conj (F (z.2.2,z.1.2)))
  have hKr : Measurable (fun z : (Y × Y) × X =>
        F (z.2,z.1.1) * conj (F (z.2,z.1.2))) := by
    exact (hF.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (continuous_star.measurable.comp
        (hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  have hQ : Measurable Q := by
    have p1 : Measurable (fun z : (Y × Y) × (X × X) => (z.1,z.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have p2 : Measurable (fun z : (Y × Y) × (X × X) => (z.1,z.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact (hKr.comp p1).mul (continuous_star.measurable.comp (hKr.comp p2))
  have iQ : Integrable Q ((ν.prod ν).prod (μ.prod μ)) := by
    refine bounded_integrable hQ 1 fun z => ?_
    dsimp only [Q]
    apply norm_mul_le_unit
    · exact norm_mul_le_unit (bF _) (by simpa using bF (z.2.1,z.1.2))
    · have hq : ‖conj (F (z.2.2,z.1.2))‖ ≤ 1 := by simpa using bF (z.2.2,z.1.2)
      simpa using norm_mul_le_unit (bF (z.2.2,z.1.1)) hq
  change (box μ ν F : ℂ) = ∫ z, Q z ∂(ν.prod ν).prod (μ.prod μ)
  rw [box, ← integral_complex_ofReal, integral_prod _ iQ]
  apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [Q]
  rw [integral_prod_mul (μ := μ) (ν := μ) (fun x => F (x,p.1) * conj (F (x,p.2)))
        (fun x => conj (F (x,p.1) * conj (F (x,p.2)))), integral_conj, Complex.ofReal_pow]
  exact (Complex.mul_conj' _).symm

/-- A probability-space mixture of rectangles with one common kernel. -/
theorem average_rectangular_bound (ρ : Measure A) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : X × Y → ℂ} {g : A × X → ℂ} {h : A × Y → ℂ}
    (hF : Measurable F) (hg : Measurable g) (hh : Measurable h)
    (bF : ∀ z, ‖F z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1) :
    ‖∫ a, ∫ x, g (a,x) * (∫ y, F (x,y) * h (a,y) ∂ν) ∂μ ∂ρ‖^4 ≤ box μ ν F := by
  let L : A → ℂ := fun a => ∫ x, g (a,x) * (∫ y, F (x,y) * h (a,y) ∂ν) ∂μ
  have hm : Measurable (fun z : (A × X) × Y =>
      F (z.1.2, z.2) * h (z.1.1, z.2)) := by
    exact (hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (hh.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hL : Measurable L :=
    (hg.mul hm.stronglyMeasurable.integral_prod_right'.measurable).stronglyMeasurable.integral_prod_right'.measurable
  have bL (a : A) : ‖L a‖ ≤ 1 := by
    exact norm_average_le (fun x => norm_mul_le_unit (bg (a,x))
      (norm_average_le fun y => norm_mul_le_unit (bF (x,y)) (bh (a,y))))
  have hpoint (a : A) : ‖L a‖^4 ≤ box μ ν F :=
    rectangular_bound μ ν hF
      (hg.comp (measurable_const.prodMk measurable_id))
      (hh.comp (measurable_const.prodMk measurable_id)) bF
      (fun x => bg (a,x)) (fun y => bh (a,y))
  have bL₂ (a : A) : |‖L a‖^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (bL a)) (norm_nonneg (L a))]
  have hmono : (∫ a, ‖L a‖^4 ∂ρ) ≤ box μ ν F := by
    have hb : ∀ a, ‖‖L a‖^4‖ ≤ 1 := by
      intro a
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hc : ‖L a‖^2 ≤ 1 := by simpa using bL₂ a
      have hc' := mul_le_mul hc hc (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      have hr (x : ℝ) : x^4 = x^2 * x^2 := by ring
      simpa only [hr, one_mul] using hc'
    simpa using integral_mono (μ := ρ)
      (bounded_integrable (hL.norm.pow_const 4) 1 hb) (integrable_const (box μ ν F)) hpoint
  change ‖∫ a, L a ∂ρ‖^4 ≤ _
  calc
    ‖∫ a, L a ∂ρ‖^4 ≤ (∫ a, ‖L a‖ ∂ρ)^4 := by
      gcongr
      exact norm_integral_le_integral_norm _
    _ = ((∫ a, ‖L a‖ ∂ρ)^2)^2 := by ring
    _ ≤ (∫ a, ‖L a‖^2 ∂ρ)^2 := by
      gcongr
      exact sq_average_le hL.norm (by simpa [abs_of_nonneg] using bL)
    _ ≤ (∫ a, (‖L a‖^2)^2 ∂ρ) := sq_average_le (hL.norm.pow_const 2) bL₂
    _ = (∫ a, ‖L a‖^4 ∂ρ) := by simp only [← pow_mul]
    _ ≤ box μ ν F := hmono

#print axioms rectangular_bound
#print axioms box_cast_eq_quad
#print axioms average_rectangular_bound

end BKLMContinuousBox
