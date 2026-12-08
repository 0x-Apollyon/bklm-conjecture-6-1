module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import BKLMComplexRotationalBox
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
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.RCLike.BoundedContinuous
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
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


open MeasureTheory ProbabilityTheory WithLp
open scoped ComplexConjugate RealInnerProductSpace ENNReal
namespace BKLMComplexBoxMoments

open BKLMGaussianCenter BKLMComplexRotationalBox
abbrev Ix (n : ℕ) := Fin 2 × Fin n

instance seedGaussian (n : ℕ) : IsGaussian (seedLaw n) := by
  unfold seedLaw scaledGaussian
  infer_instance

theorem stdProbe_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v w : E) :
    (∫ x : E, ⟪v,x⟫ * ⟪w,x⟫ ∂stdGaussian E) = ⟪v,w⟫ := by
  have hp (u : E) : MemLp (fun x : E => ⟪u,x⟫) 2 (stdGaussian E) :=
    (innerSL ℝ u).comp_memLp' IsGaussian.memLp_two_id
  have hh (u : E) : (∫ x : E, ⟪u,x⟫ ∂stdGaussian E) = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ u)
  calc
    _ = cov[(fun x : E => ⟪v,x⟫), (fun x : E => ⟪w,x⟫); stdGaussian E] := by
      rw [covariance_eq_sub (hp v) (hp w), hh v, hh w, zero_mul, sub_zero]
      rfl
    _ = _ := by rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_stdGaussian, innerSL_apply_apply]

theorem seedProbe_mul (n : ℕ) (v w : Output n) :
    (∫ x : Output n, ⟪v,x⟫ * ⟪w,x⟫ ∂seedLaw n) = (1/4 : ℝ) * ⟪v,w⟫ := by
  unfold seedLaw scaledGaussian
  rw [integral_map (by fun_prop) (by fun_prop)]
  change (∫ x : Output n, ⟪v,(1/2:ℝ) • x⟫ * ⟪w,(1/2:ℝ) • x⟫ ∂stdGaussian (Output n)) = _
  simp only [real_inner_smul_right]
  have he : (fun x : Output n => ((1/2:ℝ) * ⟪v,x⟫) * ((1/2:ℝ) * ⟪w,x⟫)) =
      fun x => (1/4:ℝ) * (⟪v,x⟫ * ⟪w,x⟫) := by funext x; ring
  rw [he, integral_const_mul, stdProbe_mul]

noncomputable def basisRead {n : ℕ} (i : Ix n) (d : Fin 2) : Output n :=
  PiLp.single 2 i (if d = 0 then 1 else Complex.I)

theorem basisRead_inner {n : ℕ} (i : Ix n) (d : Fin 2) (x : Output n) :
    ⟪basisRead i d,x⟫ = if d = 0 then (x i).re else (x i).im := by
  rw [PiLp.inner_apply]
  have e : (∑ j : Ix n, ⟪basisRead i d j, x j⟫) =
      inner ℝ (basisRead i d i) (x i) := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      rw [show basisRead i d j = 0 by simp [basisRead, Ne.symm hj]]
      simp
    · simp
  rw [e]
  change inner ℝ (basisRead i d i) (x i) = _
  rw [real_inner_eq_re_inner ℂ]
  by_cases hd : d = 0 <;> simp [basisRead, hd, RCLike.inner_apply, Complex.mul_re]

theorem basisRead_gram {n : ℕ} (i j : Ix n) (d e : Fin 2) :
    ⟪basisRead i d, basisRead j e⟫ = if i = j ∧ d = e then 1 else 0 := by
  rw [basisRead_inner]
  by_cases h : i = j
  · subst j
    fin_cases d <;> fin_cases e <;> simp [basisRead]
  · have hh : basisRead j e i = 0 := by simp [basisRead, h]
    simp [hh, h]

theorem seedCoord_re_memLp (n : ℕ) (i : Ix n) :
    MemLp (fun x : Output n => (x i).re) 2 (seedLaw n) := by
  exact (Complex.reCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Ix n => ℂ) i)).comp_memLp' IsGaussian.memLp_two_id

theorem seedCoord_im_memLp (n : ℕ) (i : Ix n) :
    MemLp (fun x : Output n => (x i).im) 2 (seedLaw n) := by
  exact (Complex.imCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Ix n => ℂ) i)).comp_memLp' IsGaussian.memLp_two_id

theorem seedCoord_memLp (n : ℕ) (i : Ix n) :
    MemLp (fun x : Output n => x i) 2 (seedLaw n) := by
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Ix n => ℂ) i).comp_memLp' IsGaussian.memLp_two_id

theorem seedCoord_mean (n : ℕ) (i : Ix n) :
    ∫ x : Output n, x i ∂seedLaw n = 0 := by
  unfold seedLaw scaledGaussian
  rw [integral_map (by fun_prop) (by fun_prop)]
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Ix n => ℂ) i).comp
    ((1/2:ℝ) • ContinuousLinearMap.id ℝ (Output n))
  change (∫ x : Output n, L x ∂stdGaussian (Output n)) = 0
  rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]

/-- Re and Im coordinates all have variance 1/4 and have zero off-diagonal covariance. -/
theorem seed_coord_mixed (n : ℕ) (i j : Ix n) (d e : Fin 2) :
    (∫ x : Output n, (if d = 0 then (x i).re else (x i).im) *
        (if e = 0 then (x j).re else (x j).im) ∂seedLaw n) =
      if i = j ∧ d = e then (1/4 : ℝ) else 0 := by
  simp_rw [← basisRead_inner]
  rw [seedProbe_mul, basisRead_gram]
  split <;> simp

theorem seed_hermitian (n : ℕ) (i j : Ix n) :
    (∫ x : Output n, x i * conj (x j) ∂seedLaw n) = if i = j then (1/2 : ℂ) else 0 := by
  have hI : Integrable (fun x : Output n => x i * conj (x j)) (seedLaw n) :=
    (seedCoord_memLp n i).integrable_mul (seedCoord_memLp n j).star
  have hrr := (seedCoord_re_memLp n i).integrable_mul (seedCoord_re_memLp n j)
  have hii := (seedCoord_im_memLp n i).integrable_mul (seedCoord_im_memLp n j)
  have hri := (seedCoord_re_memLp n i).integrable_mul (seedCoord_im_memLp n j)
  have hir := (seedCoord_im_memLp n i).integrable_mul (seedCoord_re_memLp n j)
  have brr := seed_coord_mixed n i j 0 0
  have bii := seed_coord_mixed n i j 1 1
  have bri := seed_coord_mixed n i j 0 1
  have bir := seed_coord_mixed n i j 1 0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [if_pos, if_false, h10, h01, and_true, and_false] at brr bii bri bir
  change Integrable (fun x => (x i).re * (x j).re) (seedLaw n) at hrr
  change Integrable (fun x => (x i).im * (x j).im) (seedLaw n) at hii
  change Integrable (fun x => (x i).re * (x j).im) (seedLaw n) at hri
  change Integrable (fun x => (x i).im * (x j).re) (seedLaw n) at hir
  apply Complex.ext
  · change RCLike.re (∫ x : Output n, x i * conj (x j) ∂seedLaw n) = _
    rw [← integral_re hI]
    simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    rw [integral_add hrr hii, brr,bii]
    by_cases hj : i = j <;> norm_num [hj]
  · change RCLike.im (∫ x : Output n, x i * conj (x j) ∂seedLaw n) = _
    rw [← integral_im hI]
    simp only [RCLike.im_eq_complex_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_neg]
    have hneg : Integrable (fun x => -((x i).re * (x j).im)) (seedLaw n) := hri.neg
    rw [integral_add hneg hir, integral_neg, bri,bir]
    by_cases hj : i = j <;> norm_num [hj]

theorem seed_pseudo (n : ℕ) (i j : Ix n) :
    (∫ x : Output n, x i * x j ∂seedLaw n) = 0 := by
  have hI : Integrable (fun x : Output n => x i * x j) (seedLaw n) :=
    (seedCoord_memLp n i).integrable_mul (seedCoord_memLp n j)
  have hrr := (seedCoord_re_memLp n i).integrable_mul (seedCoord_re_memLp n j)
  have hii := (seedCoord_im_memLp n i).integrable_mul (seedCoord_im_memLp n j)
  have hri := (seedCoord_re_memLp n i).integrable_mul (seedCoord_im_memLp n j)
  have hir := (seedCoord_im_memLp n i).integrable_mul (seedCoord_re_memLp n j)
  have brr := seed_coord_mixed n i j 0 0
  have bii := seed_coord_mixed n i j 1 1
  have bri := seed_coord_mixed n i j 0 1
  have bir := seed_coord_mixed n i j 1 0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [if_pos, if_false, h10, h01, and_true, and_false] at brr bii bri bir
  change Integrable (fun x => (x i).re * (x j).re) (seedLaw n) at hrr
  change Integrable (fun x => (x i).im * (x j).im) (seedLaw n) at hii
  change Integrable (fun x => (x i).re * (x j).im) (seedLaw n) at hri
  change Integrable (fun x => (x i).im * (x j).re) (seedLaw n) at hir
  apply Complex.ext
  · change RCLike.re (∫ x : Output n, x i * x j ∂seedLaw n) = _
    rw [← integral_re hI]
    simp only [RCLike.re_eq_complex_re, Complex.mul_re]
    rw [integral_sub hrr hii, brr,bii, sub_self, Complex.zero_re]
  · change RCLike.im (∫ x : Output n, x i * x j ∂seedLaw n) = _
    rw [← integral_im hI]
    simp only [RCLike.im_eq_complex_im, Complex.mul_im]
    rw [integral_add hri hir, bri,bir, zero_add, Complex.zero_im]

theorem integral_law_of_preserving {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {μ : Measure A} {ν : Measure B} {T : A → B}
    (hp : MeasurePreserving T μ ν) {f : B → ℂ} (hf : AEStronglyMeasurable f ν) :
    (∫ x, f (T x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hp.map_eq] at hf ⊢
  exact (integral_map hp.measurable.aemeasurable hf).symm

theorem independent_sum_mul {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {a b c d : A → ℂ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hc : MemLp c 2 μ) (hd : MemLp d 2 μ)
    (h0a : (∫ x, a x ∂μ) = 0) (h0b : (∫ x, b x ∂μ) = 0) :
    (∫ z : A × A, (a z.1 + b z.2) * (c z.1 + d z.2) ∂μ.prod μ) =
      (∫ x, a x * c x ∂μ) + ∫ x, b x * d x ∂μ := by
  have hfst : MeasurePreserving (Prod.fst : A × A → A) (μ.prod μ) μ := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : A × A → A) (μ.prod μ) μ := measurePreserving_snd
  have hac : Integrable (fun z : A × A => a z.1 * c z.1) (μ.prod μ) :=
    hfst.integrable_comp_of_integrable (ha.integrable_mul hc)
  have hbd : Integrable (fun z : A × A => b z.2 * d z.2) (μ.prod μ) :=
    hsnd.integrable_comp_of_integrable (hb.integrable_mul hd)
  have had := (ha.integrable (by norm_num)).mul_prod (hd.integrable (by norm_num))
  have hbc := (hc.integrable (by norm_num)).mul_prod (hb.integrable (by norm_num))
  have he : (fun z : A × A => (a z.1 + b z.2) * (c z.1+d z.2)) =
      fun z => ((a z.1*c z.1 + a z.1*d z.2) + c z.1*b z.2) + b z.2*d z.2 := by
    funext z; ring
  have h₁ : Integrable (fun z : A × A => a z.1*c z.1 + a z.1*d z.2) (μ.prod μ) :=
    hac.add had
  have h₂ : Integrable (fun z : A × A => a z.1*c z.1 + a z.1*d z.2 + c z.1*b z.2) (μ.prod μ) :=
    h₁.add hbc
  rw [he, integral_add h₂ hbd, integral_add h₁ hbc, integral_add hac had,
    integral_prod_mul a d, integral_prod_mul c b, h0a, h0b, zero_mul, mul_zero, add_zero, add_zero]
  rw [integral_law_of_preserving (f := fun z => a z*c z) hfst (ha.integrable_mul hc).aestronglyMeasurable,
    integral_law_of_preserving (f := fun z => b z*d z) hsnd (hb.integrable_mul hd).aestronglyMeasurable]

noncomputable def phase {n : ℕ} (i : Ix n) (r : Fin 3) : ℂ :=
  if r = 0 then 1
  else if r = 1 then (if i.1 = 0 then conj ζ else ζ)
  else conj (if i.1 = 0 then conj ζ else ζ)

def jointCoordinate {n : ℕ} (r : Fin 3) (i : Ix n) (v : Output n × Output n × Output n) : ℂ :=
  (if r = 0 then v.1 else if r = 1 then v.2.1 else v.2.2) i

theorem measurable_jointCoordinate {n : ℕ} (r : Fin 3) (i : Ix n) :
    Measurable (jointCoordinate r i) := by
  unfold jointCoordinate
  split
  · fun_prop
  · split <;> fun_prop

theorem readTriple_coordinate_model {n : ℕ} (r : Fin 3) (i : Ix n) (z : Output n × Output n) :
    jointCoordinate r i (readTriple n z) = z.1 i + phase i r * z.2 i := by
  fin_cases r <;> simp [jointCoordinate, readTriple, phase, rotation_apply, rotation_symm_apply,
    PiLp.add_apply]

noncomputable def tripleLaw (n : ℕ) : Measure (Output n × Output n × Output n) :=
  ((seedLaw n).prod (seedLaw n)).map (readTriple n)

instance jointGaussian (n : ℕ) : IsGaussian (tripleLaw n) := by
  let u := ContinuousLinearMap.fst ℝ (Output n) (Output n)
  let v := ContinuousLinearMap.snd ℝ (Output n) (Output n)
  let J := (rotation n).toContinuousLinearEquiv.toContinuousLinearMap
  let K := (rotation n).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L : Output n × Output n →L[ℝ] Output n × Output n × Output n :=
    (u+v).prod ((u + J.comp v).prod (u + K.comp v))
  change IsGaussian (((seedLaw n).prod (seedLaw n)).map L)
  have : SecondCountableTopology (Output n) := PiLp.secondCountableTopology 2 (fun _ : Ix n => ℂ)
  have : BorelSpace (Output n × Output n × Output n) := Prod.borelSpace
  exact isGaussian_map (μ := (seedLaw n).prod (seedLaw n)) L

theorem seedPhaseCoord_memLp (n : ℕ) (i : Ix n) (a : ℂ) :
    MemLp (fun x : Output n => a * x i) 2 (seedLaw n) := (seedCoord_memLp n i).const_mul _

theorem triple_coord_centered (n : ℕ) (i : Ix n) (r : Fin 3) :
    ∫ x, jointCoordinate r i x ∂tripleLaw n = 0 := by
  rw [tripleLaw, integral_map (measurable_readTriple n).aemeasurable
    (measurable_jointCoordinate r i).aestronglyMeasurable]
  simp_rw [readTriple_coordinate_model]
  have hfst : MeasurePreserving (Prod.fst : Output n × Output n → Output n)
      ((seedLaw n).prod (seedLaw n)) (seedLaw n) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Output n × Output n → Output n)
      ((seedLaw n).prod (seedLaw n)) (seedLaw n) := measurePreserving_snd
  have hi := (seedCoord_memLp n i).integrable (by norm_num)
  have hj := (seedPhaseCoord_memLp n i (phase i r)).integrable (by norm_num)
  have hi' : Integrable (fun x : Output n × Output n => x.1 i)
      ((seedLaw n).prod (seedLaw n)) := hfst.integrable_comp_of_integrable hi
  have hj' : Integrable (fun x : Output n × Output n => phase i r * x.2 i)
      ((seedLaw n).prod (seedLaw n)) := hsnd.integrable_comp_of_integrable hj
  rw [integral_add hi' hj', integral_law_of_preserving hfst hi.aestronglyMeasurable,
    integral_law_of_preserving hsnd hj.aestronglyMeasurable, integral_const_mul,
    seedCoord_mean, mul_zero, add_zero]

theorem triple_hermitian (n : ℕ) (i j : Ix n) (r t : Fin 3) :
    (∫ z, jointCoordinate r i z * conj (jointCoordinate t j z) ∂tripleLaw n) =
      if i = j then (1 + phase i r * conj (phase j t)) / 2 else 0 := by
  have hmeas : Measurable (fun z => jointCoordinate r i z * conj (jointCoordinate t j z)) :=
    (measurable_jointCoordinate r i).mul
      (continuous_star.measurable.comp (measurable_jointCoordinate t j))
  rw [tripleLaw, integral_map (measurable_readTriple n).aemeasurable hmeas.aestronglyMeasurable]
  simp_rw [readTriple_coordinate_model, map_add, map_mul]
  have ha := seedCoord_memLp n i
  have hb := seedPhaseCoord_memLp n i (phase i r)
  have hc : MemLp (fun x : Output n => conj (x j)) 2 (seedLaw n) := (seedCoord_memLp n j).star
  have hd : MemLp (fun x : Output n => conj (phase j t) * conj (x j)) 2 (seedLaw n) :=
    hc.const_mul _
  have h0b : (∫ x : Output n, phase i r * x i ∂seedLaw n) = 0 := by
    rw [integral_const_mul, seedCoord_mean, mul_zero]
  rw [independent_sum_mul (seedLaw n) ha hb hc hd (seedCoord_mean n i) h0b, seed_hermitian]
  have he : (fun x : Output n => (phase i r * x i) * (conj (phase j t) * conj (x j))) =
      fun x => (phase i r * conj (phase j t)) * (x i * conj (x j)) := by funext x; ring
  rw [he, integral_const_mul, seed_hermitian]
  split <;> (simp <;> ring)

theorem triple_pseudo (n : ℕ) (i j : Ix n) (r t : Fin 3) :
    (∫ z, jointCoordinate r i z * jointCoordinate t j z ∂tripleLaw n) = 0 := by
  have hmeas : Measurable (fun z => jointCoordinate r i z * jointCoordinate t j z) :=
    (measurable_jointCoordinate r i).mul (measurable_jointCoordinate t j)
  rw [tripleLaw, integral_map (measurable_readTriple n).aemeasurable hmeas.aestronglyMeasurable]
  simp_rw [readTriple_coordinate_model]
  have h0b : (∫ x : Output n, phase i r * x i ∂seedLaw n) = 0 := by
    rw [integral_const_mul, seedCoord_mean, mul_zero]
  rw [independent_sum_mul (seedLaw n) (seedCoord_memLp n i) (seedPhaseCoord_memLp n i (phase i r))
    (seedCoord_memLp n j) (seedPhaseCoord_memLp n j (phase j t)) (seedCoord_mean n i) h0b, seed_pseudo]
  have he : (fun x : Output n => (phase i r * x i) * (phase j t * x j)) =
      fun x => (phase i r * phase j t) * (x i * x j) := by funext x; ring
  rw [he, integral_const_mul, seed_pseudo, mul_zero, add_zero]

/-- The precise Hermitian matrix in Eq. (18) of BKLM, with the role index
taken modulo three and the sector index distinguishing conjugate blocks. -/
noncomputable def matrix18 (a b : Fin 2 × Fin 3) : ℂ :=
  if a.1 ≠ b.1 then 0 else if a.2 = b.2 then 1 else
    if b.2 = a.2 + 1 then (1 + (if a.1 = 0 then ζ else conj ζ)) / 2
    else (1 + (if a.1 = 0 then conj ζ else ζ)) / 2

theorem triple_covariance_eq18 (n : ℕ) (i j : Ix n) (r t : Fin 3) :
    (∫ z, jointCoordinate r i z * conj (jointCoordinate t j z) ∂tripleLaw n) =
      if i.2 = j.2 then matrix18 (i.1,r) (j.1,t) else 0 := by
  rw [triple_hermitian]
  obtain ⟨a,i⟩ := i
  obtain ⟨b,j⟩ := j
  by_cases hij : i = j
  · subst j
    by_cases hab : a = b
    · subst b
      have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
      fin_cases a <;> fin_cases r <;> fin_cases t <;>
        simp [phase, matrix18, Fin.ext_iff, ζ] <;>
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith [hs]
    · simp [matrix18, hab]
  · simp [hij]

/-- Direct exponent-four Gaussian box inequality for the law whose covariance
and pseudo-covariance are verified above. -/
theorem eq18_box_bound (n : ℕ) {f g h : Output n → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1) :
    ‖∫ r, f r.1 * g r.2.1 * h r.2.2 ∂tripleLaw n‖^4 ≤
      BKLMCenteredBox.centeredBox (seedLaw n) (seedLaw n) f :=
  complex_box_bound n hf hg hh bf bg bh

#print axioms jointGaussian
#print axioms eq18_box_bound
#print axioms seed_coord_mixed
#print axioms seed_hermitian
#print axioms seed_pseudo
#print axioms triple_coord_centered
#print axioms triple_hermitian
#print axioms triple_pseudo
#print axioms triple_covariance_eq18

end BKLMComplexBoxMoments
