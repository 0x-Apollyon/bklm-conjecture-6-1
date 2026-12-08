module

public import BKLMGaussianSmoothing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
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
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Cast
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


open MeasureTheory ProbabilityTheory
namespace BKLMGaussianPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def path (x y : E) (t : ℝ) :=
  Real.cos t • x + Real.sin t • y

noncomputable def velocity (x y : E) (t : ℝ) :=
  (-Real.sin t) • x + Real.cos t • y

theorem hasDerivAt_path (x y : E) (t : ℝ) :
    HasDerivAt (path x y) (velocity x y t) t := by
  exact (Real.hasDerivAt_cos t).smul_const x |>.add ((Real.hasDerivAt_sin t).smul_const y)

theorem hasDerivAt_observable {h : E → ℂ} {D : E →L[ℝ] ℂ}
    (x y : E) (t : ℝ) (hd : HasFDerivAt h D (path x y t)) :
    HasDerivAt (fun s => h (path x y s)) (D (velocity x y t)) t :=
  hd.comp_hasDerivAt t (hasDerivAt_path x y t)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]

/-- The integrand in the perturbation energy does not change with angle:
the Gaussian position and its instantaneous velocity are again independent. -/
theorem integrable_transport_energy (t : ℝ) (G : E × E → ℝ) (hG : Measurable G) :
    (∫ w, G (path w.1 w.2.1 t, velocity w.1 w.2.1 t)
          ∂BKLMGaussianSmoothing.law E) =
      ∫ w, G (w.1,w.2.1) ∂BKLMGaussianSmoothing.law E := by
  let A : BKLMGaussianSmoothing.Seeds E →L[ℝ] E × E :=
    BKLMGaussianSmoothing.mix (Real.cos t) (Real.sin t) 0 0 (-Real.sin t) (Real.cos t) 0 0
  let B : BKLMGaussianSmoothing.Seeds E →L[ℝ] E × E :=
    BKLMGaussianSmoothing.mix 1 0 0 0 0 1 0 0
  let μ := BKLMGaussianSmoothing.law E
  have hA : ∀ w, A w = (path w.1 w.2.1 t, velocity w.1 w.2.1 t) := by
    intro w
    simp only [A, BKLMGaussianSmoothing.mix_apply, zero_smul, add_zero, path, velocity]
  have hB : ∀ w, B w = (w.1,w.2.1) := by
    intro w
    simp [B, BKLMGaussianSmoothing.mix_apply]
  simp_rw [← hA, ← hB]
  rw [← integral_map A.measurable.aemeasurable hG.aestronglyMeasurable,
    ← integral_map B.measurable.aemeasurable hG.aestronglyMeasurable]
  have transport : μ.map A = μ.map B :=
    BKLMGaussianSmoothing.rotated_inputs (Real.cos t) (Real.sin t) (Real.cos_sq_add_sin_sq t)
  rw [transport]

#print axioms hasDerivAt_observable
#print axioms integrable_transport_energy

/-- Cauchy for a single Bochner integral, in a form suited to restriction to a time interval. -/
theorem sq_norm_integral_le {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → F}
    (h1 : Integrable f μ) (h2 : Integrable (fun w => ‖f w‖^2) μ)
    (ha : 0 < μ.real Set.univ) :
    ‖∫ w, f w ∂μ‖^2 ≤ μ.real Set.univ * ∫ w, ‖f w‖^2 ∂μ := by
  let a := μ.real Set.univ
  let b := ∫ w, ‖f w‖ ∂μ
  let m := b/a
  have hm : m*a = b := div_mul_cancel₀ b ha.ne'
  have hN : Integrable (fun w => 2*m*‖f w‖) μ := h1.norm.const_mul _
  have hC : Integrable (fun _ : Ω => m^2) μ := integrable_const _
  have hI : 0 ≤ ∫ w, (‖f w‖-m)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have he : (fun w => (‖f w‖-m)^2) = fun w => (‖f w‖^2 - 2*m*‖f w‖) + m^2 := by
    funext w
    ring
  rw [he] at hI
  change 0 ≤ ∫ w, (((fun z => ‖f z‖^2) - (fun z => 2*m*‖f z‖)) w + m^2) ∂μ at hI
  rw [integral_add (h2.sub hN) hC] at hI
  simp only [Pi.sub_apply] at hI
  rw [integral_sub h2 hN, integral_const_mul, integral_const] at hI
  change 0 ≤ (∫ w, ‖f w‖^2 ∂μ) - (2*m)*b + a*(m^2) at hI
  have hII := mul_nonneg (le_of_lt ha) hI
  have hb2 : b^2 ≤ a * ∫ w, ‖f w‖^2 ∂μ := by
    rw [← hm]
    have hII' : 0 ≤ a * ((∫ w, ‖f w‖^2 ∂μ) - 2*m*(m*a) + a*m^2) := by
      rw [hm]
      exact hII
    nlinarith only [hII']
  have hh : ‖∫ w, f w ∂μ‖ ≤ b := norm_integral_le_integral_norm f
  exact (pow_le_pow_left₀ (norm_nonneg _) hh _).trans hb2

#print axioms sq_norm_integral_le

/-- Moving both a standard Gaussian and its velocity by the same rotation
bounds integrated endpoint motion by angle squared times derivative energy.
The derivative is allowed to be unbounded; the product integrability
assumption holds for a smooth modulated polynomial with polynomial growth. -/
theorem perturbation (a : ℝ) (ha : 0 < a) (h : E → ℂ) (D : E → E →L[ℝ] ℂ)
    (hD : ∀ x, HasFDerivAt h (D x) x) (hc : Continuous D)
    (hi : Integrable (fun p : BKLMGaussianSmoothing.Seeds E × ℝ =>
      ‖D (path p.1.1 p.1.2.1 p.2) (velocity p.1.1 p.1.2.1 p.2)‖^2)
      ((BKLMGaussianSmoothing.law E).prod (volume.restrict (Set.Ioc 0 a)))) :
    (∫ w, ‖h (path w.1 w.2.1 a) - h w.1‖^2 ∂BKLMGaussianSmoothing.law E) ≤
      a^2 * (∫ w, ‖D w.1 w.2.1‖^2 ∂BKLMGaussianSmoothing.law E) := by
  let μ := BKLMGaussianSmoothing.law E
  let τ : Measure ℝ := volume.restrict (Set.Ioc 0 a)
  let V := fun (w : BKLMGaussianSmoothing.Seeds E) (t : ℝ) =>
    D (path w.1 w.2.1 t) (velocity w.1 w.2.1 t)
  let F := fun w : BKLMGaussianSmoothing.Seeds E => ‖h (path w.1 w.2.1 a) - h w.1‖^2
  have hτ : τ.real Set.univ = a := by
    simp [τ, measureReal_def, Real.volume_Ioc, ha.le]
  have he (w : BKLMGaussianSmoothing.Seeds E) :
      (∫ t, V w t ∂τ) = h (path w.1 w.2.1 a) - h w.1 := by
    have hvc : Continuous (V w) := by
      dsimp [V, path, velocity]
      fun_prop
    rw [← intervalIntegral.integral_of_le ha.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => h (path w.1 w.2.1 t))
      (fun t _ => hasDerivAt_observable _ _ _ (hD _))
      (hvc.intervalIntegrable 0 a)]
    simp [path]
  have hi' : Integrable (Function.uncurry (fun w t => ‖V w t‖^2)) (μ.prod τ) := hi
  have hint : Integrable (fun w => a * ∫ t, ‖V w t‖^2 ∂τ) μ :=
    hi'.integral_prod_left.const_mul _
  have hle : ∀ᵐ w ∂μ, F w ≤ a * ∫ t, ‖V w t‖^2 ∂τ := by
    filter_upwards [hi'.prod_right_ae] with w hw
    have hv : Continuous (V w) := by
      dsimp [V, path, velocity]
      fun_prop
    have hv' : Integrable (V w) τ := by
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp (hv.intervalIntegrable 0 a)
    have q := sq_norm_integral_le hv' hw (by rw [hτ]; exact ha)
    rw [he, hτ] at q
    exact q
  have hF : Continuous F := by
    have hh : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
    dsimp [F, path]
    fun_prop
  have hFi : Integrable F μ := hint.mono' hF.aestronglyMeasurable (by
    filter_upwards [hle] with w hw
    change ‖F w‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F w from sq_nonneg _)]
    exact hw)
  change (∫ w, F w ∂μ) ≤ _
  refine (integral_mono_ae hFi hint hle).trans_eq ?_
  rw [integral_const_mul, integral_integral_swap hi']
  have hconst : (fun t => ∫ w, ‖V w t‖^2 ∂μ) =
      fun _ : ℝ => ∫ w, ‖D w.1 w.2.1‖^2 ∂μ := by
    funext t
    exact integrable_transport_energy t (fun p => ‖D p.1 p.2‖^2) (by fun_prop)
  rw [hconst, integral_const]
  change a * (τ.real Set.univ * _) = _
  rw [hτ]
  ring

#print axioms perturbation

/-- Conditional Jensen converts the same perturbation estimate to an L²
estimate on the Mehler average itself. -/
theorem mehler_difference (a : ℝ) (ha : 0 < a) (h : E → ℂ) (D : E → E →L[ℝ] ℂ)
    (hD : ∀ x, HasFDerivAt h (D x) x) (hc : Continuous D)
    (hh : MemLp h 2 (stdGaussian E))
    (hi : Integrable (fun p : BKLMGaussianSmoothing.Seeds E × ℝ =>
      ‖D (path p.1.1 p.1.2.1 p.2) (velocity p.1.1 p.1.2.1 p.2)‖^2)
      ((BKLMGaussianSmoothing.law E).prod (volume.restrict (Set.Ioc 0 a)))) :
    (∫ x, ‖(∫ y, h (path x y a) ∂stdGaussian E) - h x‖^2 ∂stdGaussian E) ≤
      a^2 * (∫ w, ‖D w.1 w.2.1‖^2 ∂BKLMGaussianSmoothing.law E) := by
  let γ := stdGaussian E
  let μ := BKLMGaussianSmoothing.law E
  let ν := γ.prod (γ.prod γ)
  let A : BKLMGaussianSmoothing.Seeds E →L[ℝ] E :=
    BKLMGaussianSmoothing.row (Real.cos a) (Real.sin a) 0 0
  have hA : μ.map A = γ := by
    apply BKLMGaussianSmoothing.row_std
    simp [Real.cos_sq_add_sin_sq]
  have hAA (w : BKLMGaussianSmoothing.Seeds E) : A w = path w.1 w.2.1 a := by
    simp only [A, BKLMGaussianSmoothing.row_apply, zero_smul, add_zero, path]
  have hproj : μ.map (Prod.fst : BKLMGaussianSmoothing.Seeds E → E) = γ := by
    simp [μ, γ, BKLMGaussianSmoothing.law]
  change MemLp h 2 γ at hh
  have hPath : MemLp (h ∘ A) 2 μ := (hA.symm ▸ hh).comp_of_map A.measurable.aemeasurable
  have hStart : MemLp (h ∘ Prod.fst) 2 μ :=
    (hproj.symm ▸ hh).comp_of_map measurable_fst.aemeasurable
  let Q : BKLMGaussianSmoothing.Seeds E → ℂ := fun w => h (path w.1 w.2.1 a) - h w.1
  have hQ : MemLp Q 2 μ := by
    have eq : Q = (h ∘ A) - (h ∘ Prod.fst) := by
      funext w
      simp [Q, hAA]
    rw [eq]
    exact hPath.sub hStart
  have h1 : Integrable Q μ := hQ.integrable (by norm_num)
  have h2 : Integrable (fun w => ‖Q w‖^2) μ := by
    rw [← memLp_one_iff_integrable]
    simpa using hQ.norm_rpow (by norm_num : (2:ENNReal) ≠ 0)
  change Integrable Q (γ.prod ν) at h1
  change Integrable (fun w => ‖Q w‖^2) (γ.prod ν) at h2
  have hJ : ∀ᵐ x ∂γ, ‖(∫ y, h (path x y a) ∂γ) - h x‖^2 ≤
      ∫ z, ‖Q (x,z)‖^2 ∂ν := by
    filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with x x1 x2
    have e := sq_norm_integral_le x1 x2 (by simp [measureReal_def])
    have g1 : Integrable (fun z : E × E × E => h (path x z.1 a)) ν := by
      have e' : (fun z : E × E × E => h (path x z.1 a)) = fun z => Q (x,z) + h x := by
        funext z
        simp [Q]
      rw [e']
      exact x1.add (integrable_const (h x))
    have eq1 : (∫ z : E × E × E, Q (x,z) ∂ν) = (∫ y, h (path x y a) ∂γ) - h x := by
      change (∫ z : E × E × E, h (path x z.1 a) - h x ∂ν) = _
      rw [integral_sub g1 (integrable_const _), integral_const]
      change (∫ z : E × E × E, h (path x z.1 a) ∂γ.prod (γ.prod γ)) -
        ν.real Set.univ • h x = _
      rw [integral_prod _ g1]
      simp [measureReal_def]
    simpa [eq1, measureReal_def] using e
  let R : E → ℝ := fun x => ‖(∫ y, h (path x y a) ∂γ) - h x‖^2
  have hcH : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  have hmr : Measurable R := by
    have m : Measurable (fun z : E × E => h (path z.1 z.2 a)) := by
      unfold path
      fun_prop
    have t : Measurable (fun x => ∫ y, h (path x y a) ∂γ) :=
      m.stronglyMeasurable.integral_prod_right'.measurable
    exact ((t.sub hcH.measurable).norm).pow_const 2
  have hRi : Integrable R γ := h2.integral_prod_left.mono' hmr.aestronglyMeasurable (by
    filter_upwards [hJ] with x hx
    change ‖R x‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R x from sq_nonneg _)]
    exact hx)
  calc
    _ ≤ ∫ x, ∫ z, ‖Q (x,z)‖^2 ∂ν ∂γ := integral_mono_ae hRi h2.integral_prod_left hJ
    _ = ∫ w, ‖Q w‖^2 ∂μ := (integral_prod _ h2).symm
    _ ≤ _ := perturbation a ha h D hD hc hi

#print axioms mehler_difference

theorem energy_product_integrable (a : ℝ) (D : E → E →L[ℝ] ℂ) (hc : Continuous D)
    (hbase : Integrable (fun w : BKLMGaussianSmoothing.Seeds E => ‖D w.1 w.2.1‖^2)
      (BKLMGaussianSmoothing.law E)) :
    Integrable (fun p : BKLMGaussianSmoothing.Seeds E × ℝ =>
      ‖D (path p.1.1 p.1.2.1 p.2) (velocity p.1.1 p.1.2.1 p.2)‖^2)
      ((BKLMGaussianSmoothing.law E).prod (volume.restrict (Set.Ioc 0 a))) := by
  let μ := BKLMGaussianSmoothing.law E
  let τ : Measure ℝ := volume.restrict (Set.Ioc 0 a)
  let G : E × E → ℝ := fun p => ‖D p.1 p.2‖^2
  let F : BKLMGaussianSmoothing.Seeds E × ℝ → ℝ := fun p =>
    G (path p.1.1 p.1.2.1 p.2, velocity p.1.1 p.1.2.1 p.2)
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hF : Measurable F := by dsimp [F, path, velocity]; fun_prop
  change Integrable F (μ.prod τ)
  apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with t
    let A : BKLMGaussianSmoothing.Seeds E →L[ℝ] E × E :=
      BKLMGaussianSmoothing.mix (Real.cos t) (Real.sin t) 0 0 (-Real.sin t) (Real.cos t) 0 0
    let B : BKLMGaussianSmoothing.Seeds E →L[ℝ] E × E :=
      BKLMGaussianSmoothing.mix 1 0 0 0 0 1 0 0
    have hA (w : BKLMGaussianSmoothing.Seeds E) : G (A w) = F (w,t) := by
      simp only [A, BKLMGaussianSmoothing.mix_apply, zero_smul, add_zero, F, path, velocity]
    have hB (w : BKLMGaussianSmoothing.Seeds E) : G (B w) = ‖D w.1 w.2.1‖^2 := by
      simp [B, G, BKLMGaussianSmoothing.mix_apply]
    have hgB : Integrable G (μ.map B) := by
      apply (integrable_map_measure hG.aestronglyMeasurable B.measurable.aemeasurable).mpr
      change Integrable (fun w => G (B w)) μ
      simp_rw [hB]
      exact hbase
    have hl : μ.map A = μ.map B :=
      BKLMGaussianSmoothing.rotated_inputs (Real.cos t) (Real.sin t) (Real.cos_sq_add_sin_sq t)
    have H := (integrable_map_measure hG.aestronglyMeasurable A.measurable.aemeasurable).mp (hl ▸ hgB)
    change Integrable (fun w => G (A w)) μ at H
    simpa only [hA] using H
  · have hEq : (fun t => ∫ w, ‖F (w,t)‖ ∂μ) = fun _ : ℝ => ∫ w, G (w.1,w.2.1) ∂μ := by
      funext t
      have he (w : BKLMGaussianSmoothing.Seeds E) :
          ‖F (w,t)‖ = G (path w.1 w.2.1 t, velocity w.1 w.2.1 t) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F (w,t) from sq_nonneg _)]
      simp_rw [he]
      exact integrable_transport_energy t G hG
    rw [hEq]
    exact integrable_const _

theorem mehler_difference_of_energy (a : ℝ) (ha : 0 < a) (h : E → ℂ) (D : E → E →L[ℝ] ℂ)
    (hD : ∀ x, HasFDerivAt h (D x) x) (hc : Continuous D)
    (hh : MemLp h 2 (stdGaussian E))
    (hbase : Integrable (fun w : BKLMGaussianSmoothing.Seeds E => ‖D w.1 w.2.1‖^2)
      (BKLMGaussianSmoothing.law E)) :
    (∫ x, ‖(∫ y, h (path x y a) ∂stdGaussian E) - h x‖^2 ∂stdGaussian E) ≤
      a^2 * (∫ w, ‖D w.1 w.2.1‖^2 ∂BKLMGaussianSmoothing.law E) :=
  mehler_difference a ha h D hD hc hh (energy_product_integrable a D hc hbase)

#print axioms energy_product_integrable
#print axioms mehler_difference_of_energy
end BKLMGaussianPath
