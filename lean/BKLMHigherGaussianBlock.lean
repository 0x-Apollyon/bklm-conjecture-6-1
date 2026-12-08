module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import BKLMHigherResidualPSD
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


open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder
noncomputable section
namespace BKLMHigherGaussianBlock
open BKLMHigherResidualPSD

abbrev E := EuclideanSpace ℝ I
abbrev B := EuclideanSpace ℝ (Fin 3)

def baseCov : Matrix (Fin 3) (Fin 3) ℝ := (1/12 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem baseCov_PSD : baseCov.PosSemidef :=
  Matrix.PosSemidef.one.smul (by norm_num : (0:ℝ) ≤ 1/12)

def baseLaw : Measure B := multivariateGaussian 0 baseCov
def residLaw (k : ℕ) : Measure E := multivariateGaussian 0 (resid k)

instance : IsGaussian baseLaw := inferInstanceAs (IsGaussian (multivariateGaussian 0 baseCov))
instance (k : ℕ) : IsGaussian (residLaw k) :=
  inferInstanceAs (IsGaussian (multivariateGaussian 0 (resid k)))

def addBase : E × B →L[ℝ] E :=
  EuclideanSpace.equiv (𝕜 := ℝ) (ι := I) |>.symm.toContinuousLinearMap |>.comp
    (ContinuousLinearMap.pi fun i : I =>
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ E B) +
      (EuclideanSpace.proj i.2).comp (ContinuousLinearMap.snd ℝ E B))

@[simp] theorem addBase_apply (p : E × B) (i : I) :
    addBase p i = p.1 i + p.2 i.2 := rfl

section Helpers
variable {ι : Type*} [Fintype ι]

theorem gaussian_ext_coords [DecidableEq ι]
    (μ ν : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] [IsGaussian ν]
    (hm : μ[id] = ν[id])
    (hc : ∀ i j, cov[fun x ↦ x i, fun x ↦ x j; μ] = cov[fun x ↦ x i, fun x ↦ x j; ν]) :
    μ = ν := by
  apply IsGaussian.ext hm
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covarianceBilin_apply_eq_cov]
  · simpa [PiLp.inner_apply] using hc i j
  · exact IsGaussian.memLp_two_id
  · exact IsGaussian.memLp_two_id

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {f g : Ω → ℝ} {u v : Ω' → ℝ}

theorem covariance_sum_prod (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    cov[fun p : Ω × Ω' ↦ f p.1 + u p.2, fun p ↦ g p.1 + v p.2; μ.prod ν] =
      cov[f,g;μ] + cov[u,v;ν] := by
  change cov[(fun p : Ω × Ω' ↦ f p.1) + (fun p ↦ u p.2),
    (fun p ↦ g p.1) + (fun p ↦ v p.2); μ.prod ν] = _
  have hf' := hf.comp_fst ν
  have hg' := hg.comp_fst ν
  have hu' := hu.comp_snd μ
  have hv' := hv.comp_snd μ
  have hfg : cov[fun p : Ω × Ω' ↦ f p.1, fun p ↦ g p.1; μ.prod ν] = cov[f,g;μ] := by
    have he : (μ.prod ν).map Prod.fst = μ := by simp
    rw [← covariance_map_fun (he.symm ▸ hf.aestronglyMeasurable)
      (he.symm ▸ hg.aestronglyMeasurable) measurable_fst.aemeasurable, he]
  have huv : cov[fun p : Ω × Ω' ↦ u p.2, fun p ↦ v p.2; μ.prod ν] = cov[u,v;ν] := by
    have he : (μ.prod ν).map Prod.snd = ν := by simp
    rw [← covariance_map_fun (he.symm ▸ hu.aestronglyMeasurable)
      (he.symm ▸ hv.aestronglyMeasurable) measurable_snd.aemeasurable, he]
  have hfu := covariance_fst_snd_prod hf hv
  have hgu := covariance_fst_snd_prod hg hu
  rw [covariance_add_left hf' hu' (hg'.add hv'), covariance_add_right hf' hg' hv',
    covariance_add_right hu' hg' hv', covariance_comm (fun p : Ω × Ω' ↦ u p.2) (fun p ↦ g p.1),
    hfg, huv, hfu, hgu]
  ring

end Helpers

theorem higher_seed_law (k : ℕ) (hk : 2 ≤ k) :
    ((residLaw k).prod baseLaw).map addBase = multivariateGaussian 0 (target k) := by
  apply gaussian_ext_coords
  · change (∫ x, x ∂((residLaw k).prod baseLaw).map addBase) =
      ∫ x, x ∂multivariateGaussian 0 (target k)
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian,
      ← ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id _,
      integral_continuousLinearMap_prod]
    · have e1 := ContinuousLinearMap.integral_comp_id_comm
        (μ := residLaw k) IsGaussian.integrable_id
        (addBase.comp (ContinuousLinearMap.inl ℝ E B))
      have e2 := ContinuousLinearMap.integral_comp_id_comm
        (μ := baseLaw) IsGaussian.integrable_id
        (addBase.comp (ContinuousLinearMap.inr ℝ E B))
      change (∫ x, addBase.comp (ContinuousLinearMap.inl ℝ E B) x ∂residLaw k) + 
        (∫ x, addBase.comp (ContinuousLinearMap.inr ℝ E B) x ∂baseLaw) = _
      rw [e1,e2]
      unfold residLaw baseLaw
      simp only [integral_id_multivariateGaussian,
        map_zero]
      simp
    · exact IsGaussian.integrable_id
    · exact IsGaussian.integrable_id
    · exact IsGaussian.integrable_id
  · intro i j
    rw [covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
    simp only [addBase_apply]
    have hE (l : I) : MemLp (fun x : E ↦ x l) 2 (residLaw k) :=
      IsGaussian.memLp_dual _ (EuclideanSpace.proj l : StrongDual ℝ E) 2 (by norm_num)
    have hB (l : Fin 3) : MemLp (fun x : B ↦ x l) 2 baseLaw :=
      IsGaussian.memLp_dual _ (EuclideanSpace.proj l : StrongDual ℝ B) 2 (by norm_num)
    rw [covariance_sum_prod (hE i) (hE j) (hB i.2) (hB j.2)]
    unfold baseLaw residLaw
    rw [covariance_eval_multivariateGaussian (resid_PSD k hk),
      covariance_eval_multivariateGaussian baseCov_PSD,
      covariance_eval_multivariateGaussian (target_PSD k hk)]
    have he : baseCov i.2 j.2 = common i j := by simp [baseCov, common, Matrix.one_apply]
    rw [he]
    simp [resid]

def residSeed (k : ℕ) : E →L[ℝ] E := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (resid k))

theorem resid_seed_law (k : ℕ) :
    (stdGaussian E).map (residSeed k) = residLaw k := by
  simp [residSeed, residLaw, multivariateGaussian]

theorem base_seed_law :
    (Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 (1/12))).map (toLp 2) = baseLaw := by
  unfold baseLaw
  apply Measure.ext_of_charFun (E := B)
  ext x
  rw [charFun_pi, charFun_multivariateGaussian baseCov_PSD]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  unfold baseCov
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- In the literal independence coordinates used by the positivity theorem,
the second component is the common product Gaussian with scalar variance 1/12. -/
def higherJointMap (k : ℕ) (p : E × (Fin 3 → ℝ)) : E :=
  addBase (residSeed k p.1, toLp 2 p.2)

theorem higherJointMap_continuous (k : ℕ) : Continuous (higherJointMap k) := by
  unfold higherJointMap
  fun_prop

@[simp] theorem higherJointMap_zero (k : ℕ) : higherJointMap k 0 = 0 := by
  change addBase (residSeed k 0, toLp 2 0) = 0
  simp only [map_zero, WithLp.toLp_zero]
  exact addBase.map_zero

theorem higher_joint_seed_law (k : ℕ) (hk : 2 ≤ k) :
    ((stdGaussian E).prod (Measure.pi (fun _ : Fin 3 => gaussianReal 0 (1/12)))).map
      (higherJointMap k) = multivariateGaussian 0 (target k) := by
  rw [← higher_seed_law k hk, ← resid_seed_law k, ← base_seed_law,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

#print axioms higher_joint_seed_law
#print axioms base_seed_law
#print axioms higher_seed_law
#print axioms resid_seed_law
end BKLMHigherGaussianBlock
