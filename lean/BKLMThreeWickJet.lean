module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import BKLMGaussianQuadraticJet
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

noncomputable section
namespace BKLMThreeWickJet
open BKLMGaussianQuadraticJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem integral_projection_jet (n : ℕ) (u : E) (C : ℝ) :
    (∫ x, jet n ⟪u,x⟫ C ∂stdGaussian E) = jet n 0 (C + ‖u‖^2/2) := by
  let L := InnerProductSpace.toDual ℝ E u
  have hμ : (stdGaussian E).map L = gaussianReal 0 (‖u‖^2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian, LinearIsometryEquiv.norm_map]
    have hm : ∫ x, L x ∂stdGaussian E = 0 := by
      calc
        _ = L (∫ x : E, x ∂stdGaussian E) := L.integral_comp_comm (μ := stdGaussian E) IsGaussian.integrable_id
        _ = _ := by rw [integral_id_stdGaussian, map_zero]
    rw [hm]
  have hg : Measurable (fun y : ℝ => jet n y C) := by
    simp_rw [jet_eq_sum]
    fun_prop
  change (∫ x, jet n (L x) C ∂stdGaussian E) = _
  rw [← integral_map L.continuous.measurable.aemeasurable hg.aestronglyMeasurable,
    hμ, integral_jet, Real.coe_toNNReal _ (sq_nonneg _)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cross (u v w : E) (a b c : ℝ) :
    -(a^2*‖u‖^2+b^2*‖v‖^2+c^2*‖w‖^2)/2 + ‖a • u + b • v + c • w‖^2/2 =
      a*b*⟪u,v⟫ + a*c*⟪u,w⟫ + b*c*⟪v,w⟫ := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
  ring

/-- Expected finite Taylor jet of the product of three directional Gaussian
Wick generating functions. There is one dummy Taylor variable, and the three
scalar weights are completely independent. The input directions can be
arbitrary, dependent, or zero. -/
theorem integral_three_jet (n : ℕ) (u v w : E) (a b c : ℝ) :
    (∫ x : E, iteratedDeriv n (fun t : ℝ =>
      Real.exp (a*t*⟪u,x⟫-(a*t)^2*‖u‖^2/2) *
      Real.exp (b*t*⟪v,x⟫-(b*t)^2*‖v‖^2/2) *
      Real.exp (c*t*⟪w,x⟫-(c*t)^2*‖w‖^2/2)) 0 ∂stdGaussian E) =
      jet n 0 (a*b*⟪u,v⟫ + a*c*⟪u,w⟫ + b*c*⟪v,w⟫) := by
  have h (x : E) : (fun t : ℝ =>
      Real.exp (a*t*⟪u,x⟫-(a*t)^2*‖u‖^2/2) *
      Real.exp (b*t*⟪v,x⟫-(b*t)^2*‖v‖^2/2) *
      Real.exp (c*t*⟪w,x⟫-(c*t)^2*‖w‖^2/2)) =
      fun t : ℝ => Real.exp
        (⟪a • u + b • v + c • w,x⟫ * t + (-(a^2*‖u‖^2+b^2*‖v‖^2+c^2*‖w‖^2)/2)*t^2) := by
    funext t
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [inner_add_left, real_inner_smul_left]
    ring
  simp_rw [h]
  change (∫ x, jet n ⟪a • u + b • v + c • w,x⟫
    (-(a^2*‖u‖^2+b^2*‖v‖^2+c^2*‖w‖^2)/2) ∂stdGaussian E) = _
  rw [integral_projection_jet, cross]

#print axioms integral_projection_jet
#print axioms integral_three_jet
end BKLMThreeWickJet
