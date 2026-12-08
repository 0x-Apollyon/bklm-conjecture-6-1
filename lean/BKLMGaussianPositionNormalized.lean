module

public import BKLMGaussianPositionTransfer

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace BigOperators
noncomputable section
namespace BKLMGaussianPositionNormalized
open BKLMGaussianPositionError BKLMGaussianPositionTransfer
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [Fintype ι]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E] in
theorem hs_bound (b : OrthonormalBasis ι ℝ E) (D : E →L[ℝ] ℂ)
    (u : E) : ‖D u‖^2 ≤ ‖u‖^2 * ∑ i, ‖D (b i)‖^2 := by
  classical
  have h1 : D u = ∑ i, b.repr u i • D (b i) := by
    conv_lhs => rw [← b.sum_repr u, map_sum]
    simp only [map_smul]
  have h2 : ‖D u‖ ≤ ∑ i, |b.repr u i| * ‖D (b i)‖ := by
    rw [h1]
    simpa only [norm_smul, Real.norm_eq_abs] using
      norm_sum_le Finset.univ (fun i => b.repr u i • D (b i))
  have h3 := (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |b.repr u i|) (fun i => ‖D (b i)‖))
  simpa only [sq_abs, ← Real.norm_eq_abs, ← EuclideanSpace.norm_sq_eq, b.repr.norm_map] using h3

/-- Hilbert–Schmidt unit directions give the same dimension-independent
weighted midpoint approximation bound, in any orthonormal coordinates. -/
theorem normalized_position_error (b : OrthonormalBasis ι ℝ E) (D : E →L[ℝ] ℂ)
    (hD : ∑ i, ‖D (b i)‖^2 ≤ 1) (H : E → ℝ) (hm : Measurable H)
    (hh : ∀ u, 0 ≤ H u)
    (hI : Integrable (fun u => (1+‖u‖^2) * H u) (stdGaussian E)) :
    (∫ p : E × E, ‖D p.1‖^2 * H ((pair p).1) ∂(stdGaussian E).prod (stdGaussian E)) ≤
      (1/2) * ∫ u, (1+‖u‖^2) * H u ∂stdGaussian E := by
  apply position_error_le D H hm hh _ _ hI
  · intro u
    have hh := (hs_bound b D u).trans (mul_le_mul_of_nonneg_left hD (sq_nonneg _))
    nlinarith [norm_nonneg (D u), norm_nonneg u]
  · rw [BKLMGaussianDirectional.directional_moment D b]
    exact hD

#print axioms hs_bound
#print axioms normalized_position_error
end BKLMGaussianPositionNormalized
