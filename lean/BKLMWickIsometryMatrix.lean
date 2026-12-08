module

public import BKLMWickRoleLift
public import BKLMTensorFlatteningLift

@[expose] public section


open Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickIsometryMatrix
open BKLMTensorFlatteningLift BKLMGradientProperFlattening BKLMWickPureTensor
variable {ι κ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype J]
local notation "E" => EuclideanSpace ℝ ι
local notation "V" => EuclideanSpace ℝ κ

def coordinateMatrix (L : E →ₗᵢ[ℝ] V) : Matrix κ ι ℝ :=
  fun k i => L (EuclideanSpace.single i 1) k

theorem coordinate_gram (L : E →ₗᵢ[ℝ] V) :
    (coordinateMatrix L)ᵀ * coordinateMatrix L = 1 := by
  ext i j
  have he : ∑ k, coordinateMatrix L k i * coordinateMatrix L k j =
      ⟪L (EuclideanSpace.single i 1), L (EuclideanSpace.single j 1)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [coordinateMatrix,dotProduct,Pi.star_apply,star_trivial]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [he,L.inner_map_map,EuclideanSpace.inner_single_right]
  by_cases hh : i = j
  · subst j; simp
  · rw [Matrix.one_apply_ne hh]
    simp [Ne.symm hh]

theorem coordinate_apply (L : E →ₗᵢ[ℝ] V) (x : E) :
    (coordinateMatrix L *ᵥ x.ofLp) = (L x).ofLp := by
  have h (x : E) : (∑ i, x i • EuclideanSpace.single i 1) = x := by
    ext k
    simp [WithLp.ofLp_sum,Finset.sum_apply,Pi.single_apply,mul_ite]
  ext k
  conv_rhs => rw [← h x]
  simp only [map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,coordinateMatrix,
    Matrix.mulVec,dotProduct,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The operator bound on the proper flattening of an actual Wick tensor
survives any common-seed Euclidean role isometry. -/
theorem proper_bound_lift (a r : ℕ) (L : E →ₗᵢ[ℝ] V) (c : J → ℝ) (u : J → E) (s : ℝ)
    (h : operatorBound a r (tensor (a+r) c u) s) :
    operatorBound a r (tensor (a+r) c (fun j => L (u j))) s := by
  have ht := flatten_preserved a r (coordinateMatrix L) (coordinate_gram L)
    c (fun j => (u j).ofLp) s h
  simpa only [coordinate_apply,WithLp.toLp_ofLp] using ht

#print axioms proper_bound_lift
end BKLMWickIsometryMatrix
