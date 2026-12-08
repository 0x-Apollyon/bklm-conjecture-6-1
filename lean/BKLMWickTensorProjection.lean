module

public import BKLMWickContractionLinearity
public import BKLMWickTensorRealization

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace BKLMWickTensorProjection
open BKLMWickJetLeibniz BKLMWickJetIntegrability BKLMWickDirectionalGradient
open BKLMWickPureTensor BKLMWickPureContraction BKLMWickContractionLinearity

variable {ι J K L : Type*} [Fintype ι] [Fintype J] [Fintype K] [Fintype L]
local notation "V" => EuclideanSpace ℝ ι

def wickGradient (n : ℕ) (c : J → ℝ) (u : J → V) (x : V) : V :=
  ∑ j, c j • gradient n (u j) x

theorem wick_gradient_correct (n : ℕ) (c : J → ℝ) (u : J → V) (x y : V) :
    HasDerivAt (fun t : ℝ => wick (n+1) c u (x+t • y)) ⟪wickGradient n c u x,y⟫ 0 := by
  simp only [wick,wickGradient, sum_inner, real_inner_smul_left]
  exact HasDerivAt.fun_sum fun j _ => (gradient_rep n (u j) x y).const_mul (c j)

theorem integral_gradient_triple (p q m : ℕ) (c : J → ℝ) (d : K → ℝ) (e : L → ℝ)
    (u : J → V) (v : K → V) (w : L → V) :
    (∫ x, ⟪wickGradient p c u x,wickGradient q d v x⟫ * wick m e w x ∂stdGaussian V) =
      ∑ j, ∑ k, ∑ l, (c j*d k*e l) *
        (∫ x, ⟪gradient p (u j) x,gradient q (v k) x⟫ * direction m (w l) x
          ∂stdGaussian V) := by
  have hi (j : J) (k : K) (l : L) : Integrable
    (fun x => ⟪gradient p (u j) x,gradient q (v k) x⟫ * direction m (w l) x)
    (stdGaussian V) := by
    apply ((triple_integrable (u j) (v k) (w l) p q m
      (-‖u j‖^2/2) (-‖v k‖^2/2) (-‖w l‖^2/2)).const_mul
      (((p+1 : ℕ) : ℝ)*((q+1 : ℕ) : ℝ)*⟪u j,v k⟫)).congr
    exact ae_of_all _ fun x => by
      simp only [gradient, direction, real_inner_smul_left, real_inner_smul_right]
      ring
  have he (x : V) : ⟪wickGradient p c u x,wickGradient q d v x⟫ * wick m e w x =
      ∑ j, ∑ k, ∑ l, (c j*d k*e l) *
        (⟪gradient p (u j) x,gradient q (v k) x⟫ * direction m (w l) x) := by
    simp only [wick, wickGradient, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset J))]
    rw [Finset.sum_comm (s := (Finset.univ : Finset L)) (t := (Finset.univ : Finset J))]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm (s := (Finset.univ : Finset L)) (t := (Finset.univ : Finset K))]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => integrable_finsetSum _
    (fun l _ => (hi j k l).const_mul _)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => (hi j k l).const_mul _))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => (hi j k l).const_mul _)]
  simp_rw [integral_const_mul]

/-- The tensor contraction projection on an actual finite linear combination
of Wick powers, including all concrete symmetric tensors via exists_tensor. -/
theorem integral_gradient_contraction (i a b : ℕ) (c : J → ℝ) (d : K → ℝ) (e : L → ℝ)
    (u : J → V) (v : K → V) (w : L → V) :
    (∫ x, ⟪wickGradient (i+a) c u x,wickGradient (i+b) d v x⟫ *
      wick (a+b) e w x ∂stdGaussian V) =
    (((i+a+1).factorial : ℝ) * ((i+b+1).factorial : ℝ) * ((a+b).factorial : ℝ)) /
      ((i.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ)) *
      pairing (contraction (tensor (a+(i+1)) c u) (tensor (b+(i+1)) d v)) (tensor (a+b) e w) := by
  rw [integral_gradient_triple, pairing_tensor]
  simp_rw [gradient_projection_matches, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

#print axioms wick_gradient_correct
#print axioms integral_gradient_contraction
end BKLMWickTensorProjection
