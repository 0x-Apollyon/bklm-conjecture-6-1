module

public import BKLMWickRoleLift
public import BKLMWickDirectionalGram

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickRoleCovariance
open BKLMWickRoleLift BKLMRolePolynomialPhase BKLMWickJetLeibniz BKLMWickJetIntegrability
variable {E A B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype A] [Fintype B]
local notation "W" => WithLp 2 (E × E)
local notation "γ" => stdGaussian W

/-- Exact common-seed covariance of two finite Wick realizations evaluated
at the actual role readouts. Distinct homogeneous degrees are orthogonal.
Within a grade, the coefficient is the tensor power of the genuine
two-role linear covariance, not an independent marginal substitution. -/
theorem role_covariance (p q : ℕ) (Q R : E ≃ₗᵢ[ℝ] E)
    (a : A → ℝ) (b : B → ℝ) (u : A → E) (v : B → E) :
    (∫ x : W, (∑ i, a i * direction p (u i) (roleMap Q x)) *
        (∑ j, b j * direction q (v j) (roleMap R x)) ∂γ) =
      ∑ i, ∑ j, a i*b j *
        (if p=q then (p.factorial : ℝ) *
          ((⟪u i,v j⟫+⟪Q.symm (u i),R.symm (v j)⟫)/2)^p else 0) := by
  simp_rw [← direction_role Q, ← direction_role R]
  let U := fun i => roleLift Q (u i)
  let V := fun j => roleLift R (v j)
  have hi (i : A) (j : B) : Integrable
      (fun x : W => direction p (U i) x * direction q (V j) x) γ := by
    have hm (r : ℕ) (y : W) : MemLp (direction r y) 2 γ :=
      (directional_memLp_four y r (-‖y‖^2/2)).mono_exponent (by norm_num)
    exact (hm p (U i)).integrable_mul (hm q (V j))
  have hs (x : W) :
      (∑ i, a i * direction p (U i) x) * (∑ j, b j * direction q (V j) x) =
      ∑ i, ∑ j, (a i*b j) * (direction p (U i) x * direction q (V j) x) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  change (∫ x : W, (∑ i, a i * direction p (U i) x) * (∑ j, b j * direction q (V j) x) ∂γ) = _
  simp_rw [hs]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hi i j).const_mul _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hi i j).const_mul _)]
  simp_rw [integral_const_mul,BKLMWickDirectionalGram.integral_pair]
  change (∑ j, a i*b j * (if p=q then (p.factorial : ℝ) *
      ⟪liftPlain Q (u i),liftPlain R (v j)⟫^p else 0)) = _
  simp_rw [inner_lifts]

#print axioms role_covariance
end BKLMWickRoleCovariance
