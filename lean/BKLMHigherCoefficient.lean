module

public import BKLMHigherResidualPSD

@[expose] public section


open Matrix
open scoped MatrixOrder
noncomputable section
namespace BKLMHigherCoefficient
open BKLMHigherResidualPSD

abbrev Seed := Fin 3 ⊕ I

/-- Both streams are standard Gaussians. The first, shared between roles, is
scaled to variance 1/12; the remaining standard coordinates drive the PSD
residual through its positive square root. -/
def coefficient (k : ℕ) : Matrix I Seed ℝ := fun i =>
  Sum.elim (fun s => if i.2 = s then Real.sqrt (1/12) else 0) (fun j => CFC.sqrt (resid k) i j)

theorem residual_sqrt_gram (k : ℕ) (hk : 2 ≤ k) :
    CFC.sqrt (resid k) * (CFC.sqrt (resid k))ᵀ = resid k := by
  have hpos := (CFC.sqrt_nonneg (resid k)).posSemidef
  have hHerm := hpos.isHermitian
  have hT : (CFC.sqrt (resid k))ᵀ = CFC.sqrt (resid k) := by
    change (CFC.sqrt (resid k)).conjTranspose = CFC.sqrt (resid k) at hHerm
    exact hHerm
  rw [hT, ← pow_two]
  exact CFC.sq_sqrt (resid k) (resid_PSD k hk).nonneg

theorem coefficient_gram (k : ℕ) (hk : 2 ≤ k) :
    coefficient k * (coefficient k)ᵀ = target k := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, coefficient,
    Sum.elim_inl, Sum.elim_inr]
  have hr : (∑ a, CFC.sqrt (resid k) i a * CFC.sqrt (resid k) j a) = resid k i j :=
    congrFun (congrFun (residual_sqrt_gram k hk) i) j
  rw [hr]
  have hc : (∑ a : Fin 3, (if i.2 = a then Real.sqrt (1/12) else 0) *
      (if j.2 = a then Real.sqrt (1/12) else 0)) = common i j := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_zero]
    rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/12)]
    simp [common]
  rw [hc]
  simp [resid]

theorem coefficient_pair (k : ℕ) (hk : 2 ≤ k) (i j : I) :
    (∑ a : Seed, coefficient k i a * coefficient k j a) = target k i j :=
  congrFun (congrFun (coefficient_gram k hk) i) j

#print axioms coefficient_gram
#print axioms coefficient_pair
end BKLMHigherCoefficient
