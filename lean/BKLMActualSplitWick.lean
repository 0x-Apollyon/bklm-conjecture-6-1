module

public import BKLMActualTensorRead
public import BKLMWickTopProduct

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMActualSplitWick
open BKLMActualTensorRead BKLMSymmetricSplitWitness BKLMSymmetricSplitProjection
open BKLMWickTensorRealization BKLMWickPureTensor BKLMWickPureContraction BKLMWickContractionLinearity
open BKLMHermiteTensor BKLMHermiteGradeProjection BKLMWickGradeSurjective
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "H" => fun k => EuclideanSpace ℝ (Fin k → ι)

theorem ext_of_power {k : ℕ} (A B : ST (ι := ι) k)
    (h : ∀ x : V, ⟪A.val, WithLp.toLp 2 (power k x)⟫ =
      ⟪B.val, WithLp.toLp 2 (power k x)⟫) : A = B := by
  let D := A.diff B
  have hz (x : V) : ⟪D.val, WithLp.toLp 2 (power k x)⟫ = 0 := by
    change ⟪A.val-B.val, WithLp.toLp 2 (power k x)⟫ = 0
    rw [inner_sub_left, h x, sub_self]
  have hD : D.val = ∑ j : D.support, D.coeff j • WithLp.toLp 2 (power k (D.basis j)) := by
    apply WithLp.ofLp_injective
    rw [← D.tensor_eq]
    ext w
    simp [tensor, Finset.sum_apply, smul_eq_mul]
  have hh : ⟪D.val,D.val⟫ = 0 := by
    conv_lhs => arg 3; rw [hD]
    simp [inner_sum, real_inner_smul_right, hz]
  have hzero : D.val = 0 := inner_self_eq_zero.mp hh
  exact Subtype.ext (sub_eq_zero.mp hzero)

theorem split_top_band [DecidableEq ι] {p q : ℕ} (A : ST (ι := ι) p) (B : ST (ι := ι) q)
    (s : Finset (ι → ℕ)) (C : (ι → ℕ) → ℝ)
    (hprod : ∀ x : V, series s C x.ofLp = A.eval x * B.eval x) :
    ∀ᵐ x ∂stdGaussian V, series (band s (p+q)) C x.ofLp =
      ST.eval (⟨symOuter A.val.ofLp B.val.ofLp, symAverage_sym _⟩ : ST (p+q)) x := by
  obtain ⟨t,e,w,hw⟩ := grade_realizable (p+q) _ (band_in_grade s C (p+q))
  let T : H (p+q) := WithLp.toLp 2 (tensor (p+q) e w)
  have hsym : Sym T.ofLp := by
    intro v σ
    simp only [T, tensor]
    congr 1
    funext j
    congr 1
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  let A' : ST (ι := ι) (p+q) := ⟨T, hsym⟩
  let B' : ST (ι := ι) (p+q) := ⟨symOuter A.val.ofLp B.val.ofLp, symAverage_sym _⟩
  have hband (x : V) : series (band s (p+q)) C x.ofLp = wick (p+q) e w x := (hw x.ofLp).symm
  have hab : A' = B' := by
    apply ext_of_power
    intro x
    have h := BKLMWickTopProduct.top_pairing p q A.coeff B.coeff e A.basis B.basis w s C hprod hband x
    change ⟪T, WithLp.toLp 2 (power (p+q) x)⟫ =
      ⟪symAverage (outer A.val.ofLp B.val.ofLp), WithLp.toLp 2 (power (p+q) x)⟫
    let P : H (p+q) := WithLp.toLp 2 (power (p+q) x)
    let Q := outer A.val.ofLp B.val.ofLp
    have hP : Sym P.ofLp := fun v σ => Fintype.prod_equiv σ _ _ (fun _ => rfl)
    have hQ : ⟪symAverage Q, P⟫ = ⟪Q, P⟫ := by
      calc
        _ = ⟪P, symAverage Q⟫ := real_inner_comm .. 
        _ = ⟪P, Q⟫ := symAverage_inner P Q hP
        _ = _ := real_inner_comm ..
    change ⟪T, P⟫ = ⟪symAverage Q,P⟫
    rw [hQ]
    dsimp [P, Q]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
    trans pairing (contraction (r := 0) (tensor (p+0) A.coeff A.basis)
      (tensor (q+0) B.coeff B.basis)) (power (p+q) x)
    · simpa only [T, mul_comm] using h
    · rw [pairing, ← BKLMWickProjectionBound.append_sum p q]
      have hnil {n} (v : Fin n → ι) (z : Fin 0 → ι) : Fin.append v z = v := by
        rw [Fin.append_right_nil _ _ rfl]
        rfl
      simp [contraction, outer_apply, A.tensor_eq, B.tensor_eq, mul_comm, hnil]
  have hT : tensor (p+q) e w = tensor (p+q) B'.coeff B'.basis := by
    rw [B'.tensor_eq, ← hab]
  filter_upwards [wick_ae_eq_of_tensor_eq (p+q) e B'.coeff w B'.basis hT] with x hx
  exact (hband x).trans hx

#print axioms ext_of_power
#print axioms split_top_band
end BKLMActualSplitWick
