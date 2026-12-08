module

public import BKLMActualSplitWick

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace BKLMActualWickChildren
open BKLMActualTensorRead BKLMSymmetricSplitProjection BKLMWickPureTensor
open BKLMHermiteTensor BKLMHermiteGradeProjection BKLMWickGradeSurjective
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

theorem band_sum [DecidableEq ι] (s : Finset (ι → ℕ)) (C : (ι → ℕ) → ℝ) (D : ℕ)
    (hs : ∀ a ∈ s, degree a ≤ D) (x : ι → ℝ) :
    ∑ k : Fin (D+1), series (band s k) C x = series s C x := by
  unfold series
  simp only [band, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  let k₀ : Fin (D+1) := ⟨degree a, by have := hs a ha; omega⟩
  have hk (k : Fin (D+1)) : degree a = k.val ↔ k = k₀ := by
    constructor
    · intro h
      exact Fin.ext h.symm
    · rintro rfl
      rfl
  simp [hk]

theorem exists_eval_band [DecidableEq ι] (s : Finset (ι → ℕ)) (C : (ι → ℕ) → ℝ) (k : ℕ) :
    ∃ A : ST (ι := ι) k, ∀ᵐ x ∂γ, A.eval x = series (band s k) C x.ofLp := by
  obtain ⟨t,e,v,h⟩ := grade_realizable k _ (band_in_grade s C k)
  have hs : BKLMSymmetricSplitWitness.Sym (tensor k e v) := by
    intro w σ
    simp only [tensor]
    congr 1
    funext j
    congr 1
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  let A : ST (ι := ι) k := ⟨WithLp.toLp 2 (tensor k e v), hs⟩
  refine ⟨A, ?_⟩
  have hh := BKLMWickTensorRealization.wick_ae_eq_of_tensor_eq k A.coeff e A.basis v A.tensor_eq
  filter_upwards [hh] with x hx
  exact hx.trans (h x.ofLp)

def bandBound (p q _k : ℕ) : ℝ := ∑ i ∈ Finset.range (p+1),
  (BKLMWickProductBands.productFactor i (p-i) (q-i))^2

theorem bandBound_nonneg (p q k : ℕ) : 0 ≤ bandBound p q k := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The actual lower Wick tensors in a product have dimension-free squared
moments. The top tensor is the genuine symmetrized outer product. -/
theorem lower_children [DecidableEq ι] {p q : ℕ} (A : ST (ι := ι) p) (B : ST (ι := ι) q) :
    ∃ child : (k : Fin (p+q)) → ST (ι := ι) k,
      (∀ k, (∫ x, (child k).eval x ^ 2 ∂γ) ≤
        bandBound p q k * (‖A.val‖^2 * ‖B.val‖^2)) ∧
      ∀ᵐ x ∂γ, (ST.eval (⟨symOuter A.val.ofLp B.val.ofLp, symAverage_sym _⟩ : ST (p+q))) x =
        A.eval x * B.eval x - ∑ k : Fin (p+q), (child k).eval x := by
  obtain ⟨s,C,hs,hprod,hzero,hbound⟩ := BKLMWickProductBands.product_bands
     p q A.coeff B.coeff A.basis B.basis
  change ∀ x : V, series s C x.ofLp = A.eval x * B.eval x at hprod
  choose child hc using fun k : Fin (p+q) => exists_eval_band s C k
  refine ⟨child, ?_, ?_⟩
  · intro k
    have eq : (∫ x, (child k).eval x ^ 2 ∂γ) =
        ∫ x, (series (band s k) C x.ofLp)^2 ∂γ := by
      apply integral_congr_ae
      filter_upwards [hc k] with x hx
      rw [hx]
    rw [eq]
    by_cases hmatch : ∃ i a b : ℕ, p = i+a ∧ q = i+b ∧ k.val = a+b
    · obtain ⟨i,a,b,hp,hq,hk⟩ := hmatch
      have hh := hbound i a b hp hq
      have heA : ∑ z, (tensor p A.coeff A.basis z)^2 = ‖A.val‖^2 := by
        rw [A.tensor_eq, EuclideanSpace.real_norm_sq_eq]
      have heB : ∑ z, (tensor q B.coeff B.basis z)^2 = ‖B.val‖^2 := by
        rw [B.tensor_eq, EuclideanSpace.real_norm_sq_eq]
      rw [heA, heB, ← hk] at hh
      have hf : (1 : ℝ) ≤ (k.val.factorial : ℝ) := by
        have hg : 1 ≤ k.val.factorial := Nat.factorial_pos _
        exact_mod_cast hg
      have hI : 0 ≤ ∫ x : V, (series (band s k) C x.ofLp)^2 ∂γ :=
        integral_nonneg fun _ => sq_nonneg _
      have hcoef : (BKLMWickProductBands.productFactor i a b)^2 ≤ bandBound p q k := by
        have hi : i ∈ Finset.range (p+1) := by simp; omega
        have hpa : p-i = a := by omega
        have hqb : q-i = b := by omega
        unfold bandBound
        rw [← hpa, ← hqb]
        exact Finset.single_le_sum (f := fun j => (BKLMWickProductBands.productFactor j (p-j) (q-j))^2) (fun j _ => sq_nonneg _) hi
      exact (le_mul_of_one_le_left hI hf).trans (hh.trans
        (mul_le_mul_of_nonneg_right hcoef (by positivity)))
    · rw [hzero k hmatch]
      exact mul_nonneg (bandBound_nonneg _ _ _) (by positivity)
  · have hevery : ∀ᵐ x ∂γ, ∀ k : Fin (p+q), (child k).eval x = series (band s k) C x.ofLp :=
      eventually_all.2 hc
    filter_upwards [hevery, BKLMActualSplitWick.split_top_band A B s C hprod] with x hx ht
    have hsum := band_sum s C (p+q) hs x.ofLp
    rw [Fin.sum_univ_castSucc, hprod x] at hsum
    simp only [Fin.val_castSucc, Fin.val_last] at hsum
    simp_rw [hx]
    linarith

#print axioms lower_children
end BKLMActualWickChildren
