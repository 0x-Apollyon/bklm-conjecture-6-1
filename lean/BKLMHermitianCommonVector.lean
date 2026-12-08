module

public import BKLMHermitianRecurse

@[expose] public section


open Matrix
open scoped BigOperators

namespace BKLMHermitianCommonVector

open BKLMHermitianSplit BKLMHermitianRecurse

universe u v

section Auxiliary

variable {ι : Type u} {J : Type v} [Fintype ι] [DecidableEq ι] [Fintype J]

theorem vecSq_unitary (U : unitary (Matrix ι ι ℂ)) (v : ι → ℂ) :
    vecSq ((↑U : Matrix ι ι ℂ) *ᵥ v) = vecSq v := by
  rw [vecSq_eq_column, vecSq_eq_column, Matrix.replicateCol_mulVec]
  apply Complex.ofReal_injective
  rw [← trace_gram_eq, ← trace_gram_eq]
  congr 1
  have hUU : (↑U : Matrix ι ι ℂ)ᴴ * (↑U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (↑U : Matrix ι ι ℂ)ᴴ, hUU, Matrix.one_mul]

theorem residual_unitary (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ)
    (ξ : ℝ) (v : ι → ℂ) :
    BKLMHermitianRecurse.residual A ξ ((↑U : Matrix ι ι ℂ) *ᵥ v) =
      (↑U : Matrix ι ι ℂ) *ᵥ BKLMHermitianRecurse.residual (inBasis U A) ξ v := by
  have hUU : (↑U : Matrix ι ι ℂ) * (↑U : Matrix ι ι ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hAU : A * (↑U : Matrix ι ι ℂ) = (↑U : Matrix ι ι ℂ) * inBasis U A := by
    rw [inBasis_apply]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑U : Matrix ι ι ℂ), hUU, Matrix.one_mul]
  simp only [BKLMHermitianRecurse.residual, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAU]

theorem hermitian_inBasis (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) : (inBasis U A).IsHermitian := by
  change star (inBasis U A) = inBasis U A
  rw [← map_star]
  exact congrArg (inBasis U) hA.eq

omit [Fintype ι] [DecidableEq ι] in
theorem hermitian_principal (P : Finset ι) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (principal P A).IsHermitian := hA.submatrix Subtype.val

noncomputable def centerValue (A : Matrix ι ι ℂ) : ℝ := A.trace.re / Fintype.card ι

noncomputable def center (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A - (centerValue A : ℂ) • 1

theorem trace_im_zero (A : Matrix ι ι ℂ) (hA : A.IsHermitian) : A.trace.im = 0 := by
  have h := hA.trace_eq_sum_eigenvalues
  change A.trace = ∑ i, (hA.eigenvalues i : ℂ) at h
  rw [h, Complex.im_sum]
  simp

theorem center_trace_zero (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (hr : 0 < Fintype.card ι) :
    (center A).trace = 0 := by
  have hEq : (A.trace.re : ℂ) = A.trace := Complex.ext (by simp) (by simp [trace_im_zero A hA])
  unfold center
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  change A.trace - (centerValue A : ℂ) * (Fintype.card ι : ℂ) = 0
  rw [← hEq]
  unfold centerValue
  push_cast
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  simp

theorem center_hermitian (A : Matrix ι ι ℂ) (hA : A.IsHermitian) : (center A).IsHermitian := by
  apply hA.sub
  exact Matrix.isHermitian_one.smul (show IsSelfAdjoint (centerValue A : ℂ) by simp [IsSelfAdjoint])

theorem center_comm (A B : Matrix ι ι ℂ) :
    BKLMHermitianSplit.comm (center A) (center B) = BKLMHermitianSplit.comm A B := by
  have hc : (centerValue A : ℂ) * (centerValue B : ℂ) =
      (centerValue B : ℂ) * (centerValue A : ℂ) := mul_comm _ _
  simp only [center, BKLMHermitianSplit.comm, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, hc]
  abel

theorem center_residual (A : Matrix ι ι ℂ) (ξ : ℝ) (v : ι → ℂ) :
    BKLMHermitianRecurse.residual A (ξ + centerValue A) v = BKLMHermitianRecurse.residual (center A) ξ v := by
  simp only [center, BKLMHermitianRecurse.residual, Complex.ofReal_add, add_smul, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  abel

omit [DecidableEq ι] in
theorem matrix_eq_zero_of_trace_zero_rank_one (A : Matrix ι ι ℂ) (hA : A.trace = 0)
    (hr : Fintype.card ι ≤ 1) : A = 0 := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hr
  ext i j
  have hij : j = i := Subsingleton.elim _ _
  subst j
  have htrace : A.trace = A i i := by
    unfold Matrix.trace
    rw [Finset.sum_eq_single i]
    · rfl
    · intro j _ hji
      exact (hji (Subsingleton.elim _ _)).elim
    · simp
  exact htrace.symm.trans hA

theorem exists_residual_le_frob_family (A : J → Matrix ι ι ℂ) (hr : 0 < Fintype.card ι) :
    ∃ v : ι → ℂ, vecSq v = 1 ∧ ∑ j, vecSq (BKLMHermitianRecurse.residual (A j) 0 v) ≤ ∑ j, frobSq (A j) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hr
  let v : ι → ℂ := Pi.single i 1
  have hv : vecSq v = 1 := by
    simp [vecSq, v, Pi.single_apply, apply_ite]
  refine ⟨v, hv, Finset.sum_le_sum (fun j _ => ?_)⟩
  simpa only [BKLMHermitianRecurse.residual, Complex.ofReal_zero, zero_smul, sub_zero, hv, mul_one] using
    vecSq_mulVec_le_frob (A j) v

end Auxiliary

section Main

variable {J : Type v} [Fintype J]

def Main (r : ℕ) (J : Type v) [Fintype J] : Prop :=
  ∀ (K : Type u) [Fintype K] [DecidableEq K],
    Fintype.card K = r → 0 < r →
    ∀ (A : J → Matrix K K ℂ), (∀ j, (A j).IsHermitian) →
      ∀ (s : ℝ), 0 < s →
        (∑ j, ∑ k, frobSq (BKLMHermitianSplit.comm (A j) (A k))) ≤ s^2 →
        ∃ (v : K → ℂ) (ξ : J → ℝ), vecSq v = 1 ∧
          (∑ j, vecSq (BKLMHermitianRecurse.residual (A j) (ξ j) v)) ≤ 2*(r : ℝ)^6*s

theorem induction_main (r : ℕ) : Main.{u,v} r J := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro K inF inD hcard hr A hA s hs hBudget
    have hcardpos : 0 < Fintype.card K := hcard.symm ▸ hr
    let C := fun j => center (A j)
    have hC (j : J) : (C j).IsHermitian := center_hermitian _ (hA j)
    have hCzero (j : J) : (C j).trace = 0 := center_trace_zero _ (hA j) hcardpos
    have hCcomm : (∑ j, ∑ k, frobSq (BKLMHermitianSplit.comm (C j) (C k))) ≤ s^2 := by
      simp only [C, center_comm]
      exact hBudget
    have hfinish (v : K → ℂ) (ξ : J → ℝ) (hv : vecSq v = 1)
        (he : ∑ j, vecSq (BKLMHermitianRecurse.residual (C j) (ξ j) v) ≤ 2*(r : ℝ)^6*s) :
        ∃ (v : K → ℂ) (ξ : J → ℝ), vecSq v = 1 ∧
          (∑ j, vecSq (BKLMHermitianRecurse.residual (A j) (ξ j) v)) ≤ 2*(r : ℝ)^6*s := by
      refine ⟨v, fun j => ξ j + centerValue (A j), hv, ?_⟩
      simpa only [center_residual] using he
    by_cases hSmall : (∑ j, frobSq (C j)) ≤ 2*(r : ℝ)^6*s
    · obtain ⟨v, hv, he⟩ := exists_residual_le_frob_family C hcardpos
      exact hfinish v (fun _ => 0) hv (he.trans hSmall)
    have hr₂ : 2 ≤ r := by
      by_contra! h
      have hZ (j : J) : C j = 0 := matrix_eq_zero_of_trace_zero_rank_one (C j) (hCzero j) (by omega)
      apply hSmall
      simp only [hZ, frobSq, Matrix.zero_apply, Complex.normSq_zero, Finset.sum_const_zero]
      positivity
    have hLarge : 2*(Fintype.card K : ℝ)^6*s < ∑ j, frobSq (C j) := by
      rw [hcard]
      exact lt_of_not_ge hSmall
    obtain ⟨U,P,hP,hQ,hLeak⟩ := exists_low_leakage_split C hC hCzero s hs (by omega) hLarge hCcomm
    let B := fun j => inBasis U (C j)
    let D := fun j => principal P (B j)
    let L := ∑ j, offBlockSq P (B j)
    let t := (1+2/(r : ℝ))*s
    have hR : 0 < (r : ℝ) := by exact_mod_cast hr
    have ht : 0 < t := by unfold t; positivity
    have hL : 0 ≤ L := by
      unfold L
      simp_rw [← frobSq_crossing_eq]
      exact Finset.sum_nonneg (fun _ _ => frobSq_nonneg _)
    have hLbound : L ≤ s/(r : ℝ) := by simpa only [hcard] using hLeak
    have hB (j : J) : (B j).IsHermitian := hermitian_inBasis U _ (hC j)
    have hD (j : J) : (D j).IsHermitian := hermitian_principal P _ (hB j)
    have hBcomm : (∑ j, ∑ k, frobSq (BKLMHermitianSplit.comm (B j) (B k))) ≤ s^2 := by
      simpa only [B, comm_inBasis, frobSq_inBasis] using hCcomm
    have hDcomm : (∑ j, ∑ k, frobSq (BKLMHermitianSplit.comm (D j) (D k))) ≤ t^2 := by
      refine (compressed_comm_budget P B hB s hs.le hBcomm).trans ?_
      change (s+2*L)^2 ≤ t^2
      apply (sq_le_sq₀ (by positivity : 0 ≤ s+2*L) ht.le).2
      calc
        _ ≤ s + 2*(s/(r : ℝ)) := by linarith
        _ = t := by unfold t; ring
    have hPpos : 0 < Fintype.card P := by
      rw [Fintype.card_coe]
      exact Finset.card_pos.mpr hP
    have hPlt : Fintype.card P < r := by
      rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_subset_ne).mpr ⟨Finset.subset_univ _, ?_⟩
      obtain ⟨i, hi⟩ := hQ
      intro he
      exact (Finset.mem_compl.mp hi) (he ▸ Finset.mem_univ i)
    have hStep := ih (Fintype.card P) hPlt
    obtain ⟨w,ξ,hw,he⟩ := hStep P rfl hPpos D hD t ht hDcomm
    let w' := extendZero P w
    have hw' : vecSq w' = 1 := (vecSq_extendZero P w).trans hw
    have hPbound : (Fintype.card P : ℝ) ≤ (r : ℝ)-1 := by
      have hNat : Fintype.card P ≤ r-1 := by omega
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ r)]
      exact_mod_cast hNat
    have hErr : (∑ j, vecSq (BKLMHermitianRecurse.residual (B j) (ξ j) w')) ≤ 2*(r : ℝ)^6*s := calc
      _ ≤ (∑ j, vecSq (BKLMHermitianRecurse.residual (D j) (ξ j) w)) + L :=
        sum_residual_extendZero_le P B ξ w hw
      _ ≤ 2*(Fintype.card P : ℝ)^6*t + L := by linarith
      _ ≤ 2*((r : ℝ)-1)^6*t + s/(r : ℝ) := by
        gcongr
      _ = 2*((r : ℝ)-1)^6*(1+2/(r : ℝ))*s + s/(r : ℝ) := by unfold t; ring
      _ ≤ _ := BKLMHermitianAnchor.scalar_budget _ s (by exact_mod_cast hr₂) hs.le
    apply hfinish ((↑U : Matrix K K ℂ) *ᵥ w') ξ ((vecSq_unitary U w').trans hw')
    simpa only [residual_unitary, vecSq_unitary] using hErr

/-- Dimension-free approximate common eigenvector for an arbitrary finite family of
complex Hermitian matrices. The bound depends only on matrix rank and the squared
commutator budget, not on the number of matrices. -/
theorem exists_approx_common_eigenvector {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hr : 0 < Fintype.card ι) (A : J → Matrix ι ι ℂ) (hA : ∀ j, (A j).IsHermitian)
    (s : ℝ) (hs : 0 < s) (hBudget : (∑ j, ∑ k, frobSq (BKLMHermitianSplit.comm (A j) (A k))) ≤ s^2) :
    ∃ (v : ι → ℂ) (ξ : J → ℝ), vecSq v = 1 ∧
      (∑ j, vecSq (BKLMHermitianRecurse.residual (A j) (ξ j) v)) ≤ 2*(Fintype.card ι : ℝ)^6*s :=
  induction_main.{u,v} _ ι rfl hr A hA s hs hBudget

end Main

#print axioms vecSq_unitary
#print axioms residual_unitary
#print axioms center_trace_zero
#print axioms center_comm
#print axioms exists_approx_common_eigenvector

end BKLMHermitianCommonVector
