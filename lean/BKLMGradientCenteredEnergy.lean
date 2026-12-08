module

public import BKLMGradientBandEnergy
public import BKLMHermiteCenteredEnergy

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMGradientCenteredEnergy
open BKLMHermiteGradeProjection BKLMHermiteCenteredEnergy BKLMGradientBandEnergy
open BKLMWickTensorProjection BKLMWickProjectionEnergy BKLMWickPureTensor BKLMWickPureContraction
variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype K]
local notation "V" => EuclideanSpace ℝ ι
local notation "Word" => fun p => Fin p → ι

def boundConstant (p q : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (p+q+1), ∑ a ∈ Finset.range (p+q+1), ∑ b ∈ Finset.range (p+q+1),
    (gradeFactor i a b)^2

theorem boundConstant_nonneg (p q : ℕ) : 0 ≤ boundConstant p q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gradeFactor_le (i a b p q : ℕ) (hp : p=i+a) (hq : q=i+b) :
    (gradeFactor i a b)^2 ≤ boundConstant p q := by
  have hi : i ∈ Finset.range (p+q+1) := Finset.mem_range.mpr (by omega)
  have ha : a ∈ Finset.range (p+q+1) := Finset.mem_range.mpr (by omega)
  have hb : b ∈ Finset.range (p+q+1) := Finset.mem_range.mpr (by omega)
  apply le_trans (Finset.single_le_sum (fun k _ => sq_nonneg (gradeFactor i a k)) hb)
  apply le_trans (Finset.single_le_sum
    (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg (gradeFactor i j k)) ha)
  exact Finset.single_le_sum
    (fun l _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg (gradeFactor l j k)) hi

/-- A completely dimension-free centered-energy estimate on the actual
Gaussian gradient dot product. The hypothesis bounds only the contractions
that can contribute to a positive grade, not the full constant contraction. -/
theorem centered_gradient_energy (p q : ℕ)
    (c : J → ℝ) (d : K → ℝ) (u : J → V) (v : K → V) (M : ℝ) (hM : 0 ≤ M)
    (hM' : ∀ (i a b : ℕ), p=i+a → q=i+b → 0 < a+b →
      (∑ x : Word a, ∑ y : Word b,
        contraction (tensor (a+(i+1)) c u) (tensor (b+(i+1)) d v) x y ^ 2) ≤ M) :
    let g := fun x : V => ⟪wickGradient p c u x,wickGradient q d v x⟫
    (∫ x, (g x - (∫ y, g y ∂stdGaussian V))^2 ∂stdGaussian V) ≤
      ((p+q+1 : ℕ) : ℝ) * (boundConstant p q * M) := by
  obtain ⟨t,C,ht,hp,hzero,hband⟩ := gradient_bands p q c d u v
  dsimp only
  simp_rw [← hp]
  rw [centered_energy (p+q) t C ht]
  calc
    _ ≤ ∑ _k ∈ (Finset.range (p+q+1)).erase 0, boundConstant p q * M := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : ∃ i a b : ℕ, p=i+a ∧ q=i+b ∧ k=a+b
      · obtain ⟨i,a,b,hp,hq,rfl⟩ := h
        have hab : 0 < a+b := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
        have hE : 0 ≤ ∫ x : V, (series (band t (a+b)) C x.ofLp)^2 ∂stdGaussian V :=
          integral_nonneg fun _ => sq_nonneg _
        have hf : (1:ℝ) ≤ ((a+b).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (a+b)
        calc
          _ ≤ ((a+b).factorial : ℝ)*(∫ x : V, (series (band t (a+b)) C x.ofLp)^2 ∂stdGaussian V) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hf hE
          _ ≤ (gradeFactor i a b)^2*M := hband i a b hp hq M hM (hM' i a b hp hq hab)
          _ ≤ _ := mul_le_mul_of_nonneg_right (gradeFactor_le i a b p q hp hq) hM
      · rw [hzero k h]
        exact mul_nonneg (boundConstant_nonneg p q) hM
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (boundConstant_nonneg p q) hM)
      exact_mod_cast (Finset.card_le_card (Finset.erase_subset 0 (Finset.range (p+q+1)))).trans_eq
        (Finset.card_range _)

#print axioms centered_gradient_energy
end BKLMGradientCenteredEnergy
