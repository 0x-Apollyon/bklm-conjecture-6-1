module

public import BKLMWickLeading
public import BKLMWickTensorRealization

@[expose] public section


noncomputable section
namespace BKLMWickSymmetricWord
open BKLMWickPureTensor BKLMWickTensorRealization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "Word" => fun p => Fin p → ι

def permRight {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun q := p.trans q
  invFun q := p.symm.trans q
  left_inv q := by ext i; simp
  right_inv q := by ext i; simp

def symWord {n : ℕ} (w z : Word n) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ∑ p : Equiv.Perm (Fin n), if z = w ∘ p then (1 : ℝ) else 0

omit [Fintype ι] in
theorem symmetric {n : ℕ} (w z : Word n) (p : Equiv.Perm (Fin n)) :
    symWord w (z ∘ p) = symWord w z := by
  unfold symWord
  congr 1
  refine (Fintype.sum_equiv (permRight p) _ _ (fun q => ?_)).symm
  have hh : z = w ∘ q ↔ z ∘ p = w ∘ (permRight p q) := by
    constructor
    · rintro rfl
      rfl
    · intro h
      funext i
      have hz := congrFun h (p.symm i)
      change z (p (p.symm i)) = w (q (p (p.symm i))) at hz
      simpa only [p.apply_symm_apply, Function.comp_apply] using hz
  by_cases h : z = w ∘ q
  · rw [if_pos h, if_pos (hh.mp h)]
  · rw [if_neg h, if_neg (fun hz => h (hh.mpr hz))]

theorem leading_at {n : ℕ} (w : Word n) (x : V) :
    (∑ z : Word n, symWord w z * power n x z) = power n x w := by
  classical
  unfold symWord
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word n))) (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
  have he (p : Equiv.Perm (Fin n)) :
      (∑ z : Word n, (if z = w ∘ p then (1 : ℝ) else 0) * power n x z) = power n x w := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    unfold power
    exact Fintype.prod_equiv p _ _ (fun i => rfl)
  simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]

omit [DecidableEq ι] in
theorem exists_multiplicities_word (a : ι → ℕ) :
    ∃ w : Word (∑ i, a i), ∀ x : V, power (∑ i, a i) x w = ∏ i, x i ^ a i := by
  classical
  let e : Fin (∑ i, a i) ≃ (Σ i : ι, Fin (a i)) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun j => (e j).1, fun x => ?_⟩
  unfold power
  rw [Fintype.prod_equiv e _ (fun j => x j.1) (fun _ => rfl), Fintype.prod_sigma]
  simp

#print axioms symmetric
#print axioms leading_at
#print axioms exists_multiplicities_word
end BKLMWickSymmetricWord
