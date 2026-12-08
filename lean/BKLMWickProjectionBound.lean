module

public import BKLMWickTensorProjection

@[expose] public section


noncomputable section
namespace BKLMWickProjectionBound
open BKLMWickPureContraction BKLMWickContractionLinearity

variable {ι : Type*} [Fintype ι]
local notation "Word" => fun p => Fin p → ι

def appendEquiv (a b : ℕ) : (Word a × Word b) ≃ Word (a+b) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i => w (Fin.castAdd b i), fun i => w (Fin.natAdd a i))
  left_inv p := by ext <;> simp [Fin.append_left, Fin.append_right]
  right_inv w := Fin.append_castAdd_natAdd

theorem append_sum (a b : ℕ) (f : Word (a+b) → ℝ) :
    (∑ x : Word a, ∑ y : Word b, f (Fin.append x y)) = ∑ z, f z := by
  refine (Fintype.sum_prod_type (fun p : Word a × Word b => f (Fin.append p.1 p.2))).symm.trans ?_
  exact Fintype.sum_equiv (appendEquiv a b) _ _ fun _ => rfl

theorem pairing_sq {a b : ℕ} (F : Word a → Word b → ℝ) (C : Word (a+b) → ℝ) :
    pairing F C ^ 2 ≤ (∑ x : Word a, ∑ y : Word b, (F x y)^2) * ∑ z, (C z)^2 := by
  unfold pairing
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Word a × Word b))
    (fun p => F p.1 p.2) (fun p => C (Fin.append p.1 p.2))
  simp only [Fintype.sum_prod_type] at h
  rw [append_sum a b (fun z => (C z)^2)] at h
  exact h

/-- A proper flattening bound of the first input controls every projected
test tensor, independently of the number of Gaussian coordinates. -/
theorem pairing_sq_of_left {a b r : ℕ} (A : Word (a+r) → ℝ) (B : Word (b+r) → ℝ)
    (C : Word (a+b) → ℝ) (k : ℝ)
    (hA : ∀ u : Word r → ℝ,
      ∑ x : Word a, (∑ z : Word r, A (Fin.append x z)*u z)^2 ≤ k^2 * ∑ z, (u z)^2) :
    pairing (contraction A B) C ^ 2 ≤ (k^2 * ∑ w, (B w)^2) * ∑ w, (C w)^2 := by
  have h := BKLMFlattening.contraction_sq_le (fun x z => A (Fin.append x z))
    (fun z y => B (Fin.append y z)) k hA
  rw [← append_sum b r (fun z => (B z)^2)]
  apply (pairing_sq _ _).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.sum_comm]
  exact h

#print axioms pairing_sq
#print axioms pairing_sq_of_left
end BKLMWickProjectionBound
