module

public import BKLMWickPureContraction

@[expose] public section


open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickContractionLinearity
open BKLMWickPureTensor BKLMWickPureContraction

variable {ι J K L : Type*} [Fintype ι] [Fintype J] [Fintype K] [Fintype L]
local notation "V" => EuclideanSpace ℝ ι
local notation "Word" => fun p => Fin p → ι

def pairing {a b : ℕ} (F : Word a → Word b → ℝ) (C : Word (a+b) → ℝ) : ℝ :=
  ∑ x : Word a, ∑ y : Word b, F x y * C (Fin.append x y)

theorem contraction_tensor (a b r : ℕ) (c : J → ℝ) (d : K → ℝ) (u : J → V) (v : K → V)
    (x : Word a) (y : Word b) :
    contraction (tensor (a+r) c u) (tensor (b+r) d v) x y =
      ∑ j, ∑ k, (c j * d k) * contraction (power (a+r) (u j)) (power (b+r) (v k)) x y := by
  unfold contraction tensor
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem pairing_tensor (a b r : ℕ) (c : J → ℝ) (d : K → ℝ) (e : L → ℝ)
    (u : J → V) (v : K → V) (w : L → V) :
    pairing (contraction (tensor (a+r) c u) (tensor (b+r) d v)) (tensor (a+b) e w) =
      ∑ j, ∑ k, ∑ l, (c j * d k * e l) *
        (⟪u j,v k⟫^r * ⟪u j,w l⟫^a * ⟪v k,w l⟫^b) := by
  have hp (j : J) (k : K) (l : L) := pairing_power a b r (u j) (v k) (w l)
  simp_rw [← hp, pairAgainst, pairing, contraction_tensor, tensor,
    Finset.sum_mul, Finset.mul_sum]
  -- Move the expansion indices past the finite output word indices.
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Word b))) (t := (Finset.univ : Finset J))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word a))) (t := (Finset.univ : Finset J))]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Word b))) (t := (Finset.univ : Finset K))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word a))) (t := (Finset.univ : Finset K))]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Word b))) (t := (Finset.univ : Finset L))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word a))) (t := (Finset.univ : Finset L))]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

#print axioms contraction_tensor
#print axioms pairing_tensor
end BKLMWickContractionLinearity
