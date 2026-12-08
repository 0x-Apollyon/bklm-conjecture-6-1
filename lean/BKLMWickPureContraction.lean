module

public import BKLMWickPureTensor
public import BKLMWickDirectionalGradient
public import BKLMFlattening
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace BKLMWickPureContraction
open BKLMWickPureTensor BKLMWickJetLeibniz BKLMWickDirectionalGradient

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "Word" => fun p => Fin p → ι

omit [Fintype ι] in
theorem power_append {a b : ℕ} (u : V) (x : Word a) (y : Word b) :
    power (a+b) u (Fin.append x y) = power a u x * power b u y := by
  unfold power
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

def contraction {a b r : ℕ} (A : Word (a+r) → ℝ) (B : Word (b+r) → ℝ)
    (x : Word a) (y : Word b) : ℝ :=
  ∑ z : Word r, A (Fin.append x z) * B (Fin.append y z)

def pairAgainst {a b : ℕ} (F : Word a → Word b → ℝ) (w : V) : ℝ :=
  ∑ x : Word a, ∑ y : Word b, F x y * power (a+b) w (Fin.append x y)

theorem contraction_power (a b r : ℕ) (u v : V) (x : Word a) (y : Word b) :
    contraction (r:=r) (power (a+r) u) (power (b+r) v) x y =
      power a u x * power b v y * ⟪u,v⟫^r := by
  unfold contraction
  rw [← power_gram]
  simp only [power_append, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem pairing_power (a b r : ℕ) (u v w : V) :
    pairAgainst (contraction (r:=r) (power (a+r) u) (power (b+r) v)) w =
      ⟪u,v⟫^r * ⟪u,w⟫^a * ⟪v,w⟫^b := by
  unfold pairAgainst
  simp only [contraction_power, power_append]
  rw [← power_gram a, ← power_gram b]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word b))) (t := (Finset.univ : Finset (Word a)))]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The pure-power gradient projection equals the actual flattening
contraction paired with the test tensor, with the exact factorial factor. -/
theorem gradient_contraction (i a b : ℕ) (u v w : V) :
    (∫ x, ⟪gradient (i+a) u x,gradient (i+b) v x⟫ *
        direction (a+b) w x ∂stdGaussian V) =
      (((i+a+1).factorial : ℝ) * ((i+b+1).factorial : ℝ) *
          ((a+b).factorial : ℝ)) /
        ((i.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ)) *
      pairAgainst (contraction (r:=i+1) (power (a+(i+1)) u) (power (b+(i+1)) v)) w := by
  rw [gradient_projection_matches, pairing_power]
  ring

#print axioms pairing_power
#print axioms gradient_contraction
end BKLMWickPureContraction
