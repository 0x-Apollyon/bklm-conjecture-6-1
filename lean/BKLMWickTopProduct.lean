module

public import BKLMHermiteBandPairing
public import BKLMWickProductBands

@[expose] public section


open MeasureTheory ProbabilityTheory
noncomputable section
namespace BKLMWickTopProduct
open BKLMHermiteBandPairing BKLMHermiteGradeProjection BKLMHermiteTensor
open BKLMWickHermiteGrade BKLMWickPureTensor BKLMWickPureContraction
open BKLMWickContractionLinearity BKLMWickProductProjection
variable {ι J K L : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype K] [Fintype L]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V
local notation "Word" => fun n => Fin n → ι

/-- The top band of an ordinary product is the symmetrized zero-contraction
tensor, characterized by its pairings with every pure power. The factorial
is the exact normalization for the unnormalized directional Wick convention. -/
theorem top_pairing (p q : ℕ) (c : J → ℝ) (d : K → ℝ) (e : L → ℝ)
    (u : J → V) (v : K → V) (w : L → V)
    (s : Finset (ι → ℕ)) (C : (ι → ℕ) → ℝ)
    (hprod : ∀ x : V, series s C x.ofLp = wick p c u x * wick q d v x)
    (hband : ∀ x : V, series (band s (p+q)) C x.ofLp = wick (p+q) e w x)
    (z : V) :
    (∑ k : Word (p+q), tensor (p+q) e w k * power (p+q) z k) =
      pairing (contraction (r := 0) (tensor (p+0) c u) (tensor (q+0) d v))
        (power (p+q) z) := by
  let f : (ι → ℝ) → ℝ := fun x => BKLMWickJetLeibniz.direction (p+q) z (WithLp.toLp 2 x)
  have hf := direction_in_grade (p+q) z
  have h := band_test_of_grade s C (p+q) f hf
  simp_rw [hprod,hband] at h
  let a : Unit → ℝ := fun _ => 1
  let b : Unit → V := fun _ => z
  have hW (x : V) : wick (p+q) a b x = f x.ofLp := by simp [wick,a,b,f]
  simp_rw [← hW] at h
  rw [wick_gram] at h
  have g := integral_product_contraction 0 p q c d a u v b
  simp only [zero_add, Nat.factorial_zero, Nat.cast_one, one_mul] at g
  have ht (k : Word (p+q)) : tensor (p+q) a b k = power (p+q) z k := by
    simp [tensor,a,b]
  have hfactor : ((p.factorial : ℝ) * (q.factorial : ℝ) * ((p+q).factorial : ℝ)) /
      ((p.factorial : ℝ) * (q.factorial : ℝ)) = ((p+q).factorial : ℝ) := by
    field_simp
  rw [hfactor] at g
  rw [g] at h
  apply (mul_left_cancel₀ (show ((p+q).factorial : ℝ) ≠ 0 by positivity))
  simpa only [ht, pairing] using h

#print axioms top_pairing
end BKLMWickTopProduct
