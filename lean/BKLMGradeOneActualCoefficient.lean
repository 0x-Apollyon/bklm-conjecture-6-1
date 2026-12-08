module

public import BKLMHigherActualCoefficient
public import BKLMCanonicalGradeOneLaw

@[expose] public section


open Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMGradeOneActualCoefficient
open BKLMHigherResidualPSD BKLMHigherCoefficient BKLMHigherActiveLaw
open BKLMCanonicalGradeOne BKLMCanonicalGradeOneLaw BKLMCanonicalActualMask
open BKLMActualGramModel BKLMActualRoleBlocks BKLMActualOrbitCovariance BKLMOrbitCountable

/-- Embed the grade-one block in the same independent seed slots as the
higher grades. The left summand is the shared variance-1/12 stream. -/
def coefficientOne (i : I) : Seed → ℝ :=
  Sum.elim (fun u => coeff i.1 i.2 0 u)
    (fun p => if p.1 = 0 then 0 else coeff i.1 i.2 p.1 p.2)

theorem coefficientOne_base (i : I) (u : Fin 3) :
    coefficientOne i (.inl u) = if i.2 = u then Real.sqrt (1/12) else 0 := by
  simp [coefficientOne, coeff, delta, mul_ite]

theorem coefficientOne_gram (i j : I) :
    (∑ e : Seed, coefficientOne i e * coefficientOne j e) =
      BKLMCanonicalGaussianGram.gram coefficientMatrix i j := by
  rw [BKLMCanonicalGaussianGram.gram_entry, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [coefficientOne, Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_three (f := fun b : Fin 3 =>
    ∑ u : Fin 3, (if b=0 then 0 else coeff i.1 i.2 b u) *
      (if b=0 then 0 else coeff j.1 j.2 b u))]
  rw [Fin.sum_univ_three (f := fun b : Fin 3 =>
    ∑ u : Fin 3, coefficientMatrix i (b,u) * coefficientMatrix j (b,u))]
  simp [coefficientMatrix, add_assoc]

variable {ω : ℕ → Type*} [∀ u, Fintype (ω u)] [∀ u, DecidableEq (ω u)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ u : ℕ, EuclideanSpace ℝ (ω u) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω u))
variable (h3 : ∀ u x, (T u).symm ((T u).symm x) = T u x)
variable (hS : ∀ u x, x + (T u).symm x + T u x = 0)
local notation "R" => rotate U (fullRotation T)
variable (a : ℕ → Model U ω 1)

def rawCoefficient (n : ℕ) (i : I) (e : Seed) : ℝ :=
  actualMask U T a n i.2 * coefficientOne i e

include h3 hS in
theorem raw_pair (n : ℕ) (i j : I) :
    (∑ e : Seed, rawCoefficient U T a n i e * rawCoefficient U T a n j e) =
      rho i.1 j.1 *
        ∑ t, (roleTurn i.1 i.2 t * roleTurn j.1 j.2 t) *
          ⟪blocks R a n t, blocks R a n t⟫ := by
  have he :
      (∑ t, (roleTurn i.1 i.2 t * roleTurn j.1 j.2 t) * actualMask U T a n t) =
        (actualMask U T a n i.2 * actualMask U T a n j.2) *
          ∑ t, roleTurn i.1 i.2 t * roleTurn j.1 j.2 t := by
    unfold actualMask
    simp only [blocks_eq]
    exact packet_attachment R (model_cube U T h3) (rotate_gram U _) _ i j
  change _ = _ * (∑ t, _ * actualMask U T a n t)
  rw [he]
  unfold rawCoefficient
  have ef : (∑ e : Seed, actualMask U T a n i.2 * coefficientOne i e *
      (actualMask U T a n j.2 * coefficientOne j e)) =
      (actualMask U T a n i.2 * actualMask U T a n j.2) *
        ∑ e : Seed, coefficientOne i e * coefficientOne j e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [ef, coefficientOne_gram]
  by_cases hi : active U T a n i.2
  · by_cases hj : active U T a n j.2
    · rw [predicted_covariance _ _ _ _
        (active_slot_moving U T h3 hS a n i.2 hi)
        (active_slot_moving U T h3 hS a n j.2 hj)]
      ring
    · have hz : actualMask U T a n j.2 = 0 := by
        unfold actualMask
        rw [inactive_zero U T h3 a n j.2 hj, inner_zero_left]
      simp [hz]
  · have hz : actualMask U T a n i.2 = 0 := by
      unfold actualMask
      rw [inactive_zero U T h3 a n i.2 hi, inner_zero_left]
    simp [hz]

#print axioms raw_pair
#print axioms coefficientOne_gram
end BKLMGradeOneActualCoefficient
