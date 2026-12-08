module

public import BKLMCanonicalCountableRegroup

@[expose] public section


open MeasureTheory ProbabilityTheory
noncomputable section
namespace BKLMCanonicalSingleWick
open BKLMCanonicalCountableRegroup BKLMCanonicalCountableRecurrence
open BKLMCanonicalCountableGaussian BKLMCanonicalPaddedMarginal BKLMCanonicalObservationLaw
open BKLMActualGramModel BKLMCanonicalBlockArray BKLMCanonicalBlockBridge
open BKLMHigherActiveLaw BKLMHigherCoefficient

variable {H : Type} [MeasurableSpace H] [AddCommGroup H] (Sₚ : H →+ H)
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
variable (a : ∀ d : ℕ, ℕ → Model U ω (d+1))

def degreeAt (m : ℕ) : ℕ := (Nat.unpair m).1

def wickRead (d n : ℕ) (s : Fin 3) (z : ∀ m, D H m) : ℝ :=
  (Real.sqrt ((d+1).factorial : ℝ) * actualMask U T (a d) n s) *
    z (Nat.pair d n + 1) s

omit [AddCommGroup H] in
theorem measurable_wickRead (d n : ℕ) (s : Fin 3) :
    Measurable (wickRead (H := H) U T a d n s) := by
  unfold wickRead
  exact measurable_const.mul ((measurable_pi_apply s).comp (measurable_pi_apply _))

theorem coefficient_eq (j : Index) (e : Seed) :
    coeff U T a j e =
      (Real.sqrt ((j.grade+1).factorial : ℝ) * actualMask U T (a j.grade) j.block j.slot) *
        unifiedCoefficient j.grade (j.role,j.slot) e := by
  rcases j with ⟨d,n,s,r⟩
  cases d with
  | zero =>
    simp [coeff, BKLMGradeOneActualCoefficient.rawCoefficient, unifiedCoefficient]
  | succ d =>
    simp [coeff, BKLMHigherActualCoefficient.rawCoefficient, unifiedCoefficient]

omit [MeasurableSpace H] in
theorem wick_read_eq (p : (H × H) × (BKLMCanonicalObservationLaw.S → ℝ)) (j : Index) :
    (wickRead U T a j.grade j.block j.slot
      (BKLMHeadMartingale.roles (read Sₚ degreeAt) j.role (regroup p)) : ℂ) =
      latent U T a p.2 j := by
  unfold wickRead latent
  congr 1
  change _ * unmaskedRole (degreeAt (Nat.pair j.grade j.block)) j.role
    (grouped p.2 (Nat.pair j.grade j.block)) j.slot = _
  rw [show degreeAt (Nat.pair j.grade j.block) = j.grade by simp [degreeAt,Nat.unpair_pair]]
  simp only [unmaskedRole, grouped, Nat.unpair_pair, coefficient_eq, label, Finset.mul_sum, mul_assoc]

#print axioms wick_read_eq
end BKLMCanonicalSingleWick
