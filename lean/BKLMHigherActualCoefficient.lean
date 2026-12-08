module

public import BKLMHigherActiveLaw
public import BKLMHigherCoefficient

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMHigherActualCoefficient
open BKLMHigherResidualPSD BKLMHigherCoefficient BKLMHigherActiveLaw
open BKLMActualRoleBlocks BKLMActualBlockLimits BKLMOrbitCountable
open BKLMActualOrbitCovariance BKLMActualGramModel BKLMSequenceGramCore

variable {ω : ℕ → Type*} [∀ u, Fintype (ω u)] [∀ u, DecidableEq (ω u)]
variable (U : Ultrafilter ℕ) {k : ℕ}
variable (T : ∀ u : ℕ, EuclideanSpace ℝ (ω u) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω u))
variable (h3 : ∀ u x, (T u).symm ((T u).symm x) = T u x)
local notation "R" => rotate U (fullRotation T)
variable (a : ℕ → Model U ω k)

def rawCoefficient (n : ℕ) (i : I) (s : Seed) : ℝ :=
  Real.sqrt (k.factorial : ℝ) * actualMask U T a n i.2 * coefficient k i s

include h3 in
theorem raw_pair (hk : 2 ≤ k) (n : ℕ) (i j : I) :
    (∑ s : Seed, rawCoefficient U T a n i s * rawCoefficient U T a n j s) =
      (k.factorial : ℝ) * rho i.1 j.1 ^ k *
        ∑ t, (roleTurn i.1 i.2 t * roleTurn j.1 j.2 t) *
          ⟪blocks R a n t, blocks R a n t⟫ := by
  have h2 := square_to_symm T h3
  have hR (x : Model U ω k) : R (R (R x)) = x :=
    rotate_cube U (fullRotation T) (fun u y =>
      (congrArg (T u) (h2 u y)).trans ((T u).apply_symm_apply y)) x
  change _ = (k.factorial : ℝ) * rho i.1 j.1 ^ k *
    ∑ t, (roleTurn i.1 i.2 t * roleTurn j.1 j.2 t) * actualMask U T a n t
  have he :
      (∑ t, (roleTurn i.1 i.2 t * roleTurn j.1 j.2 t) * actualMask U T a n t) =
        (actualMask U T a n i.2 * actualMask U T a n j.2) *
          ∑ t, roleTurn i.1 i.2 t * roleTurn j.1 j.2 t := by
    unfold actualMask
    simp only [blocks_eq]
    exact packet_attachment R hR (rotate_gram U _) _ i j
  have hn : 0 ≤ (k.factorial : ℝ) := by positivity
  rw [he]
  simp only [rawCoefficient]
  calc
    _ = ((Real.sqrt (k.factorial : ℝ))^2 *
        (actualMask U T a n i.2 * actualMask U T a n j.2)) *
        ∑ s : Seed, coefficient k i s * coefficient k j s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by rw [coefficient_pair k hk, target, Real.sq_sqrt hn]; ring

#print axioms raw_pair
end BKLMHigherActualCoefficient
