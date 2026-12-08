module

public import BKLMActualRoleBlocks

@[expose] public section


open scoped RealInnerProductSpace
noncomputable section
namespace BKLMGradeOnePlane
open BKLMActualGramModel BKLMSequenceGramCore BKLMActualTensorRead BKLMActualOrbitRotation
open BKLMActualRoleBlocks BKLMWickGaugedRoleCovariance
open BKLMOrbitCountable BKLMOrbitOptionalProjection BKLMOrbitInnovation BKLMOrbitPacket
open BKLMWickPureTensor BKLMSymmetricSplitWitness

section Fiber
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ (Fin 1 → ι)

theorem one_orbit_sum (T : V ≃ₗᵢ[ℝ] V) (hS : ∀ x, x + T.symm x + T x = 0)
    (A : H) (hs : Sym A.ofLp) :
    A + act T.toLinearIsometry 1 A + act T.symm.toLinearIsometry 1 A = 0 := by
  obtain ⟨s,c,hc⟩ := BKLMWickTensorRealization.exists_tensor 1 A.ofLp hs
  have he : (WithLp.toLp 2 (tensor 1 c (fun j : s => WithLp.toLp 2 j.val)) : H) = A := by
    rw [hc, WithLp.toLp_ofLp]
  rw [← he, act_tensor, act_tensor]
  apply WithLp.ofLp_injective
  funext w
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply,
    tensor, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  have hh := congrArg (fun x : V => x (w 0)) (hS (WithLp.toLp 2 j.val))
  simp only [PiLp.add_apply, PiLp.zero_apply] at hh
  simp only [power, Fin.prod_univ_one]
  let y : V := WithLp.toLp 2 j.val
  change c j * y (w 0) + c j * (T y) (w 0) + c j * (T.symm y) (w 0) = 0
  linear_combination c j * hh

end Fiber

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i : ℕ, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
local notation "R" => rotate U (fullRotation T)

theorem one_fixed_zero (h2 : ∀ i (x : EuclideanSpace ℝ (ω i)), T i (T i x) = (T i).symm x)
    (hS : ∀ i (x : EuclideanSpace ℝ (ω i)), x + (T i).symm x + T i x = 0)
    (x : Model U ω 1) : fixed R x = 0 := by
  unfold fixed
  rw [← role_rotate_two U T h2]
  have he : x + R x + rotate U (fun i => (rotation (T i) 2).toLinearIsometry) x = 0 := by
    apply Subtype.ext
    funext i
    exact one_orbit_sum (T i) (hS i) _ ((rep U x).property.2 i)
  rw [he, smul_zero]

theorem grade_one_no_fixed_slot
    (h2 : ∀ i (x : EuclideanSpace ℝ (ω i)), T i (T i x) = (T i).symm x)
    (hS : ∀ i (x : EuclideanSpace ℝ (ω i)), x + (T i).symm x + T i x = 0)
    (a : ℕ → Model U ω 1) (n : ℕ) : blocks R a n 0 = 0 := by
  rw [blocks_eq]
  change first (fixed R _) = 0
  rw [one_fixed_zero U T h2 hS]
  simp [first]

#print axioms grade_one_no_fixed_slot
end BKLMGradeOnePlane
