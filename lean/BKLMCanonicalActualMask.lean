module

public import BKLMActualBlockLimits
public import BKLMOrbitActiveMask

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMCanonicalActualMask
open BKLMActualBlockLimits BKLMActualGramModel BKLMActualOrbitRotation
open BKLMActualRoleBlocks BKLMActualOrbitCovariance BKLMOrbitCountable
open BKLMOrbitOptionalProjection BKLMOrbitPacket BKLMOrbitActiveMask

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ) {k : ℕ}
variable (T : ∀ i : ℕ, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
variable (h3 : ∀ i x, (T i).symm ((T i).symm x) = T i x)
variable (hS : ∀ i x, x + (T i).symm x + T i x = 0)
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "W" => fun i => WithLp 2 (V i × V i)
local notation "R" => rotate U (fullRotation T)
variable (a : ℕ → Model U ω k)

def active (n : ℕ) (s : Fin 3) : Prop :=
  ⟪blocks R a n s, blocks R a n s⟫ = 1

include h3 in
theorem model_cube (v : Model U ω k) : R (R (R v)) = v :=
  rotate_cube U (fullRotation T) (fun i y =>
    (congrArg (T i) (square_to_symm T h3 i y)).trans ((T i).apply_symm_apply y)) v

include h3 in
theorem inactive_zero (n : ℕ) (s : Fin 3) (hs : ¬ active U T a n s) :
    blocks R a n s = 0 := by
  have ho : OptionalOrtho (blocks R a n) := by
    rw [blocks_eq R a n]
    exact packet_ortho R (model_cube U T h3) (rotate_gram U _) _
  exact (ho.2 s).resolve_right hs

include h3 in
theorem active_dot_actual (n : ℕ) (r l s t : Fin 3) (hs : active U T a n s) :
    (∑ j, (roleTurn r s j * roleTurn l t j) * ⟪blocks R a n j, blocks R a n j⟫) =
      ∑ j, roleTurn r s j * roleTurn l t j := by
  unfold active at hs
  rw [blocks_eq R a n] at hs ⊢
  exact active_dot R (model_cube U T h3) (rotate_gram U _) _ r l s t hs

include h3 hS in
theorem same_block_active_limit (n : ℕ) (r l s t : Fin 3) (hs : active U T a n s) :
    Tendsto (fun i => ∫ x : W i, blockObservation U T a n s r i x *
      blockObservation U T a n t l i x ∂stdGaussian (W i)) (U : Filter ℕ)
      (𝓝 (rho r l ^ k * ∑ j, roleTurn r s j * roleTurn l t j)) := by
  have h := normalized_block_covariance U T h3 hS a n n s t r l
  rw [if_pos rfl, active_dot_actual U T h3 a n r l s t hs] at h
  exact h

#print axioms inactive_zero
#print axioms same_block_active_limit
end BKLMCanonicalActualMask
