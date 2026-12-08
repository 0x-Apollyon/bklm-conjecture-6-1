module

public import BKLMActualPrimitiveMarginals

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMActualBlockLimits
open BKLMActualOrbitCovariance BKLMActualRoleBlocks BKLMWickGaugedRoleCovariance
open BKLMActualGramModel BKLMSequenceGramCore BKLMRolePolynomialPhase
open BKLMOrbitCountable
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ) {k : ℕ}
variable (T : ∀ i : ℕ, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
variable (h3 : ∀ i x, (T i).symm ((T i).symm x) = T i x)
variable (hS : ∀ i x, x + (T i).symm x + T i x = 0)
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "W" => fun i => WithLp 2 (V i × V i)
local notation "R" => rotate U (fullRotation T)

omit [∀ i, DecidableEq (ω i)] in
include h3 in
theorem square_to_symm (i : ℕ) (x : V i) : T i (T i x) = (T i).symm x := by
  have h := h3 i (T i x)
  rw [(T i).symm_apply_apply] at h
  exact h.symm

def blockObservation (a : ℕ → Model U ω k) (n : ℕ) (s r : Fin 3)
    (i : ℕ) (x : W i) : ℝ :=
  (Real.sqrt (k.factorial : ℝ))⁻¹ *
    (concrete (rep U (blocks R a n s)) i).eval (roleMap (rotation (T i) r) x)

open BKLMOrbitOptionalProjection in
include h3 hS in
theorem normalized_block_covariance (a : ℕ → Model U ω k)
    (n m : ℕ) (s t r l : Fin 3) :
    Tendsto (fun i => ∫ x : W i, blockObservation U T a n s r i x *
      blockObservation U T a m t l i x ∂stdGaussian (W i)) (U : Filter ℕ)
      (𝓝 (if n=m then rho r l ^ k *
        ∑ j, (roleTurn r s j * roleTurn l t j) * ⟪blocks R a n j, blocks R a n j⟫ else 0)) := by
  let h2 := square_to_symm T h3
  let f := Real.sqrt (k.factorial : ℝ)
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hf : 0 < f := Real.sqrt_pos.2 hk
  have hs : f*f = (k.factorial : ℝ) := by rw [← pow_two, Real.sq_sqrt hk.le]
  have H := model_covariance U T h3 hS r l (blocks R a n s) (blocks R a m t)
  have hL := H.const_mul (f⁻¹ * f⁻¹)
  have eq (i : ℕ) : (∫ x : W i, blockObservation U T a n s r i x *
      blockObservation U T a m t l i x ∂stdGaussian (W i)) =
      (f⁻¹ * f⁻¹) * ∫ x : W i,
        (concrete (rep U (blocks R a n s)) i).eval (roleMap (rotation (T i) r) x) *
        (concrete (rep U (blocks R a m t)) i).eval (roleMap (rotation (T i) l) x)
        ∂stdGaussian (W i) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    change (f⁻¹ * _) * (f⁻¹ * _) = _
    ring
  simp_rw [eq]
  have hc : f⁻¹ * f⁻¹ * (k.factorial : ℝ) = 1 := by
    rw [← hs]
    field_simp
  rw [← mul_assoc, ← mul_assoc, hc, one_mul] at hL
  by_cases hn : n = m
  · subst m
    rw [if_pos rfl]
    rwa [same_block_gram U T h2] at hL
  · rw [if_neg hn]
    rwa [different_blocks U T h2 a hn r l s t, mul_zero] at hL

#print axioms normalized_block_covariance
end BKLMActualBlockLimits
