module

public import BKLMActualOrbitCovariance

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMActualRoleBlocks
open BKLMActualGramModel BKLMSequenceGramCore BKLMActualTensorRead BKLMActualOrbitRotation
open BKLMWickGaugedRoleCovariance BKLMActualOrbitCovariance BKLMRolePolynomialPhase
open BKLMOrbitCountable BKLMOrbitOptionalProjection
open BKLMWickPureTensor BKLMSymmetricSplitWitness

section Finite
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "H" => fun n => EuclideanSpace ℝ (Fin n → ι)

theorem act_identity (k : ℕ) (A : H k) (hA : Sym A.ofLp) :
    act (LinearIsometryEquiv.refl ℝ V).toLinearIsometry k A = A := by
  obtain ⟨s,c,hc⟩ := BKLMWickTensorRealization.exists_tensor k A.ofLp hA
  have h : (WithLp.toLp 2 (tensor k c fun j : s => WithLp.toLp 2 j.val) : H k) = A := by
    rw [hc, WithLp.toLp_ofLp]
  rw [← h, act_tensor]
  rfl

theorem act_composition (k : ℕ) (A : H k) (hA : Sym A.ofLp)
    (F G K : V →ₗᵢ[ℝ] V) (h : ∀ u, F (G u) = K u) :
    act F k (act G k A) = act K k A := by
  obtain ⟨s,c,hc⟩ := BKLMWickTensorRealization.exists_tensor k A.ofLp hA
  have he : (WithLp.toLp 2 (tensor k c fun j : s => WithLp.toLp 2 j.val) : H k) = A := by
    rw [hc, WithLp.toLp_ofLp]
  simp only [← he, act_tensor, h]

end Finite

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ) {k : ℕ}
variable (T : ∀ i : ℕ, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
def fullRotation (T : ∀ i : ℕ, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i)) :
    ∀ i : ℕ, EuclideanSpace ℝ (ω i) →ₗᵢ[ℝ] EuclideanSpace ℝ (ω i) :=
  fun i => (T i).toLinearIsometry

local notation "R" => rotate U (fullRotation T)

def roleTurn : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![fun s t => if s=t then 1 else 0, turn, fun s t => ∑ m, turn s m * turn m t]

theorem role_rotate_zero (x : Model U ω k) :
    rotate U (fun i => (rotation (T i) 0).toLinearIsometry) x = x := by
  apply Subtype.ext
  funext i
  exact act_identity k _ ((rep U x).property.2 i)

theorem role_rotate_two (h2 : ∀ i (x : EuclideanSpace ℝ (ω i)), T i (T i x) = (T i).symm x)
    (x : Model U ω k) :
    rotate U (fun i => (rotation (T i) 2).toLinearIsometry) x = R (R x) := by
  apply Subtype.ext
  funext i
  exact (act_composition k _ ((rep U x).property.2 i) (T i).toLinearIsometry
    (T i).toLinearIsometry (T i).symm.toLinearIsometry (h2 i)).symm

theorem role_block_turn (h2 : ∀ i (x : EuclideanSpace ℝ (ω i)), T i (T i x) = (T i).symm x)
    (a : ℕ → Model U ω k) (n : ℕ) (r s : Fin 3) :
    rotate U (fun i => (rotation (T i) r).toLinearIsometry) (blocks R a n s) =
      ∑ t, roleTurn r s t • blocks R a n t := by
  have h3 (x : Model U ω k) : R (R (R x)) = x :=
    rotate_cube U (fullRotation T) (fun i y =>
      (congrArg (T i) (h2 i y)).trans ((T i).apply_symm_apply y)) x
  fin_cases r
  · change rotate U (fun i => (rotation (T i) 0).toLinearIsometry) (blocks R a n s) = _
    rw [role_rotate_zero U T]
    simp [roleTurn]
  · exact blocks_turn R a h3 n s
  · change rotate U (fun i => (rotation (T i) 2).toLinearIsometry) (blocks R a n s) = _
    rw [role_rotate_two U T h2]
    exact blocks_turn₂ R a h3 n s

theorem different_blocks (h2 : ∀ i (x : EuclideanSpace ℝ (ω i)), T i (T i x) = (T i).symm x)
    (a : ℕ → Model U ω k) {n m : ℕ} (hn : n ≠ m) (r l s t : Fin 3) :
    ⟪rotate U (fun i => (rotation (T i) r).toLinearIsometry) (blocks R a n s),
      rotate U (fun i => (rotation (T i) l).toLinearIsometry) (blocks R a m t)⟫ = 0 := by
  have h3 (x : Model U ω k) : R (R (R x)) = x :=
    rotate_cube U (fullRotation T) (fun i y =>
      (congrArg (T i) (h2 i y)).trans ((T i).apply_symm_apply y)) x
  have hp := prefix_optional R a h3 (rotate_gram U _ (k := k)) (max n m + 1)
  let n' : Fin (max n m+1) := ⟨n, lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _)⟩
  let m' : Fin (max n m+1) := ⟨m, lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _)⟩
  have hz (a₁ a₂ : Fin 3) : ⟪blocks R a n a₁, blocks R a m a₂⟫ = 0 :=
    hp.1 (n',a₁) (m',a₂) (fun h => hn (congrArg (fun z => z.1.val) h))
  rw [role_block_turn U T h2, role_block_turn U T h2]
  simp [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hz]

/-- The complete 3-by-3 role covariance inside one fixed-grade packet
is an explicit small matrix times its active diagonal Gram form. -/
theorem same_block_gram (h2 : ∀ i (x : EuclideanSpace ℝ (ω i)), T i (T i x) = (T i).symm x)
    (a : ℕ → Model U ω k) (n : ℕ) (r l s t : Fin 3) :
    ⟪rotate U (fun i => (rotation (T i) r).toLinearIsometry) (blocks R a n s),
      rotate U (fun i => (rotation (T i) l).toLinearIsometry) (blocks R a n t)⟫ =
      ∑ j, (roleTurn r s j * roleTurn l t j) * ⟪blocks R a n j, blocks R a n j⟫ := by
  have h3 (x : Model U ω k) : R (R (R x)) = x :=
    rotate_cube U (fullRotation T) (fun i y =>
      (congrArg (T i) (h2 i y)).trans ((T i).apply_symm_apply y)) x
  have ho : OptionalOrtho (blocks R a n) := by
    rw [blocks_eq]
    exact packet_ortho R h3 (rotate_gram U _) _
  rw [role_block_turn U T h2, role_block_turn U T h2]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · ring
  · intro l _ hne
    rw [ho.1 _ _ hne, mul_zero, mul_zero]
  · simp

#print axioms role_block_turn
#print axioms different_blocks
#print axioms same_block_gram
end BKLMActualRoleBlocks
