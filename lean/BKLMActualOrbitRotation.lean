module

public import BKLMSequenceGramCore
public import BKLMWickIsometryMatrix
public import BKLMPrimitiveProbeInputs

@[expose] public section


open Matrix Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMActualOrbitRotation
open BKLMActualTensorRead BKLMSequenceGramCore BKLMWickIsometryMatrix
open BKLMTensorPowerIsometry BKLMWickPureTensor BKLMSymmetricSplitWitness
open BKLMActualSplitSpan BKLMPrimitiveProbeInputs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "H" => fun n => EuclideanSpace ℝ (Fin n → ι)

def actLin (Q : V →ₗᵢ[ℝ] V) (n : ℕ) : H n →ₗ[ℝ] H n where
  toFun a := WithLp.toLp 2 (tensorMatrix n (coordinateMatrix Q) *ᵥ a.ofLp)
  map_add' a b := by rw [WithLp.ofLp_add, Matrix.mulVec_add]; rfl
  map_smul' c a := by rw [WithLp.ofLp_smul, Matrix.mulVec_smul]; rfl

def act (Q : V →ₗᵢ[ℝ] V) (n : ℕ) : H n →ₗᵢ[ℝ] H n where
  toLinearMap := actLin Q n
  norm_map' a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have h := BKLMFlatteningIsometricTransport.dot_isometry _
      (isometry n (coordinateMatrix Q) (coordinate_gram Q)) a.ofLp
    change (∑ x, ((tensorMatrix n (coordinateMatrix Q) *ᵥ a.ofLp) x)^2) =
      ∑ x, (a.ofLp x)^2
    simpa only [dotProduct, ← pow_two] using h

theorem act_power (Q : V →ₗᵢ[ℝ] V) (n : ℕ) (x : V) :
    act Q n (WithLp.toLp 2 (power n x)) = WithLp.toLp 2 (power n (Q x)) := by
  apply WithLp.ofLp_injective
  change tensorMatrix n (coordinateMatrix Q) *ᵥ power n x = power n (Q x)
  funext w
  rw [show power n x = (fun y => ∏ i, x.ofLp (y i)) from rfl, apply_pure, coordinate_apply]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem tensor_as_sum {n : ℕ} {J : Type*} [Fintype J] (c : J → ℝ) (u : J → V) :
    WithLp.toLp 2 (tensor n c u) =
      ∑ j, c j • (WithLp.toLp 2 (power n (u j)) : H n) := by
  apply WithLp.ofLp_injective
  funext w
  simp [tensor, Finset.sum_apply, smul_eq_mul]

theorem act_tensor {n : ℕ} {J : Type*} [Fintype J] (Q : V →ₗᵢ[ℝ] V) (c : J → ℝ) (u : J → V) :
    act Q n (WithLp.toLp 2 (tensor n c u)) =
      WithLp.toLp 2 (tensor n c (fun j => Q (u j))) := by
  simp only [tensor_as_sum, map_sum, map_smul, act_power]

theorem act_sym (Q : V →ₗᵢ[ℝ] V) (n : ℕ) (a : H n) (ha : Sym a.ofLp) :
    Sym (act Q n a).ofLp := by
  obtain ⟨s,c,hc⟩ := BKLMWickTensorRealization.exists_tensor n a.ofLp ha
  have he : WithLp.toLp 2 (tensor n c (fun j : s => WithLp.toLp 2 j.val)) = a := by
    rw [hc, WithLp.toLp_ofLp]
  rw [← he, act_tensor]
  intro w σ
  simp only [tensor]
  congr 1
  funext j
  congr 1
  exact Fintype.prod_equiv σ _ _ (fun _ => rfl)

theorem act_cube (Q : V →ₗᵢ[ℝ] V) (n : ℕ) (a : H n) (ha : Sym a.ofLp)
    (h3 : ∀ x, Q (Q (Q x)) = x) : act Q n (act Q n (act Q n a)) = a := by
  obtain ⟨s,c,hc⟩ := BKLMWickTensorRealization.exists_tensor n a.ofLp ha
  have he : WithLp.toLp 2 (tensor n c (fun j : s => WithLp.toLp 2 j.val)) = a := by
    rw [hc, WithLp.toLp_ofLp]
  rw [← he]
  simp only [act_tensor, h3]

theorem act_operator (Q : V →ₗᵢ[ℝ] V) (m r : ℕ) (a : H (m+r)) (ha : Sym a.ofLp) {ε : ℝ}
    (hf : BKLMGradientProperFlattening.operatorBound m r a.ofLp ε) :
    BKLMGradientProperFlattening.operatorBound m r (act Q (m+r) a).ofLp ε := by
  obtain ⟨s,c,hc⟩ := BKLMWickTensorRealization.exists_tensor (m+r) a.ofLp ha
  have he : WithLp.toLp 2 (tensor (m+r) c (fun j : s => WithLp.toLp 2 j.val)) = a := by
    rw [hc, WithLp.toLp_ofLp]
  rw [← he, act_tensor]
  exact proper_bound_lift m r Q c (fun j : s => WithLp.toLp 2 j.val) ε (by rwa [hc])

theorem act_cast (Q : V →ₗᵢ[ℝ] V) {n m : ℕ} (e : n = m) (a : H n) :
    castH (ι := fun _ : Unit => ι) (i := ()) e (act Q n a) =
      act Q m (castH (ι := fun _ : Unit => ι) (i := ()) e a) := by
  cases e
  rfl

theorem act_flat {n : ℕ} (Q : V →ₗᵢ[ℝ] V) (a : H n) (ha : Sym a.ofLp)
    {ε : ℝ} (hf : FlatGood (ι := fun _ : Unit => ι) (i := ()) n a ε) :
    FlatGood (ι := fun _ : Unit => ι) (i := ()) n (act Q n a) ε := by
  intro j hj hr
  rw [act_cast]
  exact act_operator Q _ _ _
    (castH_sym (ι := fun _ : Unit => ι) (i := ()) _ _ ha) (hf j hj hr)

#print axioms act
#print axioms act_sym
#print axioms act_cube
#print axioms act_flat
end BKLMActualOrbitRotation
