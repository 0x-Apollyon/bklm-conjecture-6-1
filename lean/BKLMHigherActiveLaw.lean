module

public import BKLMHigherGaussianBlock
public import BKLMOrbitActiveMask

@[expose] public section


open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMHigherActiveLaw
open BKLMHigherResidualPSD BKLMHigherGaussianBlock BKLMActualRoleBlocks
open BKLMOrbitActiveMask BKLMOrbitCountable BKLMOrbitOptionalProjection BKLMOrbitPacket
open BKLMActualOrbitCovariance BKLMSequenceGramCore BKLMActualGramModel

/-- Masks only the observable. The latent common seed remains full support even
when an observed packet coordinate vanishes. -/
def applyMask (w : Fin 3 → ℝ) : E →L[ℝ] E :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := I)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : I => w i.2 • EuclideanSpace.proj i)

@[simp] theorem applyMask_apply (w : Fin 3 → ℝ) (x : E) (i : I) :
    applyMask w x i = w i.2 * x i := rfl

theorem masked_cov (k : ℕ) (hk : 2 ≤ k) (w : Fin 3 → ℝ) (i j : I) :
    cov[fun x ↦ x i, fun x ↦ x j;
      (((residLaw k).prod baseLaw).map addBase).map (applyMask w)] =
        (w i.2 * w j.2) * target k i j := by
  rw [higher_seed_law k hk, covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [applyMask_apply, covariance_const_mul_left, covariance_const_mul_right,
    covariance_eval_multivariateGaussian (target_PSD k hk)]
  ring

section Match
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (R : V →ₗ[ℝ] V) (h3 : ∀ v, R (R (R v)) = v)
variable (hI : ∀ v w, ⟪R v,R w⟫ = ⟪v,w⟫)

def packetMask (v : V) (s : Fin 3) : ℝ := ⟪packet R v s, packet R v s⟫

include h3 hI in
theorem packet_attachment (v : V) (i j : I) :
    (∑ l, (roleTurn i.1 i.2 l * roleTurn j.1 j.2 l) * packetMask R v l) =
      (packetMask R v i.2 * packetMask R v j.2) *
        ∑ l, roleTurn i.1 i.2 l * roleTurn j.1 j.2 l := by
  have ho := (packet_ortho R h3 hI v).2
  have he (r s l : Fin 3) (h : packet R v s = 0) :
      roleTurn r s l * packetMask R v l = 0 := by
    by_cases hsl : (s = 0 ↔ l = 0)
    · rcases ho l with hl | hl
      · simp [packetMask, hl]
      · by_cases h0 : s = 0
        · have hs' : l = s := (hsl.mp h0).trans h0.symm
          rw [hs',h,inner_zero_left] at hl
          exact (zero_ne_one hl).elim
        · have hl0 : l ≠ 0 := fun e => h0 (hsl.mpr e)
          have hf (i : Fin 3) (hi : i ≠ 0) : i = 1 ∨ i = 2 := by
            fin_cases i <;> simp_all
          rcases plane_slots_together R h3 hI v with hp | hp
          · rcases hf l hl0 with el | el
            · rw [el,hp.1,inner_zero_left] at hl
              exact (zero_ne_one hl).elim
            · rw [el,hp.2,inner_zero_left] at hl
              exact (zero_ne_one hl).elim
          · rcases hf s h0 with es | es
            · rw [← es,h,inner_zero_left] at hp
              exact (zero_ne_one hp.1).elim
            · rw [← es,h,inner_zero_left] at hp
              exact (zero_ne_one hp.2).elim
    · by_cases hs : s = 0
      · have hl : l ≠ 0 := fun hl => hsl ⟨fun _ => hl,fun _ => hs⟩
        rw [turn_separates _ _ _ (Or.inl ⟨hs,hl⟩), zero_mul]
      · have hl : l = 0 := by
          by_contra hl
          exact hsl ⟨fun e => (hs e).elim,fun e => (hl e).elim⟩
        rw [turn_separates _ _ _ (Or.inr ⟨hs,hl⟩), zero_mul]
  rcases ho i.2 with hi | hi
  · rw [show packetMask R v i.2 = 0 by simp [packetMask,hi], zero_mul, zero_mul]
    apply Finset.sum_eq_zero
    intro l _
    rw [mul_right_comm, he _ _ _ hi, zero_mul]
  · rcases ho j.2 with hj | hj
    · rw [show packetMask R v j.2 = 0 by simp [packetMask,hj], mul_zero, zero_mul]
      apply Finset.sum_eq_zero
      intro l _
      rw [mul_assoc, he _ _ _ hj, mul_zero]
    · unfold packetMask
      rw [hi,hj,mul_one,one_mul]
      exact active_dot R h3 hI v i.1 j.1 i.2 j.2 hi

end Match

section Actual
open BKLMActualBlockLimits
variable {ω : ℕ → Type*} [∀ u, Fintype (ω u)] [∀ u, DecidableEq (ω u)]
variable (U : Ultrafilter ℕ) {k : ℕ}
local notation "V" => fun u => EuclideanSpace ℝ (ω u)
local notation "W" => fun u => WithLp 2 (V u × V u)
variable (T : ∀ u : ℕ, EuclideanSpace ℝ (ω u) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω u))
variable (h3 : ∀ u x, (T u).symm ((T u).symm x) = T u x)
variable (hS : ∀ u x, x + (T u).symm x + T u x = 0)
local notation "R" => rotate U (fullRotation T)

def actualMask (a : ℕ → Model U ω k) (n : ℕ) (s : Fin 3) : ℝ :=
  ⟪blocks R a n s,blocks R a n s⟫

def actualLaw (a : ℕ → Model U ω k) (n : ℕ) : Measure E :=
  (((residLaw k).prod baseLaw).map addBase).map (applyMask (actualMask U T a n))

include h3 hS in
theorem actual_cov_limit (hk : 2 ≤ k) (a : ℕ → Model U ω k) (n : ℕ) (i j : I) :
    Tendsto (fun u => ∫ x : W u, blockObservation U T a n i.2 i.1 u x *
      blockObservation U T a n j.2 j.1 u x ∂stdGaussian (W u)) (U : Filter ℕ)
      (𝓝 (cov[fun x ↦ x i, fun x ↦ x j; actualLaw U T a n])) := by
  rw [actualLaw, masked_cov k hk]
  have H := normalized_block_covariance U T h3 hS a n n i.2 j.2 i.1 j.1
  rw [if_pos rfl] at H
  have h2 := square_to_symm T h3
  have hR (x : Model U ω k) : R (R (R x)) = x :=
    rotate_cube U (fullRotation T) (fun u y =>
      (congrArg (T u) (h2 u y)).trans ((T u).apply_symm_apply y)) x
  have he :
      (∑ l, (roleTurn i.1 i.2 l * roleTurn j.1 j.2 l) * actualMask U T a n l) =
        (actualMask U T a n i.2 * actualMask U T a n j.2) *
          ∑ l, roleTurn i.1 i.2 l * roleTurn j.1 j.2 l := by
    unfold actualMask
    simp only [blocks_eq]
    exact packet_attachment R hR (rotate_gram U _) _ i j
  change Tendsto _ _ (𝓝 ((actualMask U T a n i.2 * actualMask U T a n j.2) * _))
  convert H using 2
  change _ = rho i.1 j.1 ^ k *
    (∑ l, (roleTurn i.1 i.2 l * roleTurn j.1 j.2 l) * actualMask U T a n l)
  rw [he]
  unfold target
  ring

end Actual

#print axioms actual_cov_limit
#print axioms masked_cov
#print axioms packet_attachment
end BKLMHigherActiveLaw
