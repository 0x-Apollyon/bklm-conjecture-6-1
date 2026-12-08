module

public import BKLMSymmetricSplitWitness

@[expose] public section


open scoped RealInnerProductSpace
noncomputable section
namespace BKLMSymmetricSplitProjection
open BKLMSymmetricSplitWitness
variable {ι : Type*} [Fintype ι]
local notation "W" => fun n => Fin n → ι
local notation "H" => fun n => EuclideanSpace ℝ (W n)

def outer {a r : ℕ} (v : W a → ℝ) (u : W r → ℝ) : H (a+r) :=
  WithLp.toLp 2 (fun w => v (fun i => w (Fin.castAdd r i)) * u (fun i => w (Fin.natAdd a i)))

def reindex {n : ℕ} (p : Equiv.Perm (Fin n)) : W n ≃ W n where
  toFun w := w ∘ p
  invFun w := w ∘ p.symm
  left_inv w := by funext i; simp [Function.comp_apply]
  right_inv w := by funext i; simp [Function.comp_apply]

def permute {n : ℕ} (p : Equiv.Perm (Fin n)) (T : H n) : H n :=
  WithLp.toLp 2 (fun w => T (reindex p w))

def symAverage {n : ℕ} (T : H n) : H n :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • ∑ p, permute p T

def symOuter {a r : ℕ} (v : W a → ℝ) (u : W r → ℝ) : H (a+r) :=
  symAverage (outer v u)

omit [Fintype ι] in
theorem outer_apply {a r : ℕ} (v : W a → ℝ) (u : W r → ℝ) (x : W a) (z : W r) :
    (outer v u) (Fin.append x z) = v x * u z := by
  change v (fun i => Fin.append x z (Fin.castAdd r i)) *
    u (fun i => Fin.append x z (Fin.natAdd a i)) = _
  simp [Fin.append_left,Fin.append_right]

theorem outer_norm_sq {a r : ℕ} (v : W a → ℝ) (u : W r → ℝ) :
    ‖outer v u‖^2 = normSq v * normSq u := by
  rw [EuclideanSpace.real_norm_sq_eq, ← BKLMWickProjectionBound.append_sum a r
    (fun w => ((outer v u) w)^2)]
  simp only [outer_apply, mul_pow, normSq]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)

theorem permute_norm {n : ℕ} (p : Equiv.Perm (Fin n)) (T : H n) : ‖permute p T‖ = ‖T‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact Fintype.sum_equiv (reindex p) _ _ (fun _ => rfl)

theorem symAverage_norm {n : ℕ} (T : H n) : ‖symAverage T‖ ≤ ‖T‖ := by
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  calc
    _ = N⁻¹ * ‖∑ p, permute p T‖ := by
      unfold symAverage
      change ‖N⁻¹ • ∑ p, permute p T‖ = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hN.le)]
    _ ≤ N⁻¹ * (∑ p, ‖permute p T‖) := mul_le_mul_of_nonneg_left
      (norm_sum_le _ _) (inv_nonneg.mpr hN.le)
    _ = ‖T‖ := by
      simp only [permute_norm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change N⁻¹ * (N * ‖T‖) = _
      rw [← mul_assoc, inv_mul_cancel₀ hN.ne',one_mul]

omit [Fintype ι] in
theorem symAverage_sym {n : ℕ} (T : H n) : Sym (symAverage T).ofLp := by
  intro w p
  simp only [symAverage, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ fun q => ?_
  rfl

theorem symAverage_inner {n : ℕ} (A T : H n) (hA : Sym A.ofLp) :
    ⟪A,symAverage T⟫ = ⟪A,T⟫ := by
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  have hp (p : Equiv.Perm (Fin n)) : ⟪A,permute p T⟫ = ⟪A,T⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,star_trivial]
    refine Fintype.sum_equiv (reindex p) _ _ fun w => ?_
    change T (w ∘ p) * A w = T (w ∘ p) * A (w ∘ p)
    rw [hA w p]
  simp only [symAverage, real_inner_smul_right, inner_sum,hp,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  change N⁻¹ * (N * ⟪A,T⟫) = _
  rw [← mul_assoc,inv_mul_cancel₀ hN.ne',one_mul]

theorem symOuter_norm_le {a r : ℕ} (v : W a → ℝ) (u : W r → ℝ)
    (hv : normSq v ≤ 1) (hu : normSq u ≤ 1) : ‖symOuter v u‖ ≤ 1 := by
  have ho := outer_norm_sq v u
  have hp := mul_le_mul hv hu (normSq_nonneg u) (zero_le_one : (0 : ℝ) ≤ 1)
  have h : ‖outer v u‖ ≤ 1 := by nlinarith [norm_nonneg (outer v u)]
  exact (symAverage_norm (outer v u)).trans h

theorem symOuter_inner {a r : ℕ} (A : H (a+r)) (hA : Sym A.ofLp)
    (v : W a → ℝ) (u : W r → ℝ) : ⟪A, symOuter v u⟫ = split A.ofLp v u := by
  rw [symOuter,symAverage_inner _ _ hA,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial]
  rw [← BKLMWickProjectionBound.append_sum a r (fun w => (outer v u) w * A w)]
  simp only [outer_apply, split, left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_congr rfl fun z _ => by ring

theorem exists_symOuter_over {a r : ℕ} (A : H (a+r)) (hA : Sym A.ofLp)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (h : ¬ BKLMGradientProperFlattening.operatorBound a r A.ofLp κ) :
    ∃ (v : W a → ℝ) (u : W r → ℝ), Sym v ∧ Sym u ∧ normSq v = 1 ∧ normSq u = 1 ∧
      ‖symOuter v u‖ ≤ 1 ∧ κ < ⟪A,symOuter v u⟫ := by
  obtain ⟨v,u,hv,hu,hvs,hus,hvu⟩ := exists_symmetric_split A.ofLp hA κ hκ h
  refine ⟨v,u,hv,hu,hvs,hus,symOuter_norm_le v u hvs.le hus.le,?_⟩
  rw [symOuter_inner A hA]
  exact hvu

#print axioms symAverage_sym
#print axioms symOuter_inner
#print axioms exists_symOuter_over
end BKLMSymmetricSplitProjection
