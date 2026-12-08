module

public import BKLMHermiteBoxHead
public import BKLMTakagiPositionBound
public import BKLMTakagiHeadCompression

@[expose] public section


open MeasureTheory Matrix
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace BKLMTakagiActualFrame

open BKLMHermiteTensor BKLMHermiteKernelGram BKLMHermiteKernelMatrix
open BKLMTakagiKernelVector BKLMTakagiPositionBound BKLMHermiteBoxIntertwining
open BKLMHermiteBoxMomentum BKLMHermiteBoxHead BKLMTakagiHeadCompression

variable {ι σ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- The exact mass of an arbitrary finite Hermite column, without a
normalization assumption. -/
theorem column_mass (a : σ → Multi ι) (ha : Function.Injective a)
    (U : Matrix σ κ ℂ) (k : κ) :
    (∫ x, ‖vector a U k x‖^2 ∂law ι) = ∑ i, ‖U i k‖^2 := by
  classical
  have he (x : ι → ℝ) : ((‖vector a U k x‖^2 : ℝ) : ℂ) =
      (∑ i, ∑ j, U i k * conj (U j k) * (φ (a i) x * φ (a j) x)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [vector, map_sum, map_mul, φ_real, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi (i j : σ) : Integrable
      (fun x => U i k * conj (U j k) * (φ (a i) x * φ (a j) x)) (law ι) :=
    ((memLp_φ (a i)).integrable_mul (memLp_φ (a j))).const_mul _
  have hc : ((∫ x, ‖vector a U k x‖^2 ∂law ι : ℝ) : ℂ) = ∑ i, (‖U i k‖^2 : ℝ) := by
    rw [← integral_complex_ofReal]
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, BKLMHermiteKernelGram.gram, ha.eq_iff]
    have hs (i : σ) : (∑ j, U i k * conj (U j k) * (if i = j then 1 else 0)) =
        U i k * conj (U i k) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    simp_rw [hs, Complex.mul_conj, Complex.sq_norm]
    rw [Complex.ofReal_sum]
  exact_mod_cast hc

theorem change_column_mass [Fintype κ] [DecidableEq κ]
    (U V : Matrix κ κ ℂ) (hU : U * Uᴴ = 1) (k : κ) :
    ∑ l, ‖(Uᴴ * V) l k‖^2 = ∑ l, ‖V l k‖^2 := by
  have h (W : Matrix κ κ ℂ) :
      (Wᴴ * W) k k = ∑ l, ((‖W l k‖^2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.conjTranspose_apply, mul_comm]
    rw [show star (W l k) = conj (W l k) from rfl, Complex.mul_conj, Complex.sq_norm]
  have hh := h (Uᴴ * V)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    show Vᴴ * U * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V by noncomm_ring, hU, mul_one, h] at hh
  exact_mod_cast hh.symm

def linearTest (v : ι → ℂ) (x : ι → ℝ) : ℂ := ∑ j, v j * (x j : ℂ)

theorem actual_directional_frame {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (A U : Matrix (ι → Fin n) (ι → Fin n) ℂ) (L : (ι → Fin n) → ℝ)
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hA : A = (U * diagonal (fun k => (L k : ℂ))) * Uᵀ)
    (hrow : ∀ a b, (∃ j, n ≤ (a j).val + 1) → A a b = 0)
    (e : a ⊕ b ≃ (ι → Fin n)) (α C : ℝ) (hα : 0 < α) (_hC : 0 ≤ C)
    (hhead : ∀ i : a, α ≤ L (e (Sum.inl i)))
    (hkernel : ∀ v : ι → ℂ, Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
        ‖linearTest v p.1‖^2 * ‖kernel (modes n) A p.1 p.2‖^2) ((law ι).prod (law ι)) ∧
      ∫ p : (ι → ℝ) × (ι → ℝ), ‖linearTest v p.1‖^2 * ‖kernel (modes n) A p.1 p.2‖^2
        ∂(law ι).prod (law ι) ≤ C * ∑ j, ‖v j‖^2) :
    ∀ (i : a) (v : ι → ℂ),
      (∑ l : a ⊕ b, ‖∑ j, v j * changed U (pos n j) e l (Sum.inl i)‖^2) ≤
        (C / α^2) * ∑ j, ‖v j‖^2 := by
  intro i v
  let k := e (Sum.inl i)
  let V : Matrix (ι → Fin n) (ι → Fin n) ℂ := ∑ j, v j • (pos n j * U)
  have hs : 0 < L k := hα.trans_le (hhead i)
  have hV (l : a ⊕ b) : (∑ j, v j * changed U (pos n j) e l (Sum.inl i)) = (Uᴴ * V) (e l) k := by
    unfold V
    rw [Matrix.mul_sum]
    simp only [changed, k, Matrix.mul_smul, Matrix.mul_assoc, Matrix.submatrix_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  have hv (x : ι → ℝ) : vector (modes n) V k x =
      linearTest v x * vector (modes n) U k x := by
    have hhead' (a : ι → Fin n) (ha : ∃ j, n ≤ (a j).val + 1) : U a k = 0 :=
      head_interior A U L hU₁ hA hrow k hs.ne' a ha
    unfold linearTest V
    rw [Finset.sum_mul]
    have hf : vector (modes n) (∑ j, v j • (pos n j * U)) k x =
        ∑ j, v j * vector (modes n) (pos n j * U) k x := by
      unfold vector
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hf]
    apply Finset.sum_congr rfl
    intro j _
    rw [head_position U k hhead' j x]
    ring
  have hm : AEStronglyMeasurable (linearTest v) (law ι) := by
    have h : Continuous (linearTest v) := continuous_finsetSum _ fun j _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))
    exact h.measurable.aestronglyMeasurable
  have hh := ((weighted_vector (modes n) (modes_injective n) A U L hU₁ hA k hs
    (linearTest v) hm (hkernel v).1).2).trans (hkernel v).2
  have hmass : (∑ l : a ⊕ b, ‖∑ j, v j * changed U (pos n j) e l (Sum.inl i)‖^2) =
      ∫ x, ‖linearTest v x * vector (modes n) U k x‖^2 ∂law ι := by
    simp_rw [hV, ← hv]
    rw [column_mass (modes n) (modes_injective n), ← change_column_mass U V hU₂ k]
    exact e.sum_comp (fun l => ‖(Uᴴ * V) l k‖^2)
  rw [hmass]
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hα)]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα.le (hhead i) 2)
    (integral_nonneg fun _ => sq_nonneg _)).trans hh

#print axioms column_mass
#print axioms actual_directional_frame
end BKLMTakagiActualFrame
