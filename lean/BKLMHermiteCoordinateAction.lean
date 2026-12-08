module

public import BKLMCoordinateTensorMatrix

@[expose] public section


open scoped BigOperators Matrix
noncomputable section
namespace BKLMHermiteCoordinateAction

open BKLMCoordinateTensorMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)

/-- The tensor-coordinate action collapses to one coordinate exactly.
The scalar function may be the actual normalized Hermite evaluation. -/
theorem coordinate_action (i : ι) (A : Matrix (Fin n) (Fin n) ℂ)
    (a : ι → Fin n) (f : (ι → Fin n) → ℂ) :
    (∑ k : ι → Fin n, coordinate n i A k a * f k) =
      ∑ l : Fin n, A l (a i) * f (Function.update a i l) := by
  classical
  let g : Fin n → ι → Fin n := fun l => Function.update a i l
  have hg : Function.Injective g := by
    intro l m h
    have h' := congrFun h i
    simpa only [g, Function.update_self] using h'
  have he (l : Fin n) : coordinate n i A (g l) a = A l (a i) := by
    rw [coordinate_apply]
    simp only [g, Function.update_self]
    have hp : (∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin n) (Fin n) ℂ)
        (Function.update a i l j) (a j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply_eq]
    rw [hp, mul_one]
  calc
    _ = ∑ k ∈ Finset.univ.image g, coordinate n i A k a * f k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hx : ∃ j, j ≠ i ∧ k j ≠ a j := by
        by_contra! H
        apply hk
        refine Finset.mem_image.mpr ⟨k i, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j = i
        · subst j
          exact Function.update_self _ _ _
        · rw [show g (k i) j = a j from Function.update_of_ne hj _ _]
          exact (H j hj).symm
      obtain ⟨j,hj,hda⟩ := hx
      have hprod : (∏ k' ∈ Finset.univ.erase i, (1 : Matrix (Fin n) (Fin n) ℂ)
          (k k') (a k')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
          (Matrix.one_apply_ne hda)
      rw [coordinate_apply, hprod, mul_zero, zero_mul]
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ h => hg h)]
      simp_rw [he]
      rfl

#print axioms coordinate_action
end BKLMHermiteCoordinateAction
