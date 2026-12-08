module

public import BKLMCanonicalSeedCylinders

@[expose] public section


open MeasureTheory ProbabilityTheory Matrix WithLp
noncomputable section
namespace BKLMCanonicalSeedBlocks
open BKLMCanonicalGaussianGram BKLMCanonicalSeedCylinders

variable {B I J : Type*} [DecidableEq B] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
variable (blocks : Finset B) (label : J → B) (c : J → I → ℝ)

def stencil : Matrix J (blocks ×ˢ (Finset.univ : Finset I)) ℝ :=
  fun j z => if z.val.1 = label j then c j z.val.2 else 0

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem independent_block_gram (h : ∀ j, label j ∈ blocks) (j l : J) :
    gram (stencil blocks label c) j l =
      if label j = label l then ∑ i, c j i * c l i else 0 := by
  rw [gram_entry]
  let f := fun z : B × I => (if z.1 = label j then c j z.2 else 0) *
    (if z.1 = label l then c l z.2 else 0)
  change (∑ z : (blocks ×ˢ (Finset.univ : Finset I)), f z.val) = _
  rw [← Finset.sum_subtype _ (fun _ => Iff.rfl), Finset.sum_product]
  by_cases e : label j = label l
  · rw [if_pos e]
    have he (b : B) : (∑ i, f (b,i)) =
        if b = label j then ∑ i, c j i * c l i else 0 := by
      by_cases hb : b = label j <;> simp [f,hb,← e]
    simp_rw [he, Finset.sum_ite_eq', h j, if_true]
  · rw [if_neg e]
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro i _
    by_cases hb : b = label j
    · simp [f,hb,e]
    · simp [f,hb]

def probe (x : B × I → ℝ) : EuclideanSpace ℝ J :=
  toLp 2 (fun j => ∑ i, c j i * x (label j,i))

omit [DecidableEq J] in
theorem probe_eq (h : ∀ j, label j ∈ blocks) (x : B × I → ℝ) :
    clm (stencil blocks label c) (toLp 2 ((blocks ×ˢ (Finset.univ : Finset I)).restrict x)) =
      probe label c x := by
  change Matrix.toEuclideanLin _ _ = _
  rw [Matrix.toLpLin_apply]
  congr 1
  funext j
  let f := fun z : B × I => (if z.1 = label j then c j z.2 else 0) * x z
  change (∑ z : (blocks ×ˢ (Finset.univ : Finset I)), f z.val) = _

  rw [← Finset.sum_subtype _ (fun _ => Iff.rfl), Finset.sum_product]
  have he (b : B) : (∑ i, (if b = label j then c j i else 0) * x (b,i)) =
      if b = label j then ∑ i, c j i * x (label j,i) else 0 := by
    by_cases hb : b = label j <;> simp [hb]
  simp_rw [show ∀ b : B, (∑ i, f (b,i)) = _ from he, Finset.sum_ite_eq', h j, if_true]

theorem countable_block_law :
    (Measure.infinitePi (fun _ : B × I => gaussianReal 0 1)).map (probe label c) =
      multivariateGaussian 0 (Matrix.of (fun j l =>
        if label j = label l then ∑ i, c j i * c l i else 0)) := by
  let b := Finset.univ.image label
  have hb (j : J) : label j ∈ b := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have h := finite_cylinder_gaussian (b ×ˢ Finset.univ) (stencil b label c)
  simp_rw [probe_eq b label c hb] at h
  rw [h]
  congr 1
  ext j l
  exact independent_block_gram b label c hb j l

#print axioms countable_block_law
end BKLMCanonicalSeedBlocks
