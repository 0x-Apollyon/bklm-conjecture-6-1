module

public import BKLMHermiteBoxIntertwining
public import BKLMHermiteKernelBridge

@[expose] public section


open scoped BigOperators Matrix
open MeasureTheory
noncomputable section
namespace BKLMHermiteBoxPadding
open BKLMHermiteKernelMatrix BKLMHermiteBoxIntertwining BKLMHermiteKernelBridge
open BKLMHermiteBoxMomentum BKLMHermiteKernelGram BKLMHermiteTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_embed {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ↪ τ)
    (f : τ → ℂ) (hz : ∀ t, t ∉ Set.range e → f t = 0) :
    (∑ t, f t) = ∑ s, f (e s) := by
  classical
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ ht
  apply hz t
  rintro ⟨s,rfl⟩
  exact ht (Finset.mem_map.mpr ⟨s,Finset.mem_univ _,rfl⟩)

def pad {n : ℕ} (s : Finset (Multi ι)) (A : Matrix s s ℂ) :
    Matrix (ι → Fin n) (ι → Fin n) ℂ := fun a b =>
  if ha : modes n a ∈ s then
    if hb : modes n b ∈ s then A ⟨modes n a,ha⟩ ⟨modes n b,hb⟩ else 0
  else 0

theorem pad_kernel {n : ℕ} (s : Finset (Multi ι)) (A : Matrix s s ℂ)
    (hn : ∀ (a : s) i, a.val i < n) (x y : ι → ℝ) :
    kernel (modes n) (pad s A) x y = kernel Subtype.val A x y := by
  classical
  let enc (a : s) (i : ι) : Fin n := ⟨a.val i,hn a i⟩
  have hm (a : s) : modes n (enc a) = a.val := rfl
  let e : s ↪ (ι → Fin n) := ⟨enc,fun a b h => Subtype.ext
    ((hm a).symm.trans ((congrArg (modes n) h).trans (hm b)))⟩
  have he (a : ι → Fin n) (h : modes n a ∈ s) : a ∈ Set.range e := by
    refine ⟨⟨modes n a,h⟩, modes_injective n ?_⟩
    exact hm ⟨modes n a,h⟩
  unfold kernel
  rw [sum_embed e _]
  · apply Finset.sum_congr rfl
    intro a _
    rw [sum_embed e _]
    · apply Finset.sum_congr rfl
      intro b _
      have ha : modes n (e a) = a.val := hm _
      have hb : modes n (e b) = b.val := hm _
      simp [pad, ha, hb, a.property, b.property]
    · intro b hb
      have hb' : modes n b ∉ s := fun h => hb (he b h)
      simp [pad, hb']
  · intro a ha
    have ha' : modes n a ∉ s := fun h => ha (he a h)
    simp [pad, ha']

/-- Actual polynomial midpoint coefficients embed in a rectangular Hermite
box with a zero top boundary, preserving the exact derivative identity. -/
theorem exists_padded_midpoint (r : ℝ) (q : MvPolynomial ι ℂ) :
    ∃ (n : ℕ) (A : Matrix (ι → Fin n) (ι → Fin n) ℂ),
      Aᵀ = A ∧
      (∀ a b, (∃ i, n ≤ (a i).val + 1) → A a b = 0) ∧
      (∀ a b, (∃ i, n ≤ (b i).val + 1) → A a b = 0) ∧
      (∀ x y : ι → ℝ, evalR q (BKLMHermiteKernelMatrix.midpoint r x y) = kernel (modes n) A x y) ∧
      (∀ i, BKLMHermiteBoxMomentum.deriv n i * A = A * (BKLMHermiteBoxMomentum.deriv n i)ᵀ) := by
  classical
  obtain ⟨s,A,hA,_,hK⟩ := exists_kernel_matrix r q
  let N := s.sup (fun a => (Finset.univ : Finset ι).sup a)
  let n := N+2
  have hbound (a : s) (i : ι) : a.val i ≤ N :=
    (Finset.le_sup (f := a.val) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun a : Multi ι => (Finset.univ : Finset ι).sup a) a.property)
  have hb a (ha : ∃ i, n ≤ (a i : Fin n).val + 1) : modes n a ∉ s := by
    intro hs
    obtain ⟨i,hi⟩ := ha
    have hh := hbound ⟨modes n a,hs⟩ i
    change (a i).val ≤ N at hh
    omega
  have hK' (x y : ι → ℝ) : evalR q (BKLMHermiteKernelMatrix.midpoint r x y) = kernel (modes n) (pad s A) x y := by
    rw [pad_kernel s A (fun a i => by have h := hbound a i; omega)]
    exact hK x y
  refine ⟨n,pad s A,?_,fun a b h => dif_neg (hb a h),?_,hK',fun i =>
    box_midpoint_intertwining n r q _ hK' i⟩
  · apply kernel_injective (modes n) (modes_injective n)
    funext x y
    have ht : kernel (modes n) (pad s A)ᵀ x y = kernel (modes n) (pad s A) y x := by
      unfold kernel
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [Matrix.transpose_apply]
      ring
    rw [ht, ← hK', ← hK']
    congr 1
    funext i
    simp [BKLMHermiteKernelMatrix.midpoint, add_comm]
  · intro a b h
    simp [pad, hb b h]

#print axioms pad_kernel
#print axioms exists_padded_midpoint
end BKLMHermiteBoxPadding
