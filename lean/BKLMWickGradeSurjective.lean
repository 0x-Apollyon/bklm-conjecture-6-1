module

public import BKLMWickModeSurjective

@[expose] public section


noncomputable section
namespace BKLMWickGradeSurjective
open BKLMHermiteTensor BKLMWickHermiteGrade BKLMWickPureTensor BKLMWickModeSurjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

def realizable (n : ℕ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℝ) (u : Fin k → V),
    ∀ x, wick n c u (WithLp.toLp 2 x) = f x

omit [DecidableEq ι] in
theorem reindex {I : Type*} [Fintype I] (n : ℕ) (c : I → ℝ) (u : I → V)
    (f : (ι → ℝ) → ℝ) (h : ∀ x, wick n c u (WithLp.toLp 2 x) = f x) :
    realizable n f := by
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, c ∘ e.symm, u ∘ e.symm, fun x => ?_⟩
  rw [← h x]
  unfold wick
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

theorem realizable_mode (a : ι → ℕ) : realizable (degree a) (mode a) := by
  obtain ⟨s,c,h⟩ := mode_is_wick a
  exact reindex _ c (fun j : s => WithLp.toLp 2 j.val) _ h

omit [DecidableEq ι] in
theorem realizable_zero (n : ℕ) : realizable (ι:=ι) n 0 := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun x => ?_⟩
  simp [wick]

omit [DecidableEq ι] in
theorem realizable_add (n : ℕ) {f g : (ι → ℝ) → ℝ}
    (hf : realizable n f) (hg : realizable n g) : realizable n (f+g) := by
  obtain ⟨k,c,u,hc⟩ := hf
  obtain ⟨l,d,v,hd⟩ := hg
  apply reindex n (Sum.elim c d) (Sum.elim u v)
  intro x
  rw [Pi.add_apply, ← hc x, ← hd x]
  simp [wick, Fintype.sum_sum_type]

omit [DecidableEq ι] in
theorem realizable_smul (n : ℕ) (a : ℝ) {f : (ι → ℝ) → ℝ}
    (hf : realizable n f) : realizable n (a • f) := by
  obtain ⟨k,c,u,hc⟩ := hf
  refine ⟨k,fun j => a*c j,u,fun x => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, ← hc x]
  simp only [wick, Finset.mul_sum, mul_assoc]

/-- Every actual function in the specified Hermite grade has a finite
realization by concrete symmetric tensors. -/
theorem grade_realizable (n : ℕ) (f : (ι → ℝ) → ℝ) (hf : f ∈ graded Finset.univ n) :
    realizable n f := by
  apply Submodule.span_induction (p := fun f _ => realizable n f)
    ?_ (realizable_zero n) ?_ ?_ hf
  · rintro _ ⟨a,ha,rfl⟩
    have h := realizable_mode a
    rwa [ha.1] at h
  · intro x y _ _ hx hy
    exact realizable_add n hx hy
  · intro a x _ hx
    exact realizable_smul n a hx

#print axioms grade_realizable
end BKLMWickGradeSurjective
