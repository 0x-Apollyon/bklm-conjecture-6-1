module

public import BKLMWickSymmetricWord
public import BKLMWickHermiteGrade

@[expose] public section


noncomputable section
namespace BKLMWickModeCandidate
open BKLMWickPureTensor BKLMWickTensorRealization BKLMWickSymmetricWord
open BKLMWickHermiteGrade BKLMHermiteTensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

/-- A realized degree-n Wick tensor with the same highest homogeneous
term as the chosen product Hermite mode. The finite pure-power row is
constructed from the symmetrization of one word with its multiplicities. -/
theorem mode_candidate (a : ι → ℕ) :
    ∃ (s : Finset (ι → ℝ)) (c : s → ℝ),
      let n := degree a
      let u : s → V := fun j => WithLp.toLp 2 j.val
      (fun x : ι → ℝ => wick n c u (WithLp.toLp 2 x)) ∈ graded Finset.univ n ∧
      ∀ x : V, (∑ w : Fin n → ι, tensor n c u w * power n x w) = ∏ j, x j ^ a j := by
  classical
  unfold degree
  obtain ⟨w,hw⟩ := exists_multiplicities_word a
  obtain ⟨s,c,he⟩ := exists_tensor (∑ i, a i) (symWord w) (symmetric w)
  refine ⟨s,c,?_⟩
  dsimp only
  constructor
  · have hg : (∑ j : s, c j • (fun x : ι → ℝ =>
        BKLMWickJetLeibniz.direction (∑ i, a i) (WithLp.toLp 2 j.val) (WithLp.toLp 2 x))) ∈
        graded Finset.univ (∑ i, a i) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (direction_in_grade _ _)
    have heq : (∑ j : s, c j • (fun x : ι → ℝ =>
        BKLMWickJetLeibniz.direction (∑ i, a i) (WithLp.toLp 2 j.val) (WithLp.toLp 2 x))) =
        (fun x : ι → ℝ => wick (∑ i, a i) c (fun j => WithLp.toLp 2 j.val) (WithLp.toLp 2 x)) := by
      funext x
      simp [wick, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rwa [heq] at hg
  · intro x
    rw [he, leading_at, hw x]

#print axioms mode_candidate
end BKLMWickModeCandidate
