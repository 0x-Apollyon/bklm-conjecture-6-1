module

public import BKLMWickTripleMoment

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace BKLMWickDirectionalGram
open BKLMWickJetLeibniz BKLMWickTripleMoment BKLMGaussianQuadraticJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dir_zero (u x : E) : direction 0 u x = 1 := by simp [direction,jet]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem integral_pair (p q : ℕ) (u v : E) :
    (∫ x, direction p u x * direction q v x ∂stdGaussian E) =
      if p = q then (p.factorial : ℝ) * ⟪u,v⟫^p else 0 := by
  have he : (∫ x, direction p u x * direction q v x ∂stdGaussian E) =
      tripleMoment p q 0 u v 0 := by simp [tripleMoment,dir_zero]
  rw [he]
  split_ifs with h
  · subst q
    have hm := tripleMoment_matches p 0 0 u v (0:E)
    have hn : (p.factorial : ℝ) ≠ 0 := by positivity
    simpa [hn, mul_div_cancel_right₀] using hm
  · apply tripleMoment_of_none
    rintro ⟨i,j,k,hp,hq,hz⟩
    exact h (by omega)

#print axioms integral_pair
end BKLMWickDirectionalGram
