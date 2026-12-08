module

public import Mathlib

@[expose] public section

open Filter
open scoped Topology
noncomputable section
namespace BKLMCharacteristicScore

/-- The variational contradiction takes place on original inputs; a replacement
sequence does not have to be read out on the selected compact weak limit. -/
theorem limit_agrees {I A : Type*} {l : Filter I} [l.NeBot]
    (cost value : A → I → ℝ) (score : A → ℝ) (original : I → ℝ)
    (m orig approx : ℝ) (a : ℕ → A)
    (hlow : ∀ z, m ≤ score z)
    (hscore : ∀ z, Tendsto (cost z) l (𝓝 (score z)))
    (hnear : Tendsto (score ∘ a) atTop (𝓝 m))
    (hOrig : Tendsto original l (𝓝 orig))
    (v : ℕ → ℝ) (hval : ∀ n, Tendsto (value (a n)) l (𝓝 (v n)))
    (hv : Tendsto v atTop (𝓝 approx))
    (hupdate : ∀ ε > 0, ∃ d > 0, ∀ z,
      (∀ᶠ i in l, ε ≤ |original i - value z i|) →
      ∃ z', ∀ᶠ i in l, cost z' i ≤ cost z i - d) :
    orig = approx := by
  by_contra hne
  let e : ℝ := |orig - approx| / 4
  have he : 0 < e := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨d,hd,hstep⟩ := hupdate e he
  have h₁ : ∀ᶠ n in atTop, score (a n) < m+d :=
    hnear.eventually (gt_mem_nhds (lt_add_of_pos_right m hd))
  have h₂ : ∀ᶠ n in atTop, |v n-approx| < e := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hv e he)
  obtain ⟨n,hn₁,hn₂⟩ := (h₁.and h₂).exists
  have hv' : Tendsto (fun i => |original i - value (a n) i|) l
      (𝓝 |orig-v n|) := (hOrig.sub (hval n)).abs
  have habs : e < |orig-v n| := by
    have ht := abs_add_le (orig-v n) (v n-approx)
    rw [show (orig-v n)+(v n-approx) = orig-approx by ring] at ht
    dsimp [e] at he hn₂ ⊢
    linarith
  obtain ⟨z',hz'⟩ := hstep (a n) ((hv'.eventually (lt_mem_nhds habs)).mono fun _ h => h.le)
  have hlim := le_of_tendsto_of_tendsto (hscore z') ((hscore (a n)).sub tendsto_const_nhds) hz'
  linarith [hlow z']

#print axioms limit_agrees
end BKLMCharacteristicScore
