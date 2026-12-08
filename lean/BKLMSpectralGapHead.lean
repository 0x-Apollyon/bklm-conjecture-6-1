module

public import BKLMSpectralCut

@[expose] public section


open scoped BigOperators
noncomputable section
namespace BKLMSpectralGapHead

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Place disjoint equal-width half-open bands in a fixed spectral interval.
The head admits a positive spectral gap even when the entire tail is empty. -/
theorem empty_band (L : κ → ℝ) (lo step : ℝ) (hstep : 0 < step) (N : ℕ)
    (hcard : (Finset.univ.filter fun k => lo ≤ L k).card < N) :
    ∃ j : Fin N, ∀ k : κ, ¬ (lo + (j.val : ℝ)*step ≤ L k ∧
      L k < lo + ((j.val : ℝ)+1)*step) := by
  classical
  by_contra! hn
  choose f hf using hn
  let T := Finset.univ.filter fun k => lo ≤ L k
  have hT (j : Fin N) : f j ∈ T := by
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _,?_⟩
    have h : 0 ≤ (j.val : ℝ)*step := by positivity
    linarith [(hf j).1]
  let F (j : Fin N) : T := ⟨f j,hT j⟩
  have hF : Function.Injective F := by
    intro i j he
    have hf' : f i = f j := congrArg Subtype.val he
    have compare (i j : Fin N) (hij : i < j) (he' : f i = f j) : False := by
      have hp : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
      have hmul := mul_le_mul_of_nonneg_right hp hstep.le
      have hi := (hf i).2
      have hj := (hf j).1
      rw [he'] at hi
      linarith
    rcases lt_trichotomy i j with h | h | h
    · exact (compare i j h hf').elim
    · exact h
    · exact (compare j i h hf'.symm).elim
  have hh := Fintype.card_le_of_injective F hF
  rw [Fintype.card_fin, Fintype.card_coe] at hh
  exact (not_le_of_gt hcard) hh

omit [DecidableEq κ] in
/-- Normalize squared mass to one. The gap/rank constants are independent
of the ambient number of singular values. -/
theorem choose_head (L : κ → ℝ) (hL : ∀ k, 0 ≤ L k) (δ : ℝ) (hδ : 0 < δ)
    (hm : ∑ k, (L k)^2 ≤ 1) (hbox : δ ≤ ∑ k, (L k)^4)
    (N : ℕ) (hN : 4/δ < (N : ℝ)) :
    let α := Real.sqrt δ / 2
    let gap := α / (N : ℝ)
    ∃ t : ℝ, ∃ k, t ≤ L k ∧
      α ≤ t ∧
      ((Finset.univ.filter fun k => t ≤ L k).card : ℝ) ≤ 4/δ ∧
      (∀ i l, t ≤ L i → L l < t → gap ≤ L i - L l) := by
  dsimp only
  let α := Real.sqrt δ / 2
  let gap := α / (N : ℝ)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαsq : α^2 = δ/4 := by
    unfold α
    rw [div_pow, Real.sq_sqrt hδ.le]
    norm_num
  have hNp : 0 < (N : ℝ) := (by positivity : 0 < 4/δ).trans hN
  have hgap : 0 < gap := div_pos hα hNp
  have he (k : κ) : α ≤ L k ↔ α^2 ≤ (L k)^2 := by
    constructor
    · intro h
      exact pow_le_pow_left₀ hα.le h 2
    · intro h
      by_contra! hn
      nlinarith [mul_pos (sub_pos.mpr hn) (add_pos_of_pos_of_nonneg hα (hL k))]
  have hr := BKLMSpectralCut.threshold_rank_bound Finset.univ L (α^2) hm
  have hr' : ((Finset.univ.filter fun k => α ≤ L k).card : ℝ) ≤ 4/δ := by
    simp_rw [he]
    rw [hαsq] at hr ⊢
    apply (le_div_iff₀ hδ).mpr
    linarith
  have hr'' : (Finset.univ.filter fun k => α ≤ L k).card < N := by
    exact_mod_cast hr'.trans_lt hN
  obtain ⟨j,hj⟩ := empty_band L α gap hgap N hr''
  let t := α + ((j.val : ℝ)+1)*gap
  obtain ⟨k, _, hk⟩ := BKLMSpectralCut.box_forces_top_coefficient Finset.univ L δ hδ hm hbox
  have hk' : 2*α ≤ L k := by
    by_contra! hn
    have hp : 0 < 2*α + L k := by positivity [hL k]
    have hx : 0 < (2*α - L k) * (2*α + L k) := mul_pos (sub_pos.mpr hn) hp
    nlinarith
  have hupper : t ≤ 2*α := by
    change α + ((j.val : ℝ)+1)*gap ≤ 2*α
    have hn : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have heq : (N : ℝ) * gap = α := by dsimp [gap]; field_simp
    linarith [mul_le_mul_of_nonneg_right hn hgap.le]
  have hαt : α ≤ t := by
    have h : 0 ≤ ((j.val : ℝ)+1)*gap := by positivity
    linarith
  refine ⟨t,k,hupper.trans hk',hαt,?_,?_⟩
  · have hr3 : (Finset.univ.filter fun k => t ≤ L k) ⊆
        (Finset.univ.filter fun k => α ≤ L k) := by
      intro k hk
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hαt.trans (Finset.mem_filter.1 hk).2⟩
    have hc : ((Finset.univ.filter fun k => t ≤ L k).card : ℝ) ≤
        (Finset.univ.filter fun k => α ≤ L k).card := by exact_mod_cast Finset.card_le_card hr3
    exact hc.trans hr'
  · intro i l hi hl
    have hl' : L l < α + (j.val : ℝ)*gap := by
      by_contra! H
      exact hj l ⟨H,hl⟩
    change gap ≤ L i - L l
    dsimp only [t] at hi
    linarith

#print axioms empty_band
#print axioms choose_head
end BKLMSpectralGapHead
