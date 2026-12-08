module

public import BKLMPrimitiveDiagonal

@[expose] public section


open Filter
open scoped Topology InnerProductSpace

noncomputable section
namespace BKLMPrimitiveDiagonalResidual

variable {E : ℕ → Type*} [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℝ (E s)]

/-- Select actual residual rows along the original filter, preserving
both stage properties and all fixed comparisons with that stage. -/
theorem chosen_residual (L : Filter ℕ) (hL : L ≤ atTop)
    (f : ∀ s, E s) (P : ℕ → ∀ s, E s) (F : ℕ → ℕ → Prop)
    (hF : ∀ j, ∀ᶠ s in L, F j s)
    (e : ℕ → ℝ) (m : ℝ)
    (hE : ∀ j, Tendsto (fun s => BKLMVariationalApprox.loss (f s) (P j s)) L (𝓝 (e j)))
    (he : Tendsto e atTop (𝓝 m))
    (hmid : ∀ j k, ∃ l, m ≤ l ∧
      Tendsto (fun s => BKLMVariationalApprox.loss (f s)
        (BKLMVariationalApprox.midpoint (P j s) (P k s))) L (𝓝 l)) :
    ∃ d : ℕ → ℕ, Tendsto d L atTop ∧ (∀ᶠ s in L, F (d s) s) ∧
      (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N,
        ∀ᶠ s in L, ‖(f s - P (d s) s) - (f s - P j s)‖ < ε) := by
  let tol := BKLMVariationalApprox.tol
  have htol (n : ℕ) : 0 < tol n := one_div_pos.mpr (by positivity)
  let Q (n s : ℕ) :=
    F n s ∧ (∀ j : Fin (n+1), BKLMVariationalApprox.loss (f s) (P j.val s) ≤ e j.val + tol n) ∧
    ∀ j k : Fin (n+1), m - tol n ≤ BKLMVariationalApprox.loss (f s)
      (BKLMVariationalApprox.midpoint (P j.val s) (P k.val s))
  have hQ (n : ℕ) : ∀ᶠ s in L, Q n s := by
    have h₁ : ∀ᶠ s in L, ∀ j : Fin (n+1),
        BKLMVariationalApprox.loss (f s) (P j.val s) ≤ e j.val + tol n := by
      refine eventually_all.2 fun j => ?_
      exact ((hE j.val).eventually (gt_mem_nhds (lt_add_of_pos_right _ (htol n)))).mono
        fun _ h => h.le
    have h₂ : ∀ᶠ s in L, ∀ j k : Fin (n+1), m - tol n ≤ BKLMVariationalApprox.loss (f s)
        (BKLMVariationalApprox.midpoint (P j.val s) (P k.val s)) := by
      refine eventually_all.2 fun j => eventually_all.2 fun k => ?_
      obtain ⟨l,hl,ht⟩ := hmid j.val k.val
      have hh : m - tol n < l := lt_of_lt_of_le (sub_lt_self _ (htol n)) hl
      exact (ht.eventually (lt_mem_nhds hh)).mono fun _ h => h.le
    filter_upwards [hF n,h₁,h₂] with s hFs h₁s h₂s
    exact ⟨hFs,h₁s,h₂s⟩
  obtain ⟨n,hn,_,hdepth⟩ := BKLMPrimitiveDiagonal.depth L hL Q hQ
  let d (s : ℕ) := n s - 1
  have hd : Tendsto d L atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [(tendsto_atTop.1 hn) (m+1)] with s hs
    dsimp [d]
    omega
  have hqd : ∀ᶠ s in L, Q (d s) s := by
    filter_upwards [(tendsto_atTop.1 hn) 1] with s hs
    exact hdepth s (d s) (by dsimp [d]; omega)
  refine ⟨d,hd,hqd.mono fun _ h => h.1,?_⟩
  intro ε hε
  have hε2 : 0 < ε^2/16 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (he.eventually (gt_mem_nhds (lt_add_of_pos_right m hε2)))
  refine ⟨N,?_⟩
  intro j hj
  have hdt := BKLMVariationalApprox.tendsto_tol.comp hd
  filter_upwards [hqd,(tendsto_atTop.1 hd) j,hdt.eventually (gt_mem_nhds hε2)] with s hqs hdj hts
  have ht : tol (d s) < ε^2/16 := hts
  have hm₁ : j < d s + 1 := by omega
  have hm₂ : d s < d s + 1 := by omega
  have hJ := hqs.2.1 ⟨j,hm₁⟩
  have hD := hqs.2.1 ⟨d s,hm₂⟩
  have hM := hqs.2.2 ⟨j,hm₁⟩ ⟨d s,hm₂⟩
  have hJs : e j < m + ε^2/16 := hN j hj
  have hDs : e (d s) < m + ε^2/16 := hN (d s) (hj.trans hdj)
  have hsum := BKLMVariationalApprox.midpoint_identity (f s) (P j s) (P (d s) s)
  have hsq : ‖P j s - P (d s) s‖^2 < ε^2 := by
    change BKLMVariationalApprox.loss (f s) (P j s) ≤ e j + tol (d s) at hJ
    change BKLMVariationalApprox.loss (f s) (P (d s) s) ≤ e (d s) + tol (d s) at hD
    change m - tol (d s) ≤ BKLMVariationalApprox.loss (f s)
      (BKLMVariationalApprox.midpoint (P j s) (P (d s) s)) at hM
    linarith
  rw [show (f s - P (d s) s) - (f s - P j s) = P j s - P (d s) s by abel]
  exact lt_of_not_ge fun h => hsq.not_ge (pow_le_pow_left₀ hε.le h 2)

#print axioms chosen_residual
end BKLMPrimitiveDiagonalResidual
