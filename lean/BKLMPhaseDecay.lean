module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section


open Filter
open scoped Topology

namespace BKLMPhaseDecay

variable {I J : Type*} {L : Filter I}

/-- A single vanishing refresh kills the Fourier factor for all the divergent
variances in a finite nonempty list. No rate of divergence is assumed. -/
theorem finite_refresh [Fintype J] [Nonempty J] (v : J → I → ℝ)
    (hv : ∀ j, Tendsto (v j) L atTop) :
    ∃ η : I → ℝ, Tendsto η L (𝓝 0) ∧
      (∀ᶠ i in L, 0 < η i ∧ η i < 1) ∧
      ∀ j, Tendsto (fun i => Real.exp (-(η i * v j i) / 2)) L (𝓝 0) := by
  classical
  let low (i : I) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => v j i)
  have hlow : Tendsto low L atTop := by
    apply tendsto_atTop.2
    intro M
    have h : ∀ᶠ i in L, ∀ j, M ≤ v j i :=
      (eventually_all).2 fun j => (tendsto_atTop.1 (hv j)) M
    exact h.mono fun i hi => Finset.le_inf' Finset.univ_nonempty _ (fun j _ => hi j)
  have hs := Real.tendsto_sqrt_atTop.comp hlow
  let η (i : I) : ℝ := (Real.sqrt (low i))⁻¹
  have he : Tendsto η L (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hlarge : ∀ᶠ i in L, 4 ≤ low i := (tendsto_atTop.1 hlow) 4
  have hpos : ∀ᶠ i in L, 0 < η i ∧ η i < 1 := by
    filter_upwards [hlarge] with i hi
    have hsq : 1 < Real.sqrt (low i) := (Real.lt_sqrt (by norm_num)).2 (by linarith)
    exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hsq⟩
  refine ⟨η, he, hpos, ?_⟩
  intro j
  have hmul : Tendsto (fun i => η i * v j i) L atTop := by
    apply tendsto_atTop_mono' L _ hs
    filter_upwards [hlarge] with i hi
    have hle : low i ≤ v j i := Finset.inf'_le _ (Finset.mem_univ j)
    have hnn : 0 ≤ low i := by linarith
    have hne : Real.sqrt (low i) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    change Real.sqrt (low i) ≤ η i * v j i
    calc
      Real.sqrt (low i) = η i * low i := by
        change _ = (Real.sqrt (low i))⁻¹ * low i
        field_simp
        exact (Real.sq_sqrt hnn)
      _ ≤ η i * v j i := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.sqrt_nonneg _))
  exact Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp hmul).atBot_div_const (by norm_num : (0:ℝ) < 2))

#print axioms finite_refresh

end BKLMPhaseDecay
