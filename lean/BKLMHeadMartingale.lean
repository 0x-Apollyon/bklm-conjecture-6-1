module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Tactic

@[expose] public section


open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace BKLMHeadMartingale

variable {X Ω : Type*} [mx : MeasurableSpace X] [mo : MeasurableSpace Ω]
variable {ν : Measure X} {μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

noncomputable def ind {Y : Type*} (A : Set Y) : Y → ℝ :=
  A.indicator (fun _ => 1)

def hit (r : Fin 3 → Ω → X) (A : Set X) : Set Ω :=
  {ω | ∀ j, r j ω ∈ A}

theorem exists_good_head (F : Filtration ℕ mx) {A : Set X}
    (hA : MeasurableSet[⨆ n, F n] A) (hp : 0 < ν A) :
    ∃ n : ℕ, 0 < ν {x | (3/4 : ℝ) < ν[ind A | F n] x} := by
  have hle : (⨆ n, F n) ≤ mx := iSup_le F.le
  have hi : Integrable (ind A) ν := (integrable_const (1 : ℝ)).indicator (hle _ hA)
  have hm : StronglyMeasurable[⨆ n, F n] (ind A) :=
    stronglyMeasurable_const.indicator hA
  have ht := hi.tendsto_ae_condExp hm
  by_contra! h
  have hn : ν (⋃ n : ℕ, {x | (3/4 : ℝ) < ν[ind A | F n] x}) = 0 :=
    measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (h n)
  have hu : ∀ᵐ x ∂ν, x ∉ (⋃ n : ℕ, {x | (3/4 : ℝ) < ν[ind A | F n] x}) := by
    rw [ae_iff]
    rw [show {x | ¬ x ∉ ⋃ n : ℕ, {x | (3/4 : ℝ) < ν[ind A | F n] x}} =
      ⋃ n : ℕ, {x | (3/4 : ℝ) < ν[ind A | F n] x} by ext x; simp]
    exact hn
  have hc : ∀ᵐ x ∂ν, x ∉ A := by
    filter_upwards [ht, hu] with x hx hxu
    intro ha
    have hi1 : ind A x = 1 := Set.indicator_of_mem ha _
    rw [hi1] at hx
    have he : ∀ᶠ n in atTop, (3/4 : ℝ) < ν[ind A | F n] x :=
      hx.eventually (eventually_gt_nhds (by norm_num : (3/4 : ℝ) < 1))
    obtain ⟨n, hgood⟩ := he.exists
    exact hxu (mem_iUnion.mpr ⟨n, hgood⟩)
  rw [ae_iff] at hc
  apply hp.ne'
  simpa using hc

theorem positive_of_heads (F : Filtration ℕ mx) (H : Filtration ℕ mo)
    (r : Fin 3 → Ω → X) (hr : ∀ j, MeasurePreserving (r j) μ ν)
    (hpre : ∀ n j, Measurable[H n, F n] (r j))
    (hhead : ∀ n B, MeasurableSet[F n] B → 0 < ν B → 0 < μ (hit r B))
    {A : Set X} (hA : MeasurableSet[⨆ n, F n] A) (hp : 0 < ν A)
    (hcond : ∀ n j, μ[ind (r j ⁻¹' A) | H n] =ᵐ[μ]
      fun ω => ν[ind A | F n] (r j ω)) :
    0 < μ (hit r A) := by
  have hle : (⨆ n, F n) ≤ mx := iSup_le F.le
  obtain ⟨n, hn⟩ := exists_good_head F hA hp
  let B : Set X := {x | (3/4 : ℝ) < ν[ind A | F n] x}
  have hB : MeasurableSet[F n] B :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  let E := hit r B
  have hE : MeasurableSet[H n] E := by
    rw [show E = ⋂ j, r j ⁻¹' B by ext ω; simp [E, hit]]
    exact MeasurableSet.iInter fun j => hpre n j hB
  have hEp : 0 < μ E := hhead n B hB hn
  have hEreal : 0 < μ.real E := ENNReal.toReal_pos hEp.ne' (measure_ne_top μ E)
  have hfc (j : Fin 3) : Integrable (ind (r j ⁻¹' A)) μ :=
    (integrable_const (1 : ℝ)).indicator ((hr j).measurable (hle _ hA))
  have hfa (j : Fin 3) :
      (3/4 : ℝ) * μ.real E ≤ ∫ ω in E, ind (r j ⁻¹' A) ω ∂μ := by
    rw [← setIntegral_condExp (H.le n) (hfc j) hE]
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
    filter_upwards [ae_restrict_mem (H.le n _ hE), ae_restrict_of_ae (hcond n j)] with ω hω hq
    rw [hq]
    exact (hω j : (3/4 : ℝ) < ν[ind A | F n] (r j ω)).le
  by_contra! hz
  have hno : ∀ᵐ ω ∂μ, ω ∉ hit r A := by
    rw [ae_iff]
    simpa using nonpos_iff_eq_zero.mp hz
  have hub : (∑ j : Fin 3, ∫ ω in E, ind (r j ⁻¹' A) ω ∂μ) ≤
      2 * μ.real E := by
    rw [← integral_finsetSum _ (fun j _ => (hfc j).integrableOn)]
    have hc : 2 * μ.real E = ∫ _ω in E, (2 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hc]
    apply integral_mono_ae
    · exact integrable_finsetSum _ (fun j _ => (hfc j).integrableOn)
    · exact integrable_const _
    · filter_upwards [ae_restrict_of_ae (s := E) hno] with ω hω
      have hm (j : Fin 3) : ind (r j ⁻¹' A) ω ≤ 1 := by
        by_cases hj : ω ∈ r j ⁻¹' A
        · rw [ind, indicator_of_mem hj]
        · rw [ind, indicator_of_notMem hj]; norm_num
      simp only [hit, mem_ofPred_eq, not_forall] at hω
      obtain ⟨j, hj⟩ := hω
      have hj0 : ind (r j ⁻¹' A) ω = 0 := indicator_of_notMem (s := r j ⁻¹' A) hj _
      rw [Fin.sum_univ_three]
      fin_cases j
      · change ind (r 0 ⁻¹' A) ω = 0 at hj0; linarith [hm 1, hm 2]
      · change ind (r 1 ⁻¹' A) ω = 0 at hj0; linarith [hm 0, hm 2]
      · change ind (r 2 ⁻¹' A) ω = 0 at hj0; linarith [hm 0, hm 1]
  rw [Fin.sum_univ_three] at hub
  linarith [hfa 0, hfa 1, hfa 2]

#print axioms exists_good_head
#print axioms positive_of_heads

end BKLMHeadMartingale
