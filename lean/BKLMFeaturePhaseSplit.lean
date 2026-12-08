module

public import BKLMFeaturePhaseInterface

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMFeaturePhaseSplit
open BKLMFeaturePhaseInterface BKLMActualFeatureClass BKLMFiniteSeedUpdate BKLMRolePolynomialPhase
open BKLMHermiteKernelMatrix BKLMHermiteBasis BKLMHermiteTensor BKLMHermiteDegreeSpan BKLMTwoPhase

theorem of_total_degree {ι : Type*} [Fintype ι] (D : ℕ) (p : MvPolynomial ι ℂ)
    (hp : p.totalDegree ≤ D) : degreeWitness (D+1) p := by
  classical
  obtain ⟨t,c,ht,he⟩ := polynomial_expansion p D hp
  let s := BKLMFullMehlerCutoff.low (ι := ι) (D+1)
  have hsub : t ⊆ s := fun a ha => (BKLMFullMehlerCutoff.mem_low _ _).mpr (Nat.lt_succ_of_le (ht a ha))
  refine ⟨fun a => if a ∈ t then c a /(scal a : ℂ) else 0, ?_⟩
  intro x
  rw [show evalR p x = _ from he x]
  unfold BKLMHermiteCorrelation.series
  symm
  calc
    _ = ∑ a ∈ s, if a ∈ t then c a * (mode a x : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a ∈ t
      · have hn : (scal a : ℂ) ≠ 0 := by exact_mod_cast (scal_pos a).ne'
        simp only [h,if_true,φ]
        rw [← mul_assoc,div_mul_cancel₀ _ hn]
      · simp [h]
    _ = _ := by
      rw [← Finset.sum_filter]
      have hs : s.filter (fun a => a ∈ t) = t := by
        ext a
        exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨hsub h,h⟩⟩
      rw [hs]

variable {I : Type*} {ι : I → Type*} [∀ i, Fintype (ι i)]

def frequency (F : Feature ι) (n : ℕ) (i : I) : Euc (ι i) :=
  negativeFrequency (F.phaseVector n i)

theorem split_selected (U : Ultrafilter I) (F : Feature ι)
    (J : ∀ i, Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (hJ : ∀ i x, x + J i x + (J i).symm x = 0) :
    ∃ H : Submodule ℚ (∀ i, Euc (ι i)), ∃ T : H →+ H, ∃ hi : ℕ → H,
      ∃ lo : ℕ → ∀ i, Euc (ι i),
      Countable H ∧ (∀ b, T (T (T b)) = b) ∧ (∀ b, b + T b + T (T b) = 0) ∧
      (∀ b i, (T b).val i = (J i).symm (b.val i)) ∧
      (∀ b : H, b ≠ 0 → Tendsto (fun i => ‖b.val i‖) (U : Filter I) atTop) ∧
      (∀ c, ∃ B ≥ (0 : ℝ), ∀ i, energy (BKLMLowFrequencyPolynomial.lowPoly (lo c i)) ≤ B) ∧
      (∀ c, ∀ᶠ i in (U : Filter I), ∀ x : Euc (ι i),
        phasePoint (F.phaseVector c i) x =
          Circle.exp ⟪(hi c).val i,x⟫ * Circle.exp ⟪lo c i,x⟫) := by
  let Jq : ∀ i, Euc (ι i) →ₗ[ℚ] Euc (ι i) :=
    fun i => (J i).symm.toLinearEquiv.toLinearMap.restrictScalars ℚ
  have he (i : I) (x : Euc (ι i)) : Jq i x = (J i).symm x := rfl
  have h2 (i : I) (x : Euc (ι i)) : (J i).symm ((J i).symm x) = J i x :=
    inverse_square (J i) (hJ i) x
  obtain ⟨H,T,hi,lo,hcnt,h3,hS,hT,hd,hlo,hEq⟩ := BKLMActualFrequencySplit.exists_actual_split U Jq
    (fun i x => (J i).symm.norm_map x)
    (fun i x => by simp only [he,h2,LinearIsometryEquiv.symm_apply_apply])
    (fun i x => by simp only [he,h2]; rw [add_right_comm]; exact hJ i x) (frequency F)
  refine ⟨H,T,hi,lo,hcnt,h3,hS,hT,hd,?_,?_⟩
  · intro c
    obtain ⟨B,hB,hB'⟩ := hlo c
    refine ⟨B^2,sq_nonneg _,fun i => ?_⟩
    rw [feature_energy_eq,BKLMLowFrequencyPolynomial.second_moment]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB' i) _
  · intro c
    filter_upwards [hEq c] with i h x
    rw [phase_as_exp]
    change Circle.exp ⟪frequency F c i,x⟫ = _
    rw [h, inner_add_left,Circle.exp_add]

#print axioms of_total_degree
#print axioms split_selected
end BKLMFeaturePhaseSplit
