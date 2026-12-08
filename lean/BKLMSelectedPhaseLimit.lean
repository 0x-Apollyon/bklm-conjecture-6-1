module

public import BKLMActualFrequencySplit
public import BKLMThreePhaseLimit

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMSelectedPhaseLimit

open BKLMRolePolynomialPhase BKLMPairPolynomialLimit BKLMThreePhaseLimit
open BKLMCompactPhases BKLMTwoPhase
local instance {B : Type*} [Countable B] : Countable (Multiplicative B) :=
  inferInstanceAs (Countable B)

variable {I A C : Type*} [Countable A] [Countable C]
variable {κ : I → Type*} [∀ i, Fintype (κ i)]

/-- The actual selected frequencies have a common three-role high-phase limit
jointly with any selected countable polynomial observations. Their clipped
low frequencies recover the original phase on a large set in every role. -/
theorem exists_selected_phase_limit (U : Ultrafilter I)
    (J : ∀ i, Euc (κ i) ≃ₗᵢ[ℝ] Euc (κ i))
    (hJ : ∀ i x, (J i).symm ((J i).symm x) = J i x)
    (hS : ∀ i x, x + (J i).symm x + J i x = 0)
    (v : C → ∀ i, Euc (κ i)) :
    ∃ H : Submodule ℚ (∀ i, Euc (κ i)), ∃ T : H →+ H, ∃ hi : C → H,
    ∃ lo : C → ∀ i, Euc (κ i), ∃ _hc : Countable H,
      let r : ∀ i, H →+ Euc (κ i) := fun i =>
        { toFun := fun x => x.val i, map_zero' := rfl, map_add' := fun _ _ => rfl }
      let K := Phase (Multiplicative H)
      (∀ c, ∃ R ≥ (0 : ℝ), ∀ i, ‖lo c i‖ ≤ R) ∧
      (∀ c, ∀ᶠ i in (U : Filter I), ∀ q : Euc (κ i) ≃ₗᵢ[ℝ] Euc (κ i),
        ∀ p : Seeds (Euc (κ i)),
          rolePhase q p (v c i) =
            ((phaseAt q (r i) p).val (Multiplicative.ofAdd (hi c))) *
            Circle.exp ⟪lo c i, roleMap q p⟫) ∧
      (∀
    (Q : ∀ i, A → Euc (κ i) ≃ₗᵢ[ℝ] Euc (κ i)) (P : ∀ i, A → MvPolynomial (κ i) ℂ)
    (D : A → ℕ) (_hD : ∀ i a, (P i a).totalDegree ≤ D a)
    (M : A → ℝ) (_hM : ∀ a, 0 ≤ M a)
    (_hM' : ∀ i a, (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) (P i a)‖^2
        ∂BKLMHermiteTensor.law (κ i)) ≤ M a) ,
      ∃ ζ : ProbabilityMeasure ((K × K × K) × (A → ℂ)),
      ∃ μ : Measure K, ∃ ν : Measure (A → ℂ),
      IsProbabilityMeasure μ ∧ μ.IsHaarMeasure ∧ IsProbabilityMeasure ν ∧
      Tendsto (fun i => rawThreeLaw (J i) (r i) (Q i) (P i)) (U : Filter I) (𝓝 ζ) ∧
      ζ.toMeasure = ((μ.prod μ).prod ν).map (readTriple T)) := by
  let Jq : ∀ i, Euc (κ i) →ₗ[ℚ] Euc (κ i) :=
    fun i => (J i).symm.toLinearEquiv.toLinearMap.restrictScalars ℚ
  have hjq (i : I) (x : Euc (κ i)) : Jq i x = (J i).symm x := rfl
  obtain ⟨H,T,hi,lo,hCnt,h3,hTs,hT,hd,hlo,hEq⟩ := BKLMActualFrequencySplit.exists_actual_split U Jq
    (fun i x => (J i).symm.norm_map x)
    (fun i x => by simp only [hjq, hJ, LinearIsometryEquiv.symm_apply_apply])
    (fun i x => by simp only [hjq, hJ, hS]) v
  let r : ∀ i, H →+ Euc (κ i) := fun i =>
    { toFun := fun x => x.val i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨H,T,hi,lo,hCnt,hlo,?_,?_⟩
  · intro c
    filter_upwards [hEq c] with i he q p
    change Circle.exp ⟪v c i, roleMap q p⟫ =
      Circle.exp ⟪(hi c).val i, roleMap q p⟫ * Circle.exp ⟪lo c i, roleMap q p⟫
    rw [he, inner_add_left, Circle.exp_add]
  · intro Q P D hD M hM hM'
    exact exists_three_phase_limit U T h3 hTs J hJ hS r (fun i a => hT a i) hd Q P D hD M hM hM'

#print axioms exists_selected_phase_limit
end BKLMSelectedPhaseLimit
