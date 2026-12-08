module

public import BKLMCompat
public import BKLMFinitePhaseReconstruction

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMOriginalPhaseCylinderModel

open BKLMRolePolynomialPhase BKLMPairPolynomialLimit BKLMThreePhaseLimit
open BKLMSelectedPhaseLimit BKLMPhaseReconstruction BKLMFinitePhaseReconstruction
open BKLMCompactPhases

variable {I A C : Type*} [Countable A] [Countable C]
variable {ι : I → Type*} [∀ i, Fintype (ι i)]
local notation "F" => Sum A (Fin 3 × C)
local instance {B : Type*} [Countable B] : Countable (Multiplicative B) := inferInstanceAs (Countable B)
local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩

/-- Every finite cylinder of the original frequencies and all the given
polynomial observations use one common model. High phases are the exact
third-role readout of two Haar phases independent of one observation law.
The observation law also contains every clipped low linear feature. -/
theorem exists_original_cylinder_model (U : Ultrafilter I)
    (J : ∀ i, Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (hJ : ∀ i x, (J i).symm ((J i).symm x) = J i x)
    (hS : ∀ i x, x + (J i).symm x + J i x = 0)
    (v : C → ∀ i, Euc (ι i))
    (Q : ∀ i, A → Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i)) (P : ∀ i, A → MvPolynomial (ι i) ℂ)
    (D : A → ℕ) (hD : ∀ i a, (P i a).totalDegree ≤ D a)
    (M : A → ℝ) (hM : ∀ a, 0 ≤ M a)
    (hM' : ∀ i a, (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) (P i a)‖^2
        ∂BKLMHermiteTensor.law (ι i)) ≤ M a) :
    ∃ H : Submodule ℚ (∀ i, Euc (ι i)), ∃ T : H →+ H, ∃ hi : C → H,
    ∃ _hH : Countable H,
      let K := Phase (Multiplicative H)
      ∃ ζ : ProbabilityMeasure ((K × K × K) × (F → ℂ)),
      ∃ μ : Measure K, ∃ ν : Measure (F → ℂ),
      IsProbabilityMeasure μ ∧ μ.IsHaarMeasure ∧ IsProbabilityMeasure ν ∧
      ζ.toMeasure = ((μ.prod μ).prod ν).map (readTriple T) ∧
      (∀ s : Finset (Fin 3 × C),
        Tendsto (fun i => ProbabilityMeasure.map
          (⟨stdGaussian (Seeds (Euc (ι i))), inferInstance⟩ : ProbabilityMeasure (Seeds (Euc (ι i))))
          (continuous_originalRead s (J i) (fun c => v c i) (Q i) (P i)).measurable.aemeasurable) (U : Filter I)
          (𝓝 (ProbabilityMeasure.map ζ (continuous_finiteRead s hi).measurable.fn))) := by
  obtain ⟨H,T,hi,lo,hCnt,hlo,hEq,hLim⟩ := exists_selected_phase_limit (A := F) U J hJ hS v
  choose R hR hBound using hlo
  let P' (i : I) := extraPoly (P i) (fun c => lo c i)
  let Q' (i : I) : F → Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i) := extraRole (Q i) (J i)
  let D' : F → ℕ := Sum.elim D (fun _ => 1)
  let M' : F → ℝ := Sum.elim M (fun jc => (R jc.2)^2)
  have hMzero (j : F) : 0 ≤ M' j := by
    cases j with
    | inl a => exact hM a
    | inr jc => exact sq_nonneg _
  have hb (i : I) := extra_budget (P i) (fun c => lo c i) D (hD i) M (hM' i) R (fun c => hBound c i)
  obtain ⟨ζ,μ,ν,hμ,hHaar,hν,hζ,hm⟩ :=
    hLim Q' P' D' (fun i => (hb i).1) M' hMzero (fun i => (hb i).2)
  refine ⟨H,T,hi,hCnt,ζ,μ,ν,hμ,hHaar,hν,hm,?_⟩
  intro s
  let r : ∀ i, H →+ Euc (ι i) := fun i =>
    { toFun := fun x => x.val i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact original_cylinder_limit s (U : Filter I) J r hi (fun i c => lo c i)
    (fun i c => v c i) hEq Q P ζ hζ

#print axioms exists_original_cylinder_model
end BKLMOriginalPhaseCylinderModel
