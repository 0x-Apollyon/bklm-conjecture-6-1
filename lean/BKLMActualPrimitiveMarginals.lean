module

public import BKLMActualFiniteCovLimit
public import BKLMActualRoleBlocks

@[expose] public section


open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMActualPrimitiveMarginals
open BKLMActualTensorRead BKLMApproximantParts BKLMActualSplitSpan
open BKLMActualGramModel BKLMActualOrbitCovariance BKLMActualFiniteCovLimit
open BKLMWickGaugedRoleCovariance BKLMRolePolynomialPhase
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "W" => fun i => WithLp 2 (V i × V i)

def asModel {k : ℕ} (A : Seq (ω := ω) k) (hA : Uniform A) : Model U ω k :=
  ⟨fun i => (A i).val, by
    constructor
    · obtain ⟨C,_,hC⟩ := hA
      exact ⟨C,hC⟩
    · exact fun i => (A i).property⟩

variable (T : ∀ i : ℕ, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
variable (h3 : ∀ i x, (T i).symm ((T i).symm x) = T i x)
variable (hS : ∀ i x, x + (T i).symm x + T i x = 0)

include h3 hS in
theorem exists_entry_limit {k m : ℕ} (A : Seq (ω := ω) k) (B : Seq (ω := ω) m)
    (hA : Uniform A) (hB : Uniform B) (r l : Fin 3) :
    ∃ c : ℝ, Tendsto (fun i =>
      ∫ x : W i, (A i).eval (roleMap (rotation (T i) r) x) *
        (B i).eval (roleMap (rotation (T i) l) x) ∂stdGaussian (W i))
      (U : Filter ℕ) (𝓝 c) := by
  by_cases eq : k=m
  · subst m
    exact ⟨_, model_covariance U T h3 hS r l (asModel U A hA) (asModel U B hB)⟩
  · refine ⟨0, tendsto_const_nhds.congr fun i => ?_⟩
    exact (different_grade (T i) (h3 i) (hS i) r l eq (A i) (B i)).symm

include h3 hS in
/-- All finite positive-grade primitive marginals, in arbitrary mixed
grades and combinations of the actual three roles, converge on the same
ultrafilter to Gaussian laws with their true limiting covariances. -/
theorem mixed_role_marginal {J : Type*} [Fintype J] [DecidableEq J]
    (hU : (U : Filter ℕ) ≤ atTop)
    (d : J → ℕ) (A : (j : J) → Seq (ω := ω) (d j+1))
    (hu : ∀ j, Uniform (A j))
    (hA : ∀ j ε, 0 < ε → ∀ᶠ i in (U : Filter ℕ), FlatGood (d j+1) (A j i).val ε)
    (roles : J → Fin 3) :
    let Q i j := rotation (T i) (roles j)
    ∃ C : Matrix J J ℝ, C.PosSemidef ∧
      (∀ j l, Tendsto (fun i => entry d A Q i j l) (U : Filter ℕ) (𝓝 (C j l))) ∧
      Tendsto (BKLMActualFiniteRoleLaw.law d A Q) (U : Filter ℕ)
        (𝓝 (⟨multivariateGaussian (0 : EuclideanSpace ℝ J) C, inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ J))) := by
  dsimp only
  choose C hC using fun j l => exists_entry_limit U T h3 hS (A j) (A l) (hu j) (hu l) (roles j) (roles l)
  exact ⟨C, cov_posSemidef d A _ U C hC, hC, actual_from_covariance d A _ U hU hu hA C hC⟩

#print axioms mixed_role_marginal
end BKLMActualPrimitiveMarginals
