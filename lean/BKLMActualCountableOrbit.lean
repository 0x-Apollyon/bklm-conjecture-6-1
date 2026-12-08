module

public import BKLMActualGramModel
public import BKLMFlatLinearClosure
public import BKLMOrbitBlockSubmodule

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMActualCountableOrbit
open BKLMActualGramModel BKLMFlatLinearClosure BKLMSequenceGramCore
open BKLMActualTensorRead BKLMActualSplitSpan BKLMApproximantParts
open BKLMOrbitCountable BKLMOrbitOptionalProjection BKLMOrbitSubtract
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] (U : Ultrafilter ℕ) {k : ℕ}
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "γ" => fun i : ℕ => stdGaussian (V i)
local notation "eval" => fun (a : Model U ω k) => BKLMApproximantParts.read (concrete (rep U a))

def smallModel : Submodule ℝ (Model U ω k) where
  carrier := {a | Small U (rep U a).val}
  zero_mem' := small_zero U k
  add_mem' ha hb := Small.add ha hb
  smul_mem' t _ ha := Small.smul ha t

theorem model_diff_wick (a b : Model U ω k) (h : ‖a-b‖ = 0) :
    Tendsto (fun i => ∫ x, (eval a i x - eval b i x)^2 ∂γ i) (U : Filter ℕ) (𝓝 0) := by
  have H := (model_null_tendsto U (a-b) h).const_mul (k.factorial : ℝ)
  rw [mul_zero] at H
  refine H.congr ?_
  intro i
  exact (ST.eval_diff_sq (concrete (rep U a) i) (concrete (rep U b) i)).symm

variable [∀ i, DecidableEq (ω i)]
variable (Q : ∀ i : ℕ, EuclideanSpace ℝ (ω i) →ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))

theorem rotate_small (a : Model U ω k) (ha : a ∈ smallModel U) :
    rotate U Q a ∈ smallModel U := by
  change Small U (rep U a).val at ha
  intro ε hε
  filter_upwards [ha ε hε] with i hi
  have hf : FlatGood (ι := fun _ : Unit => ω i) (i := ()) k ((rep U a).val i) ε := by
    intro j hj hr
    exact hi j hj hr
  have h := BKLMActualOrbitRotation.act_flat (Q i) _ ((rep U a).property.2 i) hf
  intro j hj hr
  exact h j hj hr

/-- The actual sequence-level orbit innovations give orthogonal countable
primitive blocks in every fixed grade, with exact rotation on each block. -/
theorem actual_blocks (h3 : ∀ (i : ℕ) (x : EuclideanSpace ℝ (ω i)), Q i (Q i (Q i x)) = x)
    (a : ℕ → Model U ω k) (ha : ∀ j, a j ∈ smallModel U) :
    let R := rotate U Q
    let b := blocks R a
    (∀ n s, b n s ∈ smallModel U) ∧
    (∀ n, OptionalOrtho (initialSlots R a n)) ∧
    (∀ n s, R (b n s) = ∑ t, turn s t • b n t) ∧
    (∀ n, let v := innovation (initialSlots R a n) (a n)
      let w := project (initialSlots R a n) (a n) +
        (‖BKLMOrbitInnovation.fixed R v‖ • b n 0 + ‖BKLMOrbitInnovation.moving R v‖ • b n 1)
      Tendsto (fun i => ∫ x, (eval (a n) i x - eval w i x)^2 ∂γ i) (U : Filter ℕ) (𝓝 0)) := by
  dsimp only
  have hc := rotate_cube U Q (k := k) h3
  have hi := rotate_gram U Q (k := k)
  refine ⟨BKLMOrbitBlockSubmodule.blocks_mem (smallModel U) (rotate U Q)
      (rotate_small U Q) a ha, prefix_optional (rotate U Q) a hc hi,
    blocks_turn (rotate U Q) a hc, ?_⟩
  intro n
  exact model_diff_wick U _ _ (original_readout (rotate U Q) a n)

#print axioms model_diff_wick
#print axioms actual_blocks
end BKLMActualCountableOrbit
