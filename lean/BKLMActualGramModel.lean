module

public import BKLMActualOrbitRotation
public import BKLMOrbitSubtract

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMActualGramModel
open BKLMSequenceGramCore BKLMActualOrbitRotation BKLMActualTensorRead
open BKLMApproximantParts BKLMActualSplitSpan
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] (U : Ultrafilter ℕ) {k : ℕ}
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "γ" => fun i : ℕ => stdGaussian (V i)

/-- Keep the actual representatives, equipping them with the limiting
Gram seminorm, not an ultrapower completion. -/
def Model (_ : Ultrafilter ℕ) (ω : ℕ → Type*) [∀ i, Fintype (ω i)] (k : ℕ) :=
  Space ω k

instance : SeminormedAddCommGroup (Model U ω k) := by
  change SeminormedAddCommGroup (Space ω k)
  letI : PreInnerProductSpace.Core ℝ (Space ω k) := core U
  exact InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (Model U ω k) :=
  InnerProductSpace.ofCore (core (ω := ω) (k := k) U)

def rep (a : Model U ω k) : Space ω k := a

theorem model_inner (a b : Model U ω k) : ⟪a,b⟫ = gram U (rep U a) (rep U b) := rfl

theorem model_norm_sq (a : Model U ω k) :
    ‖a‖^2 = gram U (rep U a) (rep U a) := (real_inner_self_eq_norm_sq a).symm

theorem model_null_tendsto (a : Model U ω k) (h : ‖a‖ = 0) :
    Tendsto (fun i => ‖(rep U a).val i‖^2) (U : Filter ℕ) (𝓝 0) := by
  have H := tendsto_gram U (rep U a) (rep U a)
  simp only [real_inner_self_eq_norm_sq, ← model_norm_sq, h, zero_pow (by norm_num : 2 ≠ 0)] at H
  exact H

/-- A zero vector in the limiting Gram seminorm has vanishing actual
Wick second moment on the same ultrafilter. -/
theorem model_null_wick (a : Model U ω k) (h : ‖a‖ = 0) :
    Tendsto (fun i => ∫ x, (BKLMApproximantParts.read (concrete (rep U a)) i x)^2 ∂γ i)
      (U : Filter ℕ) (𝓝 0) := by
  have H := (model_null_tendsto U a h).const_mul (k.factorial : ℝ)
  rw [mul_zero] at H
  refine H.congr ?_
  intro i
  exact ((concrete (rep U a) i).eval_sq).symm

variable [∀ i, DecidableEq (ω i)]
variable (Q : ∀ i : ℕ, EuclideanSpace ℝ (ω i) →ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))

include Q
def rotate : Model U ω k →ₗ[ℝ] Model U ω k :=
  lift (fun i => act (Q i) k) (fun i => act_sym (Q i) k)

theorem rotate_gram (a b : Model U ω k) :
    ⟪rotate U Q a, rotate U Q b⟫ = ⟪a,b⟫ :=
  gram_lift U (fun i => act (Q i) k) (fun i => act_sym (Q i) k) (rep U a) (rep U b)

theorem rotate_cube (h3 : ∀ (i : ℕ) (x : EuclideanSpace ℝ (ω i)), Q i (Q i (Q i x)) = x) (a : Model U ω k) :
    rotate U Q (rotate U Q (rotate U Q a)) = a := by
  apply Subtype.ext
  funext i
  exact act_cube (Q i) k _ ((rep U a).property.2 i) (h3 i)

#print axioms model_null_wick
#print axioms rotate_gram
#print axioms rotate_cube
end BKLMActualGramModel
