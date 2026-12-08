module

public import BKLMPrimitiveGram

@[expose] public section


open Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMSequenceGramCore
open BKLMActualSplitSpan BKLMActualTensorRead BKLMApproximantParts BKLMPrimitiveGram
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] {k : ℕ}
local notation "H" => fun i => EuclideanSpace ℝ (Fin k → ω i)

abbrev Space (ω : ℕ → Type*) [∀ i, Fintype (ω i)] (k : ℕ) :=
  ↥(bounded (ι := ω) k ⊓ symmetric k)

def concrete (a : Space ω k) : Seq (ω := ω) k := fun i => ⟨a.val i, a.property.2 i⟩

theorem concrete_uniform (a : Space ω k) : Uniform (concrete a) := by
  obtain ⟨B, hB⟩ := a.property.1
  exact ⟨max 0 B, le_max_left _ _, fun i => (hB i).trans (le_max_right _ _)⟩

def gram (U : Ultrafilter ℕ) (a b : Space ω k) : ℝ :=
  (exists_inner_limit U (concrete a) (concrete b) (concrete_uniform a) (concrete_uniform b)).choose

theorem tendsto_gram (U : Ultrafilter ℕ) (a b : Space ω k) :
    Tendsto (fun i => ⟪a.val i, b.val i⟫) (U : Filter ℕ) (𝓝 (gram U a b)) :=
  (exists_inner_limit U (concrete a) (concrete b) (concrete_uniform a) (concrete_uniform b)).choose_spec

@[instance_reducible]
def core (U : Ultrafilter ℕ) : PreInnerProductSpace.Core ℝ (Space ω k) where
  inner := gram U
  conj_inner_symm a b := by
    change gram U b a = gram U a b
    exact tendsto_nhds_unique ((tendsto_gram U b a).congr fun i => real_inner_comm ..)
      (tendsto_gram U a b)
  re_inner_nonneg a := ge_of_tendsto (tendsto_gram U a a)
    (Eventually.of_forall fun _ => real_inner_self_nonneg)
  add_left a b c := by
    have h := (tendsto_gram U a c).add (tendsto_gram U b c)
    exact tendsto_nhds_unique (tendsto_gram U (a+b) c)
      (h.congr fun i => (inner_add_left (a.val i) (b.val i) (c.val i)).symm)
  smul_left a b r := by
    have h := (tendsto_gram U a b).const_mul r
    exact tendsto_nhds_unique (tendsto_gram U (r • a) b)
      (h.congr fun i => (real_inner_smul_left (a.val i) (b.val i) r).symm)

/-- A coordinatewise linear isometry that preserves symmetric tensors. -/
def lift (R : ∀ i, H i →ₗᵢ[ℝ] H i)
    (hR : ∀ i (x : H i), BKLMSymmetricSplitWitness.Sym x.ofLp →
      BKLMSymmetricSplitWitness.Sym (R i x).ofLp) :
    Space ω k →ₗ[ℝ] Space ω k where
  toFun a := ⟨fun i => R i (a.val i), by
    constructor
    · obtain ⟨B, hB⟩ := a.property.1
      exact ⟨B, fun i => by simpa only [LinearIsometry.norm_map] using hB i⟩
    · exact fun i => hR i _ (a.property.2 i)⟩
  map_add' a b := Subtype.ext (funext fun i => (R i).map_add _ _)
  map_smul' c a := Subtype.ext (funext fun i => (R i).map_smul _ _)

set_option maxHeartbeats 2000000 in
theorem gram_lift (U : Ultrafilter ℕ) (R : ∀ i, H i →ₗᵢ[ℝ] H i)
    (hR : ∀ i (x : H i), BKLMSymmetricSplitWitness.Sym x.ofLp →
      BKLMSymmetricSplitWitness.Sym (R i x).ofLp) (a b : Space ω k) :
    gram U (lift R hR a) (lift R hR b) = gram U a b :=
  tendsto_nhds_unique ((tendsto_gram U (lift R hR a) (lift R hR b)).congr fun i => (R i).inner_map_map (a.val i) (b.val i))
    (tendsto_gram U a b)

theorem lift_cube (R : ∀ i, H i →ₗᵢ[ℝ] H i)
    (hR : ∀ i (x : H i), BKLMSymmetricSplitWitness.Sym x.ofLp →
      BKLMSymmetricSplitWitness.Sym (R i x).ofLp)
    (h3 : ∀ i x, R i (R i (R i x)) = x) (a : Space ω k) :
    lift R hR (lift R hR (lift R hR a)) = a :=
  Subtype.ext (funext fun i => h3 i (a.val i))

#print axioms core
#print axioms gram_lift
#print axioms lift_cube
end BKLMSequenceGramCore
