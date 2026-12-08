module

public import BKLMCompat
public import BKLMCanonicalSeedBlocks
public import BKLMCanonicalBlockArray

@[expose] public section


open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology
noncomputable section
namespace BKLMCanonicalBlockBridge
open BKLMCanonicalBlockArray BKLMCanonicalSeedBlocks
open BKLMActualGramModel BKLMActualCountableOrbit BKLMWickGaugedRoleCovariance

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i : ℕ, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
variable (h3 : ∀ i x, (T i).symm ((T i).symm x) = T i x)
variable (hS : ∀ i x, x + (T i).symm x + T i x = 0)
variable (a : ∀ d : ℕ, ℕ → Model U ω (d+1))
variable {Seed : Type*} [Fintype Seed] [DecidableEq Seed]

def label (j : Index) : ℕ × ℕ := (j.grade,j.block)

include h3 hS in
/-- It suffices to check one-block Gram formulas: every finite combination
of actual Wick block coordinates then converges along the same filter to
the literal countable independent seed model. -/
theorem from_one_block {J : Type*} [Fintype J] [DecidableEq J]
    (q : J → Index) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : ∀ d j, a d j ∈ smallModel U) (c : Index → Seed → ℝ)
    (hc : ∀ j l : Index, label j = label l →
      (∑ i, c j i * c l i) = predicted U T a j l) :
    let obs := probe (label ∘ q) (c ∘ q)
    let γ := Measure.infinitePi (fun _ : (ℕ × ℕ) × Seed => gaussianReal 0 1)
    let m : ProbabilityMeasure (EuclideanSpace ℝ J) :=
      ⟨γ.map obs, Measure.isProbabilityMeasure_map (show Measurable obs from by
        unfold obs probe
        apply (WithLp.measurable_toLp 2 (J → ℝ)).comp
        fun_prop).aemeasurable⟩
    Tendsto (BKLMActualFiniteRoleLaw.law (fun j => (q j).grade)
      (fun j => sequence U T a (q j)) (fun i j => rotation (T i) (q j).role))
      (U : Filter ℕ) (𝓝 m) := by
  dsimp only
  have H := finite_block_law U T h3 hS a q hU ha
  convert H using 2
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk, countable_block_law]
  congr 1
  ext j l
  change (if label (q j) = label (q l) then ∑ i, c (q j) i * c (q l) i else 0) = predicted U T a (q j) (q l)
  split
  · exact hc _ _ ‹_›
  · unfold predicted
    rw [if_neg]
    intro h
    exact ‹label (q j) ≠ label (q l)› (Prod.ext h.1 h.2)

#print axioms from_one_block
end BKLMCanonicalBlockBridge
