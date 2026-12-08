module

public import BKLMCanonicalPrimitiveReadout
public import BKLMActualCountablePrimitives

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMCanonicalLabeledPrimitives
open BKLMActualCountablePrimitives BKLMActualPrimitiveMarginals BKLMActualGramModel
open BKLMActualCountableOrbit BKLMActualTensorRead BKLMApproximantParts
open BKLMCanonicalPrimitiveReadout BKLMFlatLinearClosure BKLMSequenceGramCore
open BKLMActualSplitSpan BKLMWickPureTensor BKLMWickDirectionalGram

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ) (p : ℕ → Label ω)

/-- Separate grades without changing the index of any selected primitive.
Unused coordinates are zero and so add no new observation. -/
def graded (d j : ℕ) : Model U ω (d+1) :=
  if h : (p j).1 = d+1 then h ▸ asModel U (p j).2.val (p j).2.property else 0

omit [∀ i, DecidableEq (ω i)] in
theorem cast_small {d e : ℕ} (h : d=e) (z : Model U ω d)
    (hz : z ∈ smallModel U) : (h ▸ z : Model U ω e) ∈ smallModel U := by
  subst e
  exact hz

omit [∀ i, DecidableEq (ω i)] in
theorem graded_small
    (hp : ∀ j ε, 0 < ε → ∀ᶠ i in (U : Filter ℕ),
      FlatGood (p j).1 ((p j).2.val i).val ε) (d j : ℕ) :
    graded U p d j ∈ smallModel U := by
  unfold graded
  split
  · rename_i h
    exact cast_small U h _ (hp j)
  · exact (smallModel U).zero_mem

omit [∀ i, DecidableEq (ω i)] in
theorem eval_grade_zero (A : ST (ι := ω i) 0) (x : EuclideanSpace ℝ (ω i)) :
    A.eval x = A.val (fun k => Fin.elim0 k) := by
  have h := congrFun A.tensor_eq (fun k : Fin 0 => Fin.elim0 k)
  unfold ST.eval wick BKLMWickPureTensor.tensor at *
  simpa [dir_zero, BKLMWickPureTensor.power] using h

omit [∀ i, DecidableEq (ω i)] in
theorem grade_zero_limit (A : Seq (ω := ω) 0) (hA : Uniform A) :
    ∃ c : ℝ, ∀ x : ∀ i, EuclideanSpace ℝ (ω i),
      Tendsto (fun i => (A i).eval (x i)) (U : Filter ℕ) (𝓝 c) := by
  let f (i : ℕ) : ℝ := (A i).val (fun k => Fin.elim0 k)
  obtain ⟨C,hC,hAc⟩ := hA
  have hf (i) : ‖f i‖ ≤ C := (PiLp.norm_apply_le ((A i).val) _).trans (hAc i)
  have he : Set.Icc (-C) C ∈ U.map f := by
    change ∀ᶠ i in (U : Filter ℕ), f i ∈ Set.Icc (-C) C
    exact Eventually.of_forall fun i => abs_le.mp (by simpa [Real.norm_eq_abs] using hf i)
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) he
  have hh : Tendsto f (U : Filter ℕ) (𝓝 c) := hc
  refine ⟨c,fun x => ?_⟩
  exact hh.congr fun i => (eval_grade_zero (A i) (x i)).symm

#print axioms graded_small
#print axioms grade_zero_limit
end BKLMCanonicalLabeledPrimitives
