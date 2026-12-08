module

public import BKLMFeatureWickSequence
public import BKLMPrimitiveScalarBridge
public import BKLMApproxTightExpression

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMPolynomialBlockApprox

open BKLMFiniteSeedUpdate BKLMPrimitiveScalarBridge BKLMActualCountablePrimitives
open BKLMCountableExpression BKLMExpressionClosure BKLMApproximantParts
open BKLMApproxTightExpression BKLMRolePolynomialPhase BKLMActualTensorRead

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "γ" => fun i : ℕ => stdGaussian (V i)

def zeroLabel : Label ω := ⟨0, ⟨fun _ => ⟨0,fun _ _ => rfl⟩,
  ⟨0,le_rfl,fun _ => by simp⟩⟩⟩

theorem approximate_polynomials (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (T : ∀ i, Euc (ω i) ≃ₗᵢ[ℝ] Euc (ω i))
    (p : ℕ → ∀ i, MvPolynomial (ω i) ℂ) (D : ℕ → ℕ) (B : ℕ → ℝ)
    (hp : ∀ n i, degreeWitness (D n) (p n i)) (hB : ∀ n i, energy (p n i) ≤ B n)
    (R : ℕ → ℂ →ₗ[ℝ] ℝ) (hR : ∀ n z, |R n z| ≤ ‖z‖) :
    ∃ q : ℕ → Label ω,
      (∀ j ε, 0 < ε → ∀ᶠ i in (U : Filter ℕ),
        BKLMActualSplitSpan.FlatGood (q j).1 ((q j).2.val i).val ε) ∧
      ∀ n, Approx (U : Filter ℕ) γ (blockSeq U T q)
        (fun i x => R n (polynomialValue (p n i) x)) := by
  classical
  have h (n : ℕ) := BKLMFeatureWickSequence.tensor_sequences (D n) (p n) (hp n) (B n) (hB n) (R n) (hR n)
  choose A hD hEval using h
  let S := Σ n, Fin (D n)
  let src : ℕ → Label ω := fun m => ((Encodable.decode (α := S) m).map (fun i => A i.1 i.2)).getD zeroLabel
  obtain ⟨q,hflat,happrox⟩ := actual_labeled_primitives U hU src
  refine ⟨q,hflat,?_⟩
  have hmq (n i : ℕ) : Measurable (value (q n) i) := measurable_read (q n).2.val i
  have hT (n : ℕ) : Tight (U : Filter ℕ) γ (value (q n)) := by
    obtain ⟨B,hB,hb⟩ := moment (q n).2.val (q n).2.property
    exact tight_of_sq (hmq n) (sq_read (q n).2.val) hB (Eventually.of_forall hb)
  have hr (j : S) : Approx (U : Filter ℕ) γ (blockSeq U T q) (value (A j.1 j.2)) := by
    have hh := happrox (Encodable.encode j)
    change Approx (U : Filter ℕ) γ (fun j => value (q j)) (value (src (Encodable.encode j))) at hh
    have eq : src (Encodable.encode j) = A j.1 j.2 := by
      dsimp only [src]
      rw [Encodable.encodek]
      rfl
    rw [eq] at hh
    exact approx_trans (measurable_blockSeq U T q) hmq hT
      (approx_label U T q) (measurable_read (A j.1 j.2).2.val) hh
  intro n
  apply approx_of_ae (x := fun i z => ∑ k : Fin (D n), value (A n k) i z)
    (fun i => (hEval n i).mono fun z hz => hz.symm)
  apply approx_sum (measurable_blockSeq U T q) Finset.univ
  · exact fun k _ => measurable_read (A n k).2.val
  · exact fun k _ => hr ⟨n,k⟩

#print axioms approximate_polynomials
end BKLMPolynomialBlockApprox
