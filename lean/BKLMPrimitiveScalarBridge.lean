module

public import BKLMCanonicalLabeledPrimitives
public import BKLMCanonicalPhaseSplice

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMPrimitiveScalarBridge
open BKLMCanonicalLabeledPrimitives BKLMActualCountablePrimitives BKLMActualTensorRead
open BKLMCanonicalPrimitiveReadout BKLMExpressionClosure BKLMCountableExpression
open BKLMApproximantParts BKLMActualOrbitCovariance BKLMRolePolynomialPhase

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i, Euc (ω i) ≃ₗᵢ[ℝ] Euc (ω i))
variable (p : ℕ → Label ω)
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "γ" => fun i : ℕ => stdGaussian (V i)
abbrev Slot := (ℕ × ℕ) × Fin 3

def slotCode (d n : ℕ) (s : Fin 3) : ℕ := Encodable.encode (((d,n),s) : Slot)

def blockSeq (j : ℕ) (i : ℕ) (x : V i) : ℝ :=
  let s := (Encodable.decode (α := Slot) j).getD ((0,0),0)
  (BKLMCanonicalBlockArray.sequence U T (graded U p) ⟨s.1.1,s.1.2,s.2,0⟩ i).eval x

theorem blockSeq_eq (d n : ℕ) (s : Fin 3) (i : ℕ) (x : V i) :
    blockSeq U T p (slotCode d n s) i x =
      (BKLMCanonicalBlockArray.sequence U T (graded U p) ⟨d,n,s,0⟩ i).eval x := by
  unfold blockSeq slotCode
  rw [Encodable.encodek]
  rfl

theorem measurable_blockSeq (j i : ℕ) : Measurable (blockSeq U T p j i) :=
  (BKLMCanonicalBlockArray.sequence U T (graded U p)
    ⟨((Encodable.decode (α := Slot) j).getD ((0,0),0)).1.1,
      ((Encodable.decode (α := Slot) j).getD ((0,0),0)).1.2,
      ((Encodable.decode (α := Slot) j).getD ((0,0),0)).2, 0⟩ i).measurable_eval

def affine (d n : ℕ) (i : ℕ) (x : V i) : ℝ :=
  ∑ j : ReadIndex n, weight U T (graded U p) d n j *
    blockSeq U T p (slotCode d (toSlot n j).1 (toSlot n j).2) i x

theorem measurable_affine (d n i : ℕ) : Measurable (affine U T p d n i) :=
  Finset.measurable_sum _ fun _j _ => measurable_const.mul (measurable_blockSeq U T p _ _)

theorem approx_affine (d n : ℕ) :
    Approx (U : Filter ℕ) γ (blockSeq U T p) (affine U T p d n) := by
  apply approx_sum (measurable_blockSeq U T p) Finset.univ
  · intro j _ i
    exact (measurable_const (a := weight U T (graded U p) d n j)).mul (measurable_blockSeq U T p _ i)
  · intro j _
    let s := slotCode d (toSlot n j).1 (toSlot n j).2
    let A := BKLMCanonicalBlockArray.sequence U T (graded U p) ⟨d,(toSlot n j).1,(toSlot n j).2,0⟩
    obtain ⟨B,hB,hB'⟩ := BKLMCanonicalPhaseSplice.obsBound U T (graded U p)
      ⟨d,(toSlot n j).1,(toSlot n j).2,0⟩
    have eq (i : ℕ) : blockSeq U T p s i = (A i).eval := by
      funext x
      exact blockSeq_eq U T p _ _ _ _ _
    have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (∫ z, (A i).eval z ^ 2 ∂γ i) ≤ C := by
      let a := BKLMCanonicalBlockArray.target U T (graded U p) ⟨d,(toSlot n j).1,(toSlot n j).2,0⟩
      obtain ⟨C,hC⟩ := (BKLMActualGramModel.rep U a).property.1
      exact moment A ⟨max C 0,le_max_right _ _,fun i => (hC i).trans (le_max_left _ _)⟩
    obtain ⟨C,hC,hM⟩ := hC
    exact approx_const_mul (measurable_blockSeq U T p) (measurable_blockSeq U T p s)
      (fun i => by rw [eq i]; exact sq_read A i) hC
      (Eventually.of_forall fun i => by rw [eq i]; exact hM i)
      (Approx.coordinate s) _

theorem approx_positive_label (n d : ℕ) (hd : (p n).1 = d+1) :
    Approx (U : Filter ℕ) γ (blockSeq U T p) (value (p n)) := by
  have hAux (L : Label ω) (hL : L.1 = d+1) (i : ℕ) (x : V i) :
      (BKLMSequenceGramCore.concrete (BKLMActualGramModel.rep U
        (hL ▸ BKLMActualPrimitiveMarginals.asModel U L.2.val L.2.property)) i).eval x =
        value L i x := by
    rcases L with ⟨k,A,hA⟩
    change k = d+1 at hL
    subst k
    have he : BKLMSequenceGramCore.concrete
        (BKLMActualGramModel.rep U (BKLMActualPrimitiveMarginals.asModel U A hA)) i = A i :=
      Subtype.ext rfl
    rw [he]
    rfl
  have hrep (i : ℕ) (x : V i) :
      primitiveRead U (graded U p) d n i x = value (p n) i x := by
    unfold primitiveRead graded
    rw [dif_pos hd]
    exact hAux (p n) hd i x
  have h := actual_readout U T (graded U p) d n 0
  have hs : Tendsto (fun i => ∫ x, (value (p n) i x-affine U T p d n i x)^2 ∂γ i)
      (U : Filter ℕ) (𝓝 0) := by
    refine h.congr fun i => ?_
    let r := roleMap (BKLMWickGaugedRoleCovariance.rotation (T i) 0)
    have hm : MeasurePreserving r (stdGaussian (WithLp 2 (V i × V i))) (γ i) :=
      ⟨r.measurable,role_map_law _⟩
    have ht : Measurable (fun x => (value (p n) i x-affine U T p d n i x)^2) :=
      (((p n).2.val i).measurable_eval.sub (measurable_affine U T p d n i)).pow_const _
    rw [← hm.map_eq,integral_map hm.measurable.aemeasurable ht.aestronglyMeasurable]
    congr 1
    funext x
    simp only [hrep,affine,blockSeq_eq]
    rfl
  apply of_arbitrarily_close (measurable_blockSeq U T p) (measurable_read (p n).2.val)
  intro ε hε
  refine ⟨affine U T p d n,measurable_affine U T p d n,approx_affine U T p d n,?_⟩
  filter_upwards [hs.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with i hi
  apply err_lt_of_square i (measurable_read (p n).2.val i) (measurable_affine U T p d n i) _ hε hi
  have hu := ((p n).2.val i).memLp_eval
  have hv : MemLp (affine U T p d n i) 2 (γ i) := by
    apply memLp_finsetSum
    intro j _
    simp only [blockSeq_eq]
    exact ((BKLMCanonicalBlockArray.sequence U T (graded U p)
      ⟨d,(toSlot n j).1,(toSlot n j).2,0⟩ i).memLp_eval).const_mul _
  exact (hu.sub hv).integrable_sq

theorem approx_label (n : ℕ) :
    Approx (U : Filter ℕ) γ (blockSeq U T p) (value (p n)) := by
  rcases h : (p n).1 with _ | d
  · obtain ⟨A,hA⟩ : ∃ A : Seq (ω := ω) 0, Uniform A ∧ value (p n) = BKLMApproximantParts.read A := by
      rcases e : p n with ⟨k,A,ha⟩
      rw [e] at h
      change k = 0 at h
      subst k
      exact ⟨A,ha,rfl⟩
    obtain ⟨c,hc⟩ := grade_zero_limit U A hA.1
    apply of_arbitrarily_close (measurable_blockSeq U T p) (measurable_read (p n).2.val)
    intro ε hε
    refine ⟨fun _ _ => c,fun _ => measurable_const,approx_const c,?_⟩
    have ht := hc (fun _ => 0)
    filter_upwards [(Metric.tendsto_nhds.mp ht ε hε)] with i hi
    have he (x : V i) : value (p n) i x = (A i).eval 0 := by
      rw [hA.2]
      exact (eval_grade_zero (A i) x).trans (eval_grade_zero (A i) 0).symm
    simp only [Real.dist_eq] at hi
    unfold err
    change (∫ z, BKLMProductDisagreement.delta (value (p n) i z) c ∂γ i) < ε
    simp only [he,integral_const,probReal_univ,one_smul,BKLMProductDisagreement.delta]
    exact (min_le_right _ _).trans_lt hi
  · exact approx_positive_label U T p n d h

#print axioms approx_label
end BKLMPrimitiveScalarBridge
