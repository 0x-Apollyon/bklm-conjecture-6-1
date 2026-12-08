module

public import BKLMApproximantParts

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace BKLMActualReadRows
open BKLMActualTensorRead BKLMActualSplitSpan BKLMApproximantParts
open BKLMSymmetricSplitWitness BKLMSymmetricSplitProjection
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)]
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "γ" => fun i : ℕ => stdGaussian (V i)
local notation "H" => fun i k => EuclideanSpace ℝ (Fin k → ω i)

def seqCast {a b : ℕ} (h : a = b) (X : Seq (ω := ω) a) : Seq (ω := ω) b := h ▸ X

theorem read_cast {a b : ℕ} (h : a = b) (X : Seq (ω := ω) a) :
    read (seqCast h X) = read X := by cases h; rfl

theorem uniform_cast {a b : ℕ} (h : a = b) (X : Seq (ω := ω) a) (hX : Uniform X) :
    Uniform (seqCast h X) := by cases h; exact hX

structure Piece (k : ℕ) where
  a : ℕ
  b : ℕ
  ha : 0 < a
  hb : 0 < b
  eq : a+b=k
  left : Seq (ω := ω) a
  right : Seq (ω := ω) b
  hl : Uniform left
  hr : Uniform right
  child : (j : Fin (a+b)) → Seq (ω := ω) j
  hc : ∀ j, Uniform (child j)
  expansion : ∀ i, read (outerSeq left right) i =ᵐ[γ i]
    fun x => read left i x * read right i x - ∑ j, read (child j) i x

def Piece.result {k : ℕ} (P : Piece (ω := ω) k) : Seq (ω := ω) k :=
  seqCast P.eq (outerSeq P.left P.right)

theorem Piece.norm_le {k : ℕ} (P : Piece (ω := ω) k)
    (hA : ∀ i, normSq (P.left i).val.ofLp ≤ 1)
    (hB : ∀ i, normSq (P.right i).val.ofLp ≤ 1) : Uniform P.result := by
  apply uniform_cast _ _ ⟨1, zero_le_one, fun i => ?_⟩
  exact symOuter_norm_le _ _ (hA i) (hB i)

theorem generator_piece {k : ℕ} (G : TensorSeq (ι := ω) k)
    (hG : SplitGenerator k G) :
    ∃ P : Piece (ω := ω) k, Uniform P.result ∧ ∀ i, (P.result i).val = G i := by
  obtain ⟨a,b,ha,hb,h,v,u,hvu,hG⟩ := hG
  let A : Seq (ω := ω) a := fun i => ⟨WithLp.toLp 2 (v i), (hvu i).1⟩
  let B : Seq (ω := ω) b := fun i => ⟨WithLp.toLp 2 (u i), (hvu i).2.1⟩
  have hnA (i : ℕ) : normSq (A i).val.ofLp ≤ 1 := (hvu i).2.2.1
  have hnB (i : ℕ) : normSq (B i).val.ofLp ≤ 1 := (hvu i).2.2.2
  have hf (c : ℕ) (T : Seq (ω := ω) c) (hT : ∀ i, normSq (T i).val.ofLp ≤ 1) :
      Uniform T := by
    refine ⟨1, zero_le_one, fun i => ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [normSq, one_pow] using hT i
  obtain ⟨C,hC,hE⟩ := outer_children A B (hf _ _ hnA) (hf _ _ hnB)
  let P : Piece (ω := ω) k := ⟨a,b,ha,hb,h,A,B,hf _ _ hnA,hf _ _ hnB,C,hC,hE⟩
  refine ⟨P, P.norm_le hnA hnB, fun i => ?_⟩
  rw [hG i]
  change (seqCast h (outerSeq A B) i).val = castH h (symOuter (v i) (u i))
  subst k
  rfl

structure Row {k : ℕ} (R : Seq (ω := ω) k) where
  size : ℕ
  piece : Fin size → Piece (ω := ω) k
  coef : Fin size → ℝ
  bound : ∀ j, Uniform (piece j).result
  total : Seq (ω := ω) k
  expansion : ∀ i, read total i =ᵐ[γ i] fun x =>
    read R i x + ∑ j, coef j * read (piece j).result i x

theorem make_row {k : ℕ} (R : Seq (ω := ω) k) (P : splitSpan (ι := ω) k) :
    ∃ w : Row R, ∀ i, (w.total i).val = (R i).val + P.val i := by
  obtain ⟨c, hc⟩ := splitSpan_finite P
  classical
  choose f hf he using fun j : c.support => generator_piece j.val.val j.val.property
  let e := (Fintype.equivFin c.support).symm
  let W : Seq (ω := ω) k := fun i =>
    ⟨(R i).val + P.val i, (symmetric k).add_mem (fun j => (R j).property)
      (splitSpan_symmetric k P.property) i⟩
  refine ⟨⟨Fintype.card c.support, f ∘ e, fun j => c (e j).val, fun j => hf (e j), W, ?_⟩,
    fun _ => rfl⟩
  intro i
  let T : (Unit ⊕ Fin (Fintype.card c.support)) → ST (ι := ω i) k :=
    Sum.elim (fun _ => R i) (fun j => ((f (e j)).result i))
  let b : (Unit ⊕ Fin (Fintype.card c.support)) → ℝ := Sum.elim (fun _ => 1) (fun j => c (e j).val)
  have hW : (W i).val = ∑ j, b j • (T j).val := by
    simp only [W, Fintype.sum_sum_type, T, b, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, one_smul, he]
    congr 1
    rw [hc i]
    rw [← Finset.sum_attach]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  filter_upwards [BKLMActualWickLinear.eval_ae_sum (W i) T b hW] with x hx
  simpa only [BKLMApproximantParts.read, Fintype.sum_sum_type, T, b, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, one_mul,
    Function.comp_apply] using hx

#print axioms generator_piece
#print axioms make_row
end BKLMActualReadRows
