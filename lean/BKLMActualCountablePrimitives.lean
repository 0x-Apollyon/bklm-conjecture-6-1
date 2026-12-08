module

public import BKLMActualReadRows

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace BKLMActualCountablePrimitives
open BKLMActualTensorRead BKLMApproximantParts BKLMActualReadRows
open BKLMCountableExpression BKLMExpressionClosure BKLMActualSplitSpan
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)]
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "γ" => fun i : ℕ => stdGaussian (V i)
local notation "WRead" => BKLMApproximantParts.read
abbrev Label (ω : ℕ → Type*) [∀ i, Fintype (ω i)] :=
  Σ k : ℕ, {A : Seq (ω := ω) k // Uniform A}

def value (X : Label ω) : Obs V := WRead X.2.val

def primitive (U : Ultrafilter ℕ) (x : Obs V) : Prop :=
  ∃ A : Label ω, x = value A ∧ ∀ ε > (0 : ℝ), ∀ᶠ i in (U : Filter ℕ),
    FlatGood A.1 (A.2.val i).val ε

theorem primitive_measurable {U : Ultrafilter ℕ} {x : Obs V} (h : primitive U x) :
    ∀ i, Measurable (x i) := by
  obtain ⟨A, rfl, _⟩ := h
  exact measurable_read _

abbrev PieceSlot {k : ℕ} (P : Piece (ω := ω) k) :=
  (Unit ⊕ Unit) ⊕ Fin (P.a+P.b)

instance {k : ℕ} (P : Piece (ω := ω) k) : Fintype (PieceSlot P) :=
  inferInstanceAs (Fintype ((Unit ⊕ Unit) ⊕ Fin (P.a+P.b)))

def pieceChild {k : ℕ} (P : Piece (ω := ω) k) : PieceSlot P → Label ω
  | .inl (.inl _) => ⟨P.a, P.left, P.hl⟩
  | .inl (.inr _) => ⟨P.b, P.right, P.hr⟩
  | .inr j => ⟨j, P.child j, P.hc j⟩

theorem child_grade {k : ℕ} (P : Piece (ω := ω) k) (s : PieceSlot P) :
    (pieceChild P s).1 < k := by
  have he := P.eq
  have ha := P.ha
  have hb := P.hb
  rcases s with (s | s) | s
  · change P.a < k; omega
  · change P.b < k; omega
  · have ht := s.isLt
    exact ht.trans_le (le_of_eq he)

theorem piece_approx {U : Filter ℕ} {p : ℕ → Obs V} (hp : ∀ j i, Measurable (p j i))
    {k : ℕ} (P : Piece (ω := ω) k)
    (h : ∀ s : PieceSlot P, Approx U γ p (value (pieceChild P s))) :
    Approx U γ p (WRead P.result) := by
  rw [Piece.result, read_cast]
  exact approx_outer hp P.left P.right P.hl P.hr P.child P.hc P.expansion
    (h (.inl (.inl ()))) (h (.inl (.inr ()))) (fun j => h (.inr j))

theorem row_approx {U : Filter ℕ} {p : ℕ → Obs V}
    (hp : ∀ j i, Measurable (p j i)) {k : ℕ} {R : Seq (ω := ω) k} (w : Row R)
    (hR : Approx U γ p (WRead R))
    (h : ∀ j (s : PieceSlot (w.piece j)), Approx U γ p (value (pieceChild (w.piece j) s))) :
    Approx U γ p (WRead w.total) := by
  have hmeas (j : Fin w.size) (i : ℕ) :
      Measurable (fun x => w.coef j * WRead (w.piece j).result i x) :=
    measurable_const.mul (measurable_read _ i)
  have hs j : Approx U γ p (fun i x => w.coef j * WRead (w.piece j).result i x) := by
    obtain ⟨T, hT, ht⟩ := moment _ (w.bound j)
    exact approx_const_mul hp (measurable_read _) (sq_read _) hT
      (Eventually.of_forall ht) (piece_approx hp (w.piece j) (h j)) _
  have hsum := approx_sum hp Finset.univ _ (fun j _ => hmeas j) (fun j _ => hs j)
  exact approx_of_ae (fun i => (w.expansion i).symm)
    (Approx.add hp (measurable_read R) (fun i => Finset.measurable_sum _ (fun j _ => hmeas j i)) hR hsum)

theorem label_rows (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (X : Label ω) :
    ∃ R : Label ω, ∃ _h : R.1 = X.1, primitive U (value R) ∧
      ∀ m : ℕ, ∃ w : Row R.2.val,
        ∀ᶠ i in (U : Filter ℕ), err γ (value X) (WRead w.total) i < 1/(m+1 : ℝ) := by
  rcases X with ⟨k, A, hA⟩
  let f := fun i => (A i).val
  have hf : f ∈ bounded k := by
    obtain ⟨B, _, hB⟩ := hA
    exact ⟨B, hB⟩
  have hs : f ∈ symmetric k := fun i => (A i).property
  obtain ⟨r, hr, hRs, hflat, happ⟩ := actual_read_rows U hU k f hf hs
  let R : Seq (ω := ω) k := fun i => ⟨r i, hRs i⟩
  have hRu : Uniform R := by
    obtain ⟨B, hB⟩ := hr
    exact ⟨max B 0, le_max_right _ _, fun i => (hB i).trans (le_max_left _ _)⟩
  refine ⟨⟨k,R,hRu⟩, rfl, ⟨⟨k,R,hRu⟩, rfl, hflat⟩, ?_⟩
  intro m
  obtain ⟨P,hP⟩ := happ (1/(m+1 : ℝ)) (by positivity)
  obtain ⟨w,hw⟩ := make_row R P
  refine ⟨w, hP.mono fun i hi => ?_⟩
  have he : w.total i = (⟨r i + P.val i, (symmetric k).add_mem hRs
    (splitSpan_symmetric k P.property) i⟩ : ST k) := Subtype.ext (hw i)
  change err γ (WRead A) (WRead w.total) i < 1/(m+1 : ℝ)
  have eq : WRead w.total i = ST.eval (⟨r i + P.val i, (symmetric k).add_mem hRs
    (splitSpan_symmetric k P.property) i⟩ : ST k) := congrArg ST.eval he
  change (∫ z, BKLMProductDisagreement.delta (WRead A i z) (WRead w.total i z) ∂γ i) <
    1/(m+1 : ℝ)
  rw [eq]
  exact hi

/-- Actual bounded Wick observations of arbitrary finite grades select one
countable primitive family, without changing the ultrafilter. -/
theorem actual_countable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (observed : ℕ → Label ω) :
    ∃ p : ℕ → Obs V, (∀ j, primitive U (p j)) ∧
      ∀ j, Approx (U : Filter ℕ) γ p (value (observed j)) := by
  classical
  choose R hgrad hr hrows using fun X : Label ω => label_rows U hU X
  choose rows hrows using hrows
  let Slots (X : Label ω) :=
    Σ m : ℕ, Σ j : Fin (rows X m).size, PieceSlot ((rows X m).piece j)
  let enc (X : Label ω) : Encodable (Slots X) := by
    exact Encodable.ofCountable _
  let select (X : Label ω) (s : Slots X) := pieceChild ((rows X s.1).piece s.2.1) s.2.2
  let child (X : Label ω) (j : ℕ) : Option (Label ω) :=
    (@Encodable.decode _ (enc X) j).map (select X)
  apply graded_observations value (primitive (ω := ω) U) _ observed
  apply graded_family (fun X : Label ω => X.1) value (primitive U) (fun X => value (R X))
    hr child
  · intro X j Y hY
    cases hs : @Encodable.decode _ (enc X) j with
    | none => simp [child, hs] at hY
    | some s =>
      have he : select X s = Y := by simpa [child, hs] using hY
      rw [← he, ← hgrad X]
      exact child_grade _ _
  · intro X p hp hR hchild
    change Approx (U : Filter ℕ) γ p (WRead X.2.val)
    apply of_arbitrarily_close (U := (U : Filter ℕ)) (μ := γ) (p := p)
      (fun j => primitive_measurable (U := U) (hp j)) (measurable_read X.2.val)
    intro ε hε
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
    let w := rows X m
    refine ⟨WRead w.total, measurable_read _, row_approx (p := p) (fun j => primitive_measurable (U := U) (hp j))
      w hR ?_, (hrows X m).mono fun i hi => hi.trans hm⟩
    intro j s
    let S : Slots X := ⟨m,j,s⟩
    apply hchild (@Encodable.encode _ (enc X) S)
    simp [child, Encodable.encodek, select, S, w]

theorem actual_labeled_primitives (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (observed : ℕ → Label ω) :
    ∃ p : ℕ → Label ω,
      (∀ j ε, 0 < ε → ∀ᶠ i in (U : Filter ℕ),
        FlatGood (p j).1 ((p j).2.val i).val ε) ∧
      ∀ j, Approx (U : Filter ℕ) γ (fun j => value (p j)) (value (observed j)) := by
  obtain ⟨p, hp, ha⟩ := actual_countable U hU observed
  choose q hq hflat using hp
  refine ⟨q, hflat, ?_⟩
  have eq : (fun j => value (q j)) = p := funext fun j => (hq j).symm
  rwa [eq]

#print axioms actual_countable
#print axioms actual_labeled_primitives
end BKLMActualCountablePrimitives
