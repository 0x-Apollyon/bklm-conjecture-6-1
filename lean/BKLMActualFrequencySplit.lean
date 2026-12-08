module

public import BKLMCyclicFrequencyProjection

@[expose] public section


open Filter
namespace BKLMActualFrequencySplit

variable {I A : Type*} [Countable A] {E : I → Type*}
variable [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℚ (E i)]

def pointwise (J : ∀ i, E i →ₗ[ℚ] E i) : (∀ i, E i) →ₗ[ℚ] (∀ i, E i) where
  toFun x i := J i (x i)
  map_add' x y := funext fun i => map_add (J i) (x i) (y i)
  map_smul' c x := funext fun i => map_smul (J i) c (x i)

/-- Countable, exactly equivariant high directions in the actual sequence space. -/
theorem exists_actual_split (U : Ultrafilter I)
    (J : ∀ i, E i →ₗ[ℚ] E i) (hJ : ∀ i x, ‖J i x‖ = ‖x‖)
    (h3 : ∀ i x, J i (J i (J i x)) = x)
    (hS : ∀ i x, x + J i x + J i (J i x) = 0)
    (v : A → (∀ i, E i)) :
    ∃ H : Submodule ℚ (∀ i, E i), ∃ t : H →+ H, ∃ hi : A → H,
      ∃ lo : A → (∀ i, E i),
      Countable H ∧ (∀ x, t (t (t x)) = x) ∧ (∀ x, x + t x + t (t x) = 0) ∧
      (∀ x i, (t x : ∀ i, E i) i = J i (x.val i)) ∧
      (∀ x : H, x ≠ 0 → Tendsto (fun i => ‖x.val i‖) (U : Filter I) atTop) ∧
      (∀ a, ∃ R ≥ (0 : ℝ), ∀ i, ‖lo a i‖ ≤ R) ∧
      (∀ a, ∀ᶠ i in (U : Filter I), v a i = (hi a).val i + lo a i) := by
  classical
  let Jp := pointwise J
  let w : ℕ × A → (∀ i, E i) := fun p => (Jp^[p.1]) (v p.2)
  let V := Submodule.span ℚ (Set.range w)
  let B := BKLMFrequencySplit.bounded (K := ℚ) (E := E) (U : Filter I)
  have hV : ∀ x ∈ V, Jp x ∈ V := by
    intro x hx
    have hm : V ≤ V.comap Jp := by
      apply Submodule.span_le.2
      rintro _ ⟨⟨n,a⟩,rfl⟩
      change Jp ((Jp^[n]) (v a)) ∈ V
      rw [← Function.iterate_succ_apply' (⇑Jp) n (v a)]
      exact Submodule.subset_span ⟨(n+1,a),rfl⟩
    exact hm hx
  let T : V →ₗ[ℚ] V := Jp.restrict hV
  have hT (x : V) : T (T (T x)) = x := by
    apply Subtype.ext
    exact funext (fun i => h3 i (x.val i))
  let Bv := B.comap V.subtype
  have hB (x : V) (hx : x ∈ Bv) : T x ∈ Bv := by
    obtain ⟨R,hR⟩ := hx
    refine ⟨R, ?_⟩
    filter_upwards [hR] with i hi
    change ‖J i (x.val i)‖ ≤ R
    rwa [hJ]
  obtain ⟨P, hPb, hPId, hPT⟩ := BKLMCyclicFrequencyProjection.averaged_projection Bv T hT hB
  let H := P.ker.map V.subtype
  have hH : ∀ x ∈ H, Jp x ∈ H := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨T x, ?_, rfl⟩
    change P (T x) = 0
    rw [hPT, LinearMap.mem_ker.1 hx, map_zero]
  let t : H →+ H := (Jp.restrict hH).toAddMonoidHom
  have hv (a : A) : v a ∈ V := Submodule.subset_span ⟨(0,a),rfl⟩
  let vx (a : A) : V := ⟨v a, hv a⟩
  let hi (a : A) : H := ⟨((vx a - P (vx a)) : V).val, ⟨vx a - P (vx a), by
    change P (vx a - P (vx a)) = 0
    rw [map_sub, hPId _ (hPb _), sub_self], rfl⟩⟩
  have hf (a : A) : (P (vx a)).val ∈ B := hPb _
  choose lo hlo hEq using fun a => BKLMCyclicFrequencyProjection.clip U _ (hf a)
  refine ⟨H,t,hi,lo,?_,?_,?_,fun _ _ => rfl,?_,hlo,?_⟩
  · have : Countable V := inferInstanceAs (Countable (Submodule.span ℚ (Set.range w)))
    have hsub : H ≤ V := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    exact (Submodule.inclusion_injective hsub).countable
  · intro x
    apply Subtype.ext
    exact funext (fun i => h3 i (x.val i))
  · intro x
    apply Subtype.ext
    exact funext (fun i => hS i (x.val i))
  · intro x hx
    apply BKLMFrequencySplit.diverges_of_not_bounded (K := ℚ) U
    intro hxb
    obtain ⟨y,hy,heq⟩ := x.property
    have hyB : y ∈ Bv := by
      change y.val ∈ B
      rw [show y.val = x.val from heq]
      exact hxb
    have hy0 := (LinearMap.mem_ker.1 hy).symm.trans (hPId _ hyB)
    apply hx
    apply Subtype.ext
    rw [← show y.val = x.val from heq, ← hy0]
    rfl
  · intro a
    filter_upwards [hEq a] with i h
    rw [h]
    change v a i = (v a i - (P (vx a)).val i) + (P (vx a)).val i
    exact (sub_add_cancel _ _).symm

#print axioms exists_actual_split
end BKLMActualFrequencySplit
