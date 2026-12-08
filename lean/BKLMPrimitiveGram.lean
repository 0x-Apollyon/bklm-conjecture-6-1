module

public import BKLMActualCountablePrimitives

@[expose] public section


open Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMPrimitiveGram
open BKLMActualTensorRead BKLMApproximantParts
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)]
variable {k : ℕ} {J : Type*}

theorem exists_inner_limit (U : Ultrafilter ℕ) (A B : Seq (ω := ω) k)
    (hA : Uniform A) (hB : Uniform B) :
    ∃ c : ℝ, Tendsto (fun i => ⟪(A i).val, (B i).val⟫) (U : Filter ℕ) (𝓝 c) := by
  obtain ⟨L, hL, hA⟩ := hA
  obtain ⟨R, hR, hB⟩ := hB
  let f (i : ℕ) := ⟪(A i).val, (B i).val⟫
  have hf (i : ℕ) : f i ∈ Set.Icc (-(L*R)) (L*R) := by
    apply abs_le.mp
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hA i) (hB i) (norm_nonneg _) hL)
  have he : ∀ᶠ z in (U.map f : Filter ℝ), z ∈ Set.Icc (-(L*R)) (L*R) := by
    change ∀ᶠ i in (U : Filter ℕ), f i ∈ Set.Icc (-(L*R)) (L*R)
    exact Eventually.of_forall hf
  obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) he
  exact ⟨l, hl⟩

theorem gram_positive [Fintype J] (U : Ultrafilter ℕ) (A : J → Seq (ω := ω) k)
    (G : J → J → ℝ)
    (h : ∀ a b, Tendsto (fun i => ⟪(A a i).val, (A b i).val⟫) (U : Filter ℕ) (𝓝 (G a b))) :
    ∀ c : J → ℝ, 0 ≤ ∑ a, ∑ b, c a * c b * G a b := by
  intro c
  have ht (a b : J) : Tendsto
      (fun i => c a * c b * ⟪(A a i).val, (A b i).val⟫) (U : Filter ℕ)
      (𝓝 (c a * c b * G a b)) := (h a b).const_mul _
  have hh := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => ht a b
  refine ge_of_tendsto hh (Eventually.of_forall fun i => ?_)
  let v := ∑ a, c a • (A a i).val
  have he : ⟪v,v⟫ = ∑ a, ∑ b, c a * c b * ⟪(A a i).val, (A b i).val⟫ := by
    dsimp only [v]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [← he]
  exact real_inner_self_nonneg

/-- All real covariances of a finite or countable fixed-grade family have
limits on the original ultrafilter. Finite Gram forms are positive semidefinite. -/
theorem common_gram (U : Ultrafilter ℕ) (A : J → Seq (ω := ω) k)
    (hA : ∀ j, Uniform (A j)) :
    ∃ G : J → J → ℝ,
      (∀ a b, Tendsto (fun i => ⟪(A a i).val, (A b i).val⟫) (U : Filter ℕ) (𝓝 (G a b))) ∧
      (∀ a b, G a b = G b a) ∧
      ∀ (m : ℕ) (j : Fin m → J) (c : Fin m → ℝ), 0 ≤ ∑ a, ∑ b, c a * c b * G (j a) (j b) := by
  choose G hG using fun a b => exists_inner_limit U (A a) (A b) (hA a) (hA b)
  refine ⟨G, hG, ?_, fun m j => gram_positive (J := Fin m) U (A ∘ j)
    (fun a b => G (j a) (j b)) (fun a b => hG _ _)⟩
  intro a b
  exact tendsto_nhds_unique (hG a b) ((hG b a).congr fun i => real_inner_comm ..)

#print axioms common_gram
end BKLMPrimitiveGram
