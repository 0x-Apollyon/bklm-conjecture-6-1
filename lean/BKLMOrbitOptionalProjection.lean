module

public import BKLMOrbitSubtract

@[expose] public section


open scoped RealInnerProductSpace
noncomputable section
namespace BKLMOrbitOptionalProjection
open BKLMOrbitSubtract BKLMOrbitPacket BKLMOrbitInnovation
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : Type*} [Fintype J]

def OptionalOrtho (b : J → V) : Prop :=
  (∀ j l, j ≠ l → ⟪b j,b l⟫ = 0) ∧ (∀ j, b j = 0 ∨ ⟪b j,b j⟫ = 1)

theorem optional_innovation_ortho (b : J → V) (hb : OptionalOrtho b) (v : V) (j : J) :
    ⟪innovation b v,b j⟫ = 0 := by
  classical
  rcases hb.2 j with hz | hu
  · rw [hz, inner_zero_right]
  · rw [innovation, inner_sub_left, project, sum_inner]
    simp only [real_inner_smul_left]
    rw [Finset.sum_eq_single j]
    · rw [hu, mul_one, sub_self]
    · intro l _ h
      rw [hb.1 l j h, mul_zero]
    · simp

theorem optional_innovation_span (b : J → V) (hb : OptionalOrtho b)
    (v : V) (c : J → ℝ) : ⟪innovation b v, ∑ j, c j • b j⟫ = 0 := by
  simp [inner_sum, real_inner_smul_right, optional_innovation_ortho b hb v]

def packet (R : V →ₗ[ℝ] V) (v : V) : Fin 3 → V :=
  ![unitLine R v, unitPlane₁ R v, unitPlane₂ R v]

theorem packet_ortho (R : V →ₗ[ℝ] V) (h3 : ∀ v, R (R (R v)) = v)
    (hI : ∀ v w, ⟪R v,R w⟫ = ⟪v,w⟫) (v : V) : OptionalOrtho (packet R v) := by
  have h₁ := line_ortho R h3 hI v
  have h₂ : ⟪unitPlane₁ R v, unitPlane₂ R v⟫ = 0 := by
    by_cases h : ‖moving R v‖ = 0
    · rw [(plane_inactive R v h).1, inner_zero_left]
    · exact (plane_gram R hI _ (moving_cycle R h3 v) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).2.1
  have hs (a b : V) : ⟪a,b⟫ = 0 → ⟪b,a⟫ = 0 := fun h => (real_inner_comm ..).trans h
  refine ⟨?_, ?_⟩
  · intro j l hn
    fin_cases j <;> fin_cases l <;> simp_all [packet]
  · intro j
    fin_cases j
    · by_cases h : ‖fixed R v‖ = 0
      · exact Or.inl (line_inactive R v h)
      · exact Or.inr (line_unit R v (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)))
    · by_cases h : ‖moving R v‖ = 0
      · exact Or.inl (plane_inactive R v h).1
      · exact Or.inr (plane_gram R hI _ (moving_cycle R h3 v)
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).1
    · by_cases h : ‖moving R v‖ = 0
      · exact Or.inl (plane_inactive R v h).2
      · exact Or.inr (plane_gram R hI _ (moving_cycle R h3 v)
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).2.2

def turn : Fin 3 → Fin 3 → ℝ :=
  ![![1,0,0], ![0,-1/2,Real.sqrt 3/2], ![0,-Real.sqrt 3/2,-1/2]]

theorem packet_turn (R : V →ₗ[ℝ] V) (h3 : ∀ v, R (R (R v)) = v)
    (v : V) (j : Fin 3) : R (packet R v j) = ∑ l, turn j l • packet R v l := by
  obtain ⟨h₁,h₂⟩ := plane_rotate R (moving R v) (moving_cycle R h3 v)
  fin_cases j
  · simp [packet, turn, Fin.sum_univ_three, line_rotate R h3]
  · simpa [packet, turn, Fin.sum_univ_three, unitPlane₁, unitPlane₂] using h₁
  · simpa [packet, turn, Fin.sum_univ_three, unitPlane₁, unitPlane₂] using h₂

theorem new_packet_ortho (R : V →ₗ[ℝ] V) (h3 : ∀ v, R (R (R v)) = v)
    (hI : ∀ v w, ⟪R v,R w⟫ = ⟪v,w⟫)
    (b : J → V) (hb : OptionalOrtho b)
    (hR : ∀ j, ∃ c : J → ℝ, R (b j) = ∑ l, c l • b l)
    (hR₂ : ∀ j, ∃ c : J → ℝ, R (R (b j)) = ∑ l, c l • b l)
    (v : V) (j : J) (s : Fin 3) :
    ⟪packet R (innovation b v) s,b j⟫ = 0 := by
  let x := innovation b v
  obtain ⟨c,hc⟩ := hR j
  obtain ⟨d,hd⟩ := hR₂ j
  have h₀ : ⟪x,b j⟫ = 0 := optional_innovation_ortho b hb v j
  have h₁ : ⟪R x,b j⟫ = 0 := by
    have h := hI x (R (R (b j)))
    rw [h3, hd] at h
    exact h.trans (optional_innovation_span b hb v d)
  have h₂ : ⟪R (R x),b j⟫ = 0 := by
    have h := hI (R x) (R (R (b j)))
    rw [h3] at h
    have h' := hI x (R (b j))
    have hz : ⟪x, R (b j)⟫ = 0 := by rw [hc]; exact optional_innovation_span b hb v c
    exact h.trans (h'.trans hz)
  obtain ⟨hL,hP₁,hP₂⟩ := orthogonal_to_packet R x (b j) h₀ h₁ h₂ h3
  fin_cases s
  · exact hL
  · exact hP₁
  · exact hP₂

#print axioms packet_ortho
#print axioms packet_turn
#print axioms new_packet_ortho
end BKLMOrbitOptionalProjection
