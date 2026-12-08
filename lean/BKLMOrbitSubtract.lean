module

public import BKLMOrbitPacket

@[expose] public section


open scoped RealInnerProductSpace
noncomputable section
namespace BKLMOrbitSubtract
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : Type*} [Fintype J] [DecidableEq J]

def project (b : J → V) (v : V) : V := ∑ j, ⟪v,b j⟫ • b j
def innovation (b : J → V) (v : V) : V := v - project b v

theorem innovation_ortho (b : J → V)
    (hb : ∀ j l, ⟪b j,b l⟫ = if j=l then 1 else 0)
    (v : V) (j : J) : ⟪innovation b v,b j⟫ = 0 := by
  simp only [innovation, project, inner_sub_left, sum_inner, real_inner_smul_left, hb]
  simp

theorem inner_null {x y : V} (hx : ‖x‖ = 0) : ⟪x,y⟫ = 0 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, zero_mul, abs_nonpos_iff] at h
  exact h

theorem innovation_ortho_modulo (b : J → V)
    (hb : ∀ j l, ⟪b j,b l⟫ = if j=l then 1 else 0) (v x : V) (c : J → ℝ)
    (hx : ‖x - ∑ j, c j • b j‖ = 0) : ⟪innovation b v,x⟫ = 0 := by
  have h : ⟪x - ∑ j, c j • b j, innovation b v⟫ = 0 := inner_null hx
  simp only [inner_sub_left, sum_inner, real_inner_smul_left] at h
  have hs : (∑ j, c j * ⟪b j,innovation b v⟫) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [real_inner_comm, innovation_ortho b hb, mul_zero]
  rw [hs, sub_zero] at h
  exact (real_inner_comm ..).trans h

/-- It is enough for the earlier block to be invariant modulo Gram-zero.
The new projected orbit is orthogonal to every accepted earlier vector. -/
theorem orbit_innovation_ortho (R : V →ₗ[ℝ] V) (h3 : ∀ v, R (R (R v)) = v)
    (hI : ∀ v w, ⟪R v,R w⟫ = ⟪v,w⟫)
    (b : J → V) (hb : ∀ j l, ⟪b j,b l⟫ = if j=l then 1 else 0)
    (hR : ∀ j, ∃ c : J → ℝ, ‖R (b j) - ∑ l, c l • b l‖ = 0)
    (hR₂ : ∀ j, ∃ c : J → ℝ, ‖R (R (b j)) - ∑ l, c l • b l‖ = 0)
    (v : V) (j : J) :
    ⟪innovation b v,b j⟫ = 0 ∧ ⟪R (innovation b v),b j⟫ = 0 ∧
      ⟪R (R (innovation b v)),b j⟫ = 0 := by
  let x := innovation b v
  obtain ⟨c,hc⟩ := hR j
  obtain ⟨d,hd⟩ := hR₂ j
  refine ⟨innovation_ortho b hb v j, ?_, ?_⟩
  · have h := hI x (R (R (b j)))
    rw [h3] at h
    exact h.trans (innovation_ortho_modulo b hb v _ d hd)
  · have h := hI (R x) (R (R (b j)))
    rw [h3] at h
    exact h.trans ((hI x (R (b j))).trans (innovation_ortho_modulo b hb v _ c hc))

/-- The explicit three-slot innovation is orthogonal to the older block. -/
theorem packet_orthogonal (R : V →ₗ[ℝ] V) (h3 : ∀ v, R (R (R v)) = v)
    (hI : ∀ v w, ⟪R v,R w⟫ = ⟪v,w⟫)
    (b : J → V) (hb : ∀ j l, ⟪b j,b l⟫ = if j=l then 1 else 0)
    (hR : ∀ j, ∃ c : J → ℝ, ‖R (b j) - ∑ l, c l • b l‖ = 0)
    (hR₂ : ∀ j, ∃ c : J → ℝ, ‖R (R (b j)) - ∑ l, c l • b l‖ = 0)
    (v : V) (j : J) :
    ⟪BKLMOrbitPacket.unitLine R (innovation b v),b j⟫ = 0 ∧
      ⟪BKLMOrbitPacket.unitPlane₁ R (innovation b v),b j⟫ = 0 ∧
      ⟪BKLMOrbitPacket.unitPlane₂ R (innovation b v),b j⟫ = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := orbit_innovation_ortho R h3 hI b hb hR hR₂ v j
  exact BKLMOrbitPacket.orthogonal_to_packet R _ _ h₀ h₁ h₂ h3

#print axioms packet_orthogonal
end BKLMOrbitSubtract
