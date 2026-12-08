module

public import BKLMOrbitOptionalProjection

@[expose] public section

open scoped RealInnerProductSpace
noncomputable section
namespace BKLMOrbitCountable
open BKLMOrbitSubtract BKLMOrbitPacket BKLMOrbitOptionalProjection
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (R : V →ₗ[ℝ] V) (a : ℕ → V)

def blocks (n : ℕ) : Fin 3 → V :=
  packet R (innovation (fun s : Fin n × Fin 3 => blocks s.1.val s.2) (a n))
termination_by n
decreasing_by exact s.1.isLt

def initialSlots (n : ℕ) (s : Fin n × Fin 3) : V := blocks R a s.1.val s.2

theorem blocks_eq (n : ℕ) :
    blocks R a n = packet R (innovation (initialSlots R a n) (a n)) := by
  rw [blocks]
  rfl

theorem blocks_turn (h3 : ∀ v, R (R (R v)) = v) (n : ℕ) (j : Fin 3) :
    R (blocks R a n j) = ∑ l, turn j l • blocks R a n l := by
  simp_rw [blocks_eq R a n]
  exact packet_turn R h3 _ j

theorem blocks_turn₂ (h3 : ∀ v, R (R (R v)) = v) (n : ℕ) (j : Fin 3) :
    R (R (blocks R a n j)) = ∑ l, (∑ m, turn j m * turn m l) • blocks R a n l := by
  rw [blocks_turn R a h3 n j, map_sum]
  simp_rw [map_smul, blocks_turn R a h3 n, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_smul]

theorem single_packet_sum (n : ℕ) (j : Fin n) (c : Fin 3 → ℝ) :
    (∑ s : Fin n × Fin 3, (if s.1 = j then c s.2 else 0) • initialSlots R a n s) =
      ∑ s, c s • blocks R a j.val s := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [initialSlots]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ h
    simp [h]
  · simp

theorem prefix_optional (h3 : ∀ v, R (R (R v)) = v)
    (hI : ∀ v w, ⟪R v,R w⟫ = ⟪v,w⟫) (n : ℕ) :
    OptionalOrtho (initialSlots R a n) := by
  classical
  have diagonal (m : ℕ) : OptionalOrtho (blocks R a m) := by
    rw [blocks_eq R a m]
    exact packet_ortho R h3 hI _
  have cross (m : ℕ) (ih : OptionalOrtho (initialSlots R a m)) (l : Fin m) (s t : Fin 3) :
      ⟪blocks R a m s, blocks R a l.val t⟫ = 0 := by
    rw [blocks_eq R a m]
    apply new_packet_ortho R h3 hI (initialSlots R a m) ih _ _ (a m) (l,t) s
    · intro j
      refine ⟨fun s => if s.1 = j.1 then turn j.2 s.2 else 0, ?_⟩
      rw [single_packet_sum]
      exact blocks_turn R a h3 j.1.val j.2
    · intro j
      refine ⟨fun s => if s.1 = j.1 then (∑ v, turn j.2 v * turn v s.2) else 0, ?_⟩
      exact (blocks_turn₂ R a h3 j.1.val j.2).trans
        (single_packet_sum R a m j.1 (fun s => ∑ v, turn j.2 v * turn v s)).symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine ⟨?_, fun j => (diagonal j.1.val).2 j.2⟩
    rintro ⟨j,s⟩ ⟨l,t⟩ hn
    change ⟪blocks R a j.val s, blocks R a l.val t⟫ = 0
    rcases lt_trichotomy j.val l.val with h | h | h
    · rw [real_inner_comm]
      exact cross l.val (ih _ l.isLt) ⟨j.val,h⟩ t s
    · have hj : j = l := Fin.ext h
      subst l
      exact (diagonal j.val).1 s t (fun e => hn (by cases e; rfl))
    · exact cross j.val (ih _ j.isLt) ⟨l.val,h⟩ s t

theorem original_readout (n : ℕ) :
    let v := innovation (initialSlots R a n) (a n)
    ‖a n - (project (initialSlots R a n) (a n) +
      (‖BKLMOrbitInnovation.fixed R v‖ • blocks R a n 0 +
        ‖BKLMOrbitInnovation.moving R v‖ • blocks R a n 1))‖ = 0 := by
  dsimp only
  simp only [blocks_eq R a n, packet, Matrix.cons_val_zero, Matrix.cons_val_one]
  have he (x y z : V) : x - (y + z) = x - y - z := by abel
  rw [he]
  exact reconstruction R (innovation (initialSlots R a n) (a n))

#print axioms blocks_turn
#print axioms prefix_optional
#print axioms original_readout
end BKLMOrbitCountable
