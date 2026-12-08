module

public import BKLMOrbitCountable

@[expose] public section

open scoped RealInnerProductSpace
noncomputable section
namespace BKLMOrbitBlockSubmodule
open BKLMOrbitCountable BKLMOrbitPacket BKLMOrbitInnovation
open BKLMOrbitOptionalProjection BKLMOrbitSubtract
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (S : Submodule ℝ V) (R : V →ₗ[ℝ] V)
variable (hR : ∀ v ∈ S, R v ∈ S)
include hR

theorem packet_mem (v : V) (hv : v ∈ S) (s : Fin 3) : packet R v s ∈ S := by
  have hfixed : fixed R v ∈ S := S.smul_mem _ (S.add_mem
    (S.add_mem hv (hR v hv)) (hR (R v) (hR v hv)))
  have hmove : moving R v ∈ S := S.sub_mem hv hfixed
  fin_cases s
  · exact S.smul_mem _ hfixed
  · exact S.smul_mem _ hmove
  · exact S.smul_mem _ (S.add_mem (S.smul_mem _ (hR _ hmove)) hmove)

theorem blocks_mem (a : ℕ → V) (ha : ∀ n, a n ∈ S) (n : ℕ) :
    ∀ s, blocks R a n s ∈ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s
    rw [blocks_eq R a n]
    apply packet_mem S R hR
    apply S.sub_mem (ha n)
    exact S.sum_mem (fun j _ => S.smul_mem _ (ih j.1.val j.1.isLt j.2))

#print axioms blocks_mem
end BKLMOrbitBlockSubmodule
