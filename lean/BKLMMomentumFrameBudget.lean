module

public import BKLMMomentumFrobenius

@[expose] public section


open scoped BigOperators Matrix
noncomputable section
namespace BKLMMomentumFrameBudget

open BKLMMomentumFrobenius
variable {J a b : Type*} [Fintype J] [Fintype a] [Fintype b]

def budget {p q : Type*} [Fintype p] [Fintype q] (M : J → J → Matrix p q ℂ) : ℝ :=
  ∑ j, ∑ k, sqF (M j k)

theorem budget_nonneg {p q : Type*} [Fintype p] [Fintype q]
    (M : J → J → Matrix p q ℂ) : 0 ≤ budget M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sqF_nonneg _

theorem budget_swap {p q : Type*} [Fintype p] [Fintype q]
    (M : J → J → Matrix p q ℂ) : budget (fun j k => M k j) = budget M := by
  unfold budget
  exact Finset.sum_comm

theorem budget_star {p q : Type*} [Fintype p] [Fintype q]
    (M : J → J → Matrix p q ℂ) : budget (fun j k => (M j k)ᴴ) = budget M := by
  simp [budget, sqF_star]

theorem budget_smul {p q : Type*} [Fintype p] [Fintype q]
    (r : ℂ) (M : J → J → Matrix p q ℂ) :
    budget (fun j k => r • M j k) = ‖r‖^2 * budget M := by
  simp only [budget, sqF_smul, Finset.mul_sum]

theorem budget_sub {p q : Type*} [Fintype p] [Fintype q]
    (M N : J → J → Matrix p q ℂ) :
    budget (fun j k => M j k - N j k) ≤ 2*(budget M + budget N) := by
  unfold budget
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => sqF_sub (M j k) (N j k)

theorem budget_add {p q : Type*} [Fintype p] [Fintype q]
    (M N : J → J → Matrix p q ℂ) :
    budget (fun j k => M j k + N j k) ≤ 2*(budget M + budget N) := by
  unfold budget
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => sqF_add (M j k) (N j k)

theorem budget_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    (M : J → Matrix p q ℂ) (N : J → Matrix q r ℂ) :
    budget (fun j k => M j * N k) ≤ (∑ j, sqF (M j)) * ∑ k, sqF (N k) := by
  unfold budget
  calc
    _ ≤ ∑ j : J, ∑ k : J, sqF (M j) * sqF (N k) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => sqF_mul (M j) (N k)
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul]

def Frame (X : J → Matrix b a ℂ) (G : ℝ) : Prop :=
  ∀ u : b → ℂ, (∑ j : J, ∑ i : a, ‖∑ l : b, star (X j l i) * u l‖^2) ≤
    G * ∑ l : b, ‖u l‖^2

/-- Sum the adjoint positional frame bound on each column of U, without
any factor from the ambient dimension or number of operators. -/
theorem budget_frame (X U : J → Matrix b a ℂ) (G : ℝ) (hX : Frame X G) :
    budget (fun j k => (X j)ᴴ * U k) ≤ G * ∑ k, sqF (U k) := by
  classical
  have hk (k : J) : (∑ j, sqF ((X j)ᴴ * U k)) ≤ G * sqF (U k) := by
    unfold sqF
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    calc
      _ = ∑ j : J, ∑ q : a, ∑ i : a, ‖∑ l : b, star (X j l i) * U k l q‖^2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
      _ = ∑ q : a, ∑ j : J, ∑ i : a, ‖∑ l : b, star (X j l i) * U k l q‖^2 := Finset.sum_comm
      _ ≤ ∑ q : a, G * ∑ l : b, ‖(U k) l q‖^2 := by
        exact Finset.sum_le_sum fun q _ => hX (fun l => U k l q)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  unfold budget
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hk k

#print axioms budget_frame
#print axioms budget_mul
end BKLMMomentumFrameBudget
