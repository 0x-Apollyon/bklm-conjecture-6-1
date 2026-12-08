module

public import BKLMMomentumFrameBudget
public import BKLMCompression

@[expose] public section


open scoped BigOperators Matrix
noncomputable section
namespace BKLMMomentumCancellation

open BKLMMomentumFrobenius BKLMMomentumFrameBudget
variable {J a b : Type*} [Fintype J] [Fintype a] [Fintype b]

def comm (A B : Matrix a a ℂ) := A*B-B*A

def R (U X : J → Matrix b a ℂ) (j : J) := (2 : ℂ) • U j - X j

def anti (T : J → J → Matrix a a ℂ) (j k : J) := T j k - T k j

theorem budget_anti (T : J → J → Matrix a a ℂ) :
    budget (anti T) ≤ 4 * budget T := by
  calc
    _ ≤ 2*(budget T + budget (fun j k => T k j)) :=
      budget_sub T (fun j k => T k j)
    _ = _ := by rw [budget_swap T]; ring

omit [Fintype J] in
theorem primed_anti (C : J → Matrix a a ℂ) (U X : J → Matrix b a ℂ)
    (F : J → Matrix b b ℂ)
    (hx : ∀ j k, Commute (Matrix.fromBlocks (C j) (X j)ᴴ (X j) (F j))
      (Matrix.fromBlocks (C k) (X k)ᴴ (X k) (F k))) (j k : J) :
    anti (fun j k => (R U X j)ᴴ * R U X k) j k =
      ((4 : ℂ) • (anti (fun j k => (U j)ᴴ * U k) j k) -
        (2 : ℂ) • (anti (fun j k => (U j)ᴴ * X k + (X j)ᴴ * U k) j k)) -
      comm (C j) (C k) := by
  have he := BKLMCompression.position_cancel (C j) (C k) (X j) (X k) (F j) (F k) (hx j k)
  have h4 (A : Matrix a a ℂ) : (4 : ℂ) • A = (A+A)+(A+A) := by
    rw [show (4 : ℂ) = 2*2 by norm_num, mul_smul, two_smul, two_smul]
  calc
    _ =
      ((4 : ℂ) • (anti (fun j k => (U j)ᴴ * U k) j k) -
        (2 : ℂ) • (anti (fun j k => (U j)ᴴ * X k + (X j)ᴴ * U k) j k)) +
      ((X j)ᴴ * X k - (X k)ᴴ * X j) := by
      unfold anti R
      simp only [h4, two_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
        Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      abel
    _ = _ := by rw [he]; rfl

/-- Mixed products and pure-position commutators cost only the same
dimension-free energies already needed for the derivative leakage. -/
theorem compressed_budget (C S : J → Matrix a a ℂ) (U X : J → Matrix b a ℂ)
    (F T : J → Matrix b b ℂ) (G : ℝ)
    (hx : ∀ j k, Commute (Matrix.fromBlocks (C j) (X j)ᴴ (X j) (F j))
      (Matrix.fromBlocks (C k) (X k)ᴴ (X k) (F k)))
    (hs : ∀ j k, Commute (Matrix.fromBlocks (S j) (-(R U X j)ᴴ) (R U X j) (T j))
      (Matrix.fromBlocks (S k) (-(R U X k)ᴴ) (R U X k) (T k)))
    (hX : Frame X G) :
    budget (fun j k => comm (S j) (S k)) ≤
      256*(∑ j, sqF (U j))^2 + 256*G*(∑ j, sqF (U j)) + 16*(∑ j, sqF (C j))^2 := by
  let P : J → J → Matrix a a ℂ := fun j k => (U j)ᴴ * U k
  let Q : J → J → Matrix a a ℂ := fun j k => (U j)ᴴ * X k + (X j)ᴴ * U k
  let Z : J → J → Matrix a a ℂ := fun j k => C j * C k
  let L := ∑ j, sqF (U j)
  let K := ∑ j, sqF (C j)
  have hP : budget P ≤ L^2 := by
    unfold P L
    simpa only [sqF_star, pow_two] using (budget_mul (fun j => (U j)ᴴ) U)
  have hZ : budget Z ≤ K^2 := by
    unfold Z K
    simpa only [pow_two] using budget_mul C C
  have hXU := budget_frame X U G hX
  have hUX : budget (fun j k => (U j)ᴴ * X k) = budget (fun j k => (X j)ᴴ * U k) := by
    calc
      _ = budget (fun j k => ((X k)ᴴ * U j)ᴴ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = budget (fun j k => (X k)ᴴ * U j) := budget_star _
      _ = _ := budget_swap (fun j k => (X j)ᴴ * U k)
  have hQ : budget Q ≤ 4*G*L := by
    have hb := budget_add (fun j k => (U j)ᴴ * X k) (fun j k => (X j)ᴴ * U k)
    rw [hUX] at hb
    change budget (fun j k => (X j)ᴴ * U k) ≤ G*L at hXU
    change budget Q ≤ _ at hb
    linarith
  have he (j k : J) : comm (S j) (S k) =
      ((4 : ℂ) • anti P j k - (2 : ℂ) • anti Q j k) - anti Z j k := by
    unfold comm
    rw [BKLMCompression.skew_cancel (S j) (S k) (R U X j) (R U X k) (T j) (T k) (hs j k)]
    exact primed_anti C U X F hx j k
  simp_rw [he]
  have h1 := budget_sub (fun j k => (4 : ℂ) • anti P j k - (2 : ℂ) • anti Q j k) (anti Z)
  have h2 := budget_sub (fun j k => (4 : ℂ) • anti P j k) (fun j k => (2 : ℂ) • anti Q j k)
  rw [budget_smul, budget_smul] at h2
  norm_num [Complex.norm_ofNat] at h2
  have p := budget_anti P
  have q := budget_anti Q
  have z := budget_anti Z
  change _ ≤ 256*L^2 + 256*G*L + 16*K^2
  have hk := budget_nonneg (anti Z)
  linarith

def momentum (S : Matrix a a ℂ) : Matrix a a ℂ := ((2 * Complex.I)⁻¹ : ℂ) • S

theorem comm_momentum (S T : Matrix a a ℂ) :
    comm (momentum S) (momentum T) = (((2 * Complex.I)⁻¹)^2 : ℂ) • comm S T := by
  unfold comm momentum
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub, pow_two]

/-- The squared Hilbert--Schmidt commutator budget of the Hermitian
momenta, with all dimension counts excluded. Constants are deliberately
loose and suffice for the checked finite common-eigenvector induction. -/
theorem momentum_budget (C S : J → Matrix a a ℂ) (U X : J → Matrix b a ℂ)
    (F T : J → Matrix b b ℂ) (G : ℝ)
    (hx : ∀ j k, Commute (Matrix.fromBlocks (C j) (X j)ᴴ (X j) (F j))
      (Matrix.fromBlocks (C k) (X k)ᴴ (X k) (F k)))
    (hs : ∀ j k, Commute (Matrix.fromBlocks (S j) (-(R U X j)ᴴ) (R U X j) (T j))
      (Matrix.fromBlocks (S k) (-(R U X k)ᴴ) (R U X k) (T k)))
    (hX : Frame X G) :
    budget (fun j k => comm (momentum (S j)) (momentum (S k))) ≤
      16*(∑ j, sqF (U j))^2 + 16*G*(∑ j, sqF (U j)) + (∑ j, sqF (C j))^2 := by
  simp_rw [comm_momentum]
  rw [budget_smul]
  have h := compressed_budget C S U X F T G hx hs hX
  rw [norm_pow, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  norm_num
  linarith

#print axioms momentum_budget
#print axioms primed_anti
#print axioms compressed_budget
end BKLMMomentumCancellation
