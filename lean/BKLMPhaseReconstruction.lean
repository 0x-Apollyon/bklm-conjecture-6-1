module

public import BKLMLowFrequencyPolynomial

@[expose] public section


open Filter MeasureTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMPhaseReconstruction
open BKLMRolePolynomialPhase BKLMPairPolynomialLimit
open BKLMCompactPhases BKLMTwoPhase BKLMLowFrequencyPolynomial

variable {B A C : Type*} [AddCommGroup B]
local notation "H" => Phase (Multiplicative B)
local notation "F" => Sum A (Fin 3 × C)

def getRole (k : H × H × H) (j : Fin 3) : H := ![k.1, k.2.1, k.2.2] j

theorem continuous_getRole (j : Fin 3) :
    Continuous (fun k : H × H × H => getRole k j) := by
  fin_cases j
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

/-- Recover the selected original frequencies while keeping every old
observation. The additional coordinates are the low linear polynomials. -/
def reconstruct (hi : C → B) (z : (H × H × H) × (F → ℂ)) :
    ((Fin 3 × C) → Circle) × (A → ℂ) :=
  (fun jc => (getRole z.1 jc.1).val (Multiplicative.ofAdd (hi jc.2)) *
      Circle.exp (z.2 (Sum.inr jc)).re,
    fun a => z.2 (Sum.inl a))

theorem continuous_reconstruct (hi : C → B) : Continuous (reconstruct (A := A) hi) := by
  have hv (b : B) : Continuous (fun k : H => k.val (Multiplicative.ofAdd b)) :=
    (continuous_apply _).comp continuous_subtype_val
  refine (continuous_pi fun jc => ?_).prodMk (continuous_pi fun a =>
    (continuous_apply (Sum.inl a)).comp continuous_snd)
  exact ((hv (hi jc.2)).comp ((continuous_getRole jc.1).comp continuous_fst)).mul
    (Circle.exp.continuous.comp (Complex.continuous_re.comp
      ((continuous_apply (Sum.inr jc)).comp continuous_snd)))

variable {ι : Type*} [Fintype ι]

def extraPoly (P : A → MvPolynomial ι ℂ) (lo : C → Euc ι) : F → MvPolynomial ι ℂ :=
  Sum.elim P (fun jc => lowPoly (lo jc.2))

def extraRole (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (J : Euc ι ≃ₗᵢ[ℝ] Euc ι) :
    F → Euc ι ≃ₗᵢ[ℝ] Euc ι :=
  Sum.elim Q (fun jc => ![LinearIsometryEquiv.refl ℝ _, J, J.symm] jc.1)

theorem extra_budget (P : A → MvPolynomial ι ℂ) (lo : C → Euc ι)
    (D : A → ℕ) (dP : ∀ a, (P a).totalDegree ≤ D a)
    (M : A → ℝ) (mP : ∀ a, (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) (P a)‖^2
      ∂BKLMHermiteTensor.law ι) ≤ M a)
    (R : C → ℝ) (hlo : ∀ c, ‖lo c‖ ≤ R c) :
    (∀ j, (extraPoly P lo j).totalDegree ≤ Sum.elim D (fun _ => 1) j) ∧
    (∀ j, (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) (extraPoly P lo j)‖^2
      ∂BKLMHermiteTensor.law ι) ≤ Sum.elim M (fun jc => (R jc.2)^2) j) := by
  constructor
  · intro j
    cases j with
    | inl a => exact dP a
    | inr jc => exact degree (lo jc.2)
  · intro j
    cases j with
    | inl a => exact mP a
    | inr jc =>
      change (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) (lowPoly (lo jc.2))‖^2
        ∂BKLMHermiteTensor.law ι) ≤ (R jc.2)^2
      rw [second_moment]
      gcongr
      exact hlo jc.2

theorem reconstruct_at (J : Euc ι ≃ₗᵢ[ℝ] Euc ι) (r : B →+ Euc ι)
    (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (P : A → MvPolynomial ι ℂ)
    (hi : C → B) (lo v : C → Euc ι) (p : Seeds (Euc ι))
    (j : Fin 3) (c : C) (hv : v c = r (hi c) + lo c) :
    (reconstruct hi (BKLMThreePhaseLimit.rawThree J r (extraRole Q J)
      (extraPoly P lo) p)).1 (j,c) =
      rolePhase (![LinearIsometryEquiv.refl ℝ _, J, J.symm] j) p (v c) := by
  have hQ (q : Euc ι ≃ₗᵢ[ℝ] Euc ι) :
      (phaseAt q r p).val (Multiplicative.ofAdd (hi c)) *
        Circle.exp ((MvPolynomial.eval (fun i => (coordReadout q p i : ℂ))
          (lowPoly (lo c))).re) = rolePhase q p (v c) := by
    rw [eval_role, Complex.ofReal_re]
    change Circle.exp ⟪r (hi c), roleMap q p⟫ * Circle.exp ⟪lo c, roleMap q p⟫ =
      Circle.exp ⟪v c, roleMap q p⟫
    rw [hv, inner_add_left, Circle.exp_add]
  fin_cases j
  · exact hQ (LinearIsometryEquiv.refl ℝ _)
  · exact hQ J
  · exact hQ J.symm

theorem keeps_observation (J : Euc ι ≃ₗᵢ[ℝ] Euc ι) (r : B →+ Euc ι)
    (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (P : A → MvPolynomial ι ℂ)
    (hi : C → B) (lo : C → Euc ι) (p : Seeds (Euc ι)) :
    (reconstruct hi (BKLMThreePhaseLimit.rawThree J r (extraRole Q J)
      (extraPoly P lo) p)).2 = observe Q P p := rfl

#print axioms reconstruct_at
#print axioms keeps_observation
#print axioms continuous_reconstruct
#print axioms extra_budget
end BKLMPhaseReconstruction
