module

public import BKLMWickRoleCLT
public import BKLMWickGaugedRoleCovariance

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMWickRoleSecondMoment

open BKLMWickRoleCLT BKLMRolePolynomialPhase BKLMWickPureTensor
open BKLMWickJetLeibniz BKLMWickGaugedRoleCovariance BKLMWickTensorRealization

variable {ι K : Type*} [Fintype ι] [Fintype K] {A : K → Type*} [∀ j, Fintype (A j)]
local notation "V" => Euc ι
local notation "W" => WithLp 2 (V × V)
local notation "γ" => stdGaussian W

def gaugedCov (J : V ≃ₗᵢ[ℝ] V) (p : K → ℕ) (c : ∀ j, A j → ℝ)
    (u : ∀ j, A j → V) (r : K → Fin 3) (j k : K) : ℝ :=
  ∑ a, ∑ b, c j a*c k b *
    (if p j=p k then ((p j+1).factorial : ℝ) *
      ((if r j = r k then (1 : ℝ) else -(1/2 : ℝ)) *
        ⟪rotation J (r j) (u j a), rotation J (r k) (u k b)⟫)^(p j+1) else 0)

/-- The limiting second-moment input to the actual shared-role CLT is a
finite sum of exact, explicitly gauged pairwise tensor energies. -/
theorem role_probe_second (J : V ≃ₗᵢ[ℝ] V)
    (h3 : ∀ x, J.symm (J.symm x) = J x)
    (hS : ∀ x, x + J.symm x + J x = 0)
    (p : K → ℕ) (c : ∀ j, A j → ℝ) (u : ∀ j, A j → V)
    (r : K → Fin 3) (θ : K → ℝ) :
    (∫ x : W, (roleProbe p c u (fun j => rotation J (r j)) θ x)^2 ∂γ) =
      ∑ j, ∑ k, θ j * θ k * gaugedCov J p c u r j k := by
  let X (j : K) (x : W) := wick (p j+1) (c j) (u j) (roleMap (rotation J (r j)) x)
  have hX (j : K) : MemLp (X j) 2 γ := by
    have hm : MeasurePreserving (roleMap (rotation J (r j))) γ (stdGaussian V) :=
      ⟨(roleMap (rotation J (r j))).measurable, role_map_law _⟩
    exact (wick_memLp_two _ _ _).comp_measurePreserving hm
  have hpoint (x : W) :
      (roleProbe p c u (fun j => rotation J (r j)) θ x)^2 =
        ∑ j, ∑ k, (θ j*θ k) * (X j x * X k x) := by
    simp only [roleProbe, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    dsimp [X]
    ring
  simp_rw [hpoint]
  have hI (j k : K) : Integrable (fun x => (θ j*θ k) * (X j x * X k x)) γ :=
    ((hX j).integrable_mul (hX k)).const_mul _
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hI j k))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => hI j k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul]
  congr 1
  unfold X wick gaugedCov
  rw [wick_gauge J h3 hS]
  simp only [Nat.add_right_cancel_iff]

#print axioms role_probe_second
end BKLMWickRoleSecondMoment
