module

public import BKLMWickRoleCovariance
public import BKLMGaugedCovariance

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickGaugedRoleCovariance
open BKLMWickRoleLift BKLMRolePolynomialPhase BKLMWickJetLeibniz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rotation (J : E ≃ₗᵢ[ℝ] E) (j : Fin 3) : E ≃ₗᵢ[ℝ] E :=
  ![LinearIsometryEquiv.refl ℝ _, J, J.symm] j

theorem linear_gauge (J : E ≃ₗᵢ[ℝ] E)
    (h3 : ∀ x, J.symm (J.symm x) = J x)
    (hS : ∀ x, x + J.symm x + J x = 0) (j k : Fin 3) (u v : E) :
    ⟪liftPlain (rotation J j) u, liftPlain (rotation J k) v⟫ =
      (if j = k then (1 : ℝ) else -(1/2 : ℝ)) *
        ⟪rotation J j u, rotation J k v⟫ := by
  have hlin (a b : E) : ⟪a,b⟫ + ⟪a,J.symm b⟫ + ⟪a,J b⟫ = 0 := by
    rw [← inner_add_right, ← inner_add_right, hS, inner_zero_right]
  have hJ2 (x : E) : J (J x) = J.symm x := by
    calc
      J (J x) = J.symm (J.symm (J x)) := (h3 (J x)).symm
      _ = J.symm x := by rw [J.symm_apply_apply]
  have hm (a b : E) : ⟪J a,b⟫ = ⟪a,J.symm b⟫ := by
    calc
      ⟪J a,b⟫ = ⟪J a,J (J.symm b)⟫ := by rw [J.apply_symm_apply]
      _ = _ := J.inner_map_map _ _
  have hs (a b : E) : ⟪J.symm a,b⟫ = ⟪a,J b⟫ := by
    calc
      ⟪J.symm a,b⟫ = ⟪J.symm a,J.symm (J b)⟫ := by rw [J.symm_apply_apply]
      _ = _ := J.symm.inner_map_map _ _
  have hident (x : E) : (LinearIsometryEquiv.refl ℝ E).symm x = x := rfl
  rw [inner_lifts]
  fin_cases j <;> fin_cases k
  all_goals
    simp [rotation, hident, hm, hs, h3, hJ2]
  all_goals linarith [hlin u v]

variable {A B : Type*} [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Fintype A] [Fintype B]
local notation "γ" => stdGaussian (WithLp 2 (E × E))

/-- The actual common-seed Wick covariance, with its finite three-role
rotation gauge exposed exactly at every grade. -/
theorem wick_gauge (J : E ≃ₗᵢ[ℝ] E)
    (h3 : ∀ x, J.symm (J.symm x) = J x)
    (hS : ∀ x, x + J.symm x + J x = 0)
    (j k : Fin 3) (p q : ℕ)
    (a : A → ℝ) (b : B → ℝ) (u : A → E) (v : B → E) :
    (∫ x, (∑ i, a i * direction p (u i) (roleMap (rotation J j) x)) *
        (∑ l, b l * direction q (v l) (roleMap (rotation J k) x)) ∂γ) =
      ∑ i, ∑ l, a i*b l *
        (if p=q then (p.factorial : ℝ) *
          ((if j = k then (1 : ℝ) else -(1/2 : ℝ)) *
            ⟪rotation J j (u i), rotation J k (v l)⟫)^p else 0) := by
  rw [BKLMWickRoleCovariance.role_covariance]
  simp_rw [← inner_lifts, linear_gauge J h3 hS]

#print axioms linear_gauge
#print axioms wick_gauge
end BKLMWickGaugedRoleCovariance
