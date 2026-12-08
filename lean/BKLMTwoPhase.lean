module

public import BKLMJointPhaseRefresh
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section
namespace BKLMTwoPhase

/-- The third character is already determined by the first two at finite
dimension. Here T denotes the inverse rotation, so the shift is -T². -/
theorem third_phase {A C : Type*} [AddCommGroup A] [CommGroup C]
    (T : A → A) (h3 : ∀ a, T (T (T a)) = a)
    (hs : ∀ a, a + T a + T (T a) = 0)
    (P₀ P₁ P₂ : AddChar A C)
    (h : ∀ a, P₀ a * P₁ (T a) * P₂ (T (T a)) = 1) (a : A) :
    P₂ a = P₀ a * (P₁ / P₀) (-T (T a)) := by
  have hh := h (T a)
  rw [h3] at hh
  have ha : a = -T a - T (T a) := by
    calc
      a = (a + T a + T (T a)) - T a - T (T a) := by abel
      _ = _ := by rw [hs]; simp
  have hp : P₀ a = (P₀ (T a))⁻¹ * (P₀ (T (T a)))⁻¹ := by
    nth_rewrite 1 [ha]
    simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  rw [hp]
  simp only [AddChar.div_apply, AddChar.map_neg_eq_inv]
  calc
    P₂ a = (P₀ (T a) * P₁ (T (T a)))⁻¹ := eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hh)
    _ = _ := by group; exact mul_comm _ _

/-- A Fourier probe of the common base and its relative shift is a probe
of only the first two original phase roles. -/
theorem two_probe {A C : Type*} [AddCommGroup A] [CommGroup C]
    (P₀ P₁ : AddChar A C) (a b : A) :
    P₀ a * (P₁ / P₀) b = P₀ (a-b) * P₁ b := by
  simp only [AddChar.div_apply, AddChar.map_sub_eq_div, AddChar.map_neg_eq_inv]
  rw [div_eq_mul_inv, mul_assoc, mul_comm (P₁ b)]

section Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rolePhase (Q : E ≃ₗᵢ[ℝ] E) (p : WithLp 2 (E × E)) : AddChar E Circle where
  toFun a := Circle.exp ⟪a, (Real.sqrt 2)⁻¹ • (p.fst + Q p.snd)⟫
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [inner_add_left, Circle.exp_add]

/-- The exact resonance of the original three roles, before taking a limit. -/
theorem gaussian_resonance (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ a, J.symm (J.symm a) = J a)
    (hS : ∀ a, a + J.symm a + J a = 0)
    (p : WithLp 2 (E × E)) (a : E) :
    rolePhase (LinearIsometryEquiv.refl ℝ E) p a *
      rolePhase J p (J.symm a) * rolePhase J.symm p (J.symm (J.symm a)) = 1 := by
  have hz : BKLMJointPhaseRefresh.roleProbe J a (J.symm a) (J a) p = 0 := by
    unfold BKLMJointPhaseRefresh.roleProbe
    have he : J (J a) = J.symm a := by
      rw [← hJ a, J.apply_symm_apply]
    have hS' : a + J a + J.symm a = 0 := by
      rw [add_right_comm, hS a]
    rw [hJ a, he, hS a, hS']
    simp
  rw [BKLMJointPhaseRefresh.roleProbe_apply] at hz
  change Circle.exp ⟪a, (Real.sqrt 2)⁻¹ • (p.fst + p.snd)⟫ *
    Circle.exp ⟪J.symm a, (Real.sqrt 2)⁻¹ • (p.fst + J p.snd)⟫ *
    Circle.exp ⟪J.symm (J.symm a), (Real.sqrt 2)⁻¹ • (p.fst + J.symm p.snd)⟫ = 1
  rw [hJ, ← Circle.exp_add, ← Circle.exp_add, hz, Circle.exp_zero]

/-- For actual Gaussian seeds the third role admits the pointwise two-phase readout. -/
theorem gaussian_third_phase (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ a, J.symm (J.symm a) = J a)
    (hS : ∀ a, a + J.symm a + J a = 0)
    (p : WithLp 2 (E × E)) (a : E) :
    rolePhase J.symm p a =
      rolePhase (LinearIsometryEquiv.refl ℝ E) p a *
        (rolePhase J p / rolePhase (LinearIsometryEquiv.refl ℝ E) p) (-J a) := by
  have h3 (x : E) : J.symm (J.symm (J.symm x)) = x := by rw [hJ, J.apply_symm_apply]
  have hs (x : E) : x + J.symm x + J.symm (J.symm x) = 0 := by rw [hJ, hS]
  rw [← hJ]
  exact third_phase J.symm h3 hs _ _ _ (gaussian_resonance J hJ hS p) a

/-- The two-role probe is nondegenerate without any spectral diagonalization:
its variance is at least half the sum of its two squared frequency norms. -/
theorem pair_variance_lower (J : E ≃ₗᵢ[ℝ] E)
    (hS : ∀ a, a + J.symm a + J a = 0) (a b : E) :
    (‖a‖^2 + ‖b‖^2) / 2 ≤ ‖BKLMJointPhaseRefresh.roleProbe J a b 0‖^2 := by
  have he : b + J.symm b = -J b := eq_neg_of_add_eq_zero_left (hS b)
  have hi : ⟪a,b⟫ + ⟪a,J.symm b⟫ ≥ -(‖a‖ * ‖b‖) := by
    rw [← inner_add_right, he, inner_neg_right]
    have hh := real_inner_le_norm a (J b)
    rw [J.norm_map] at hh
    linarith
  rw [BKLMJointPhaseRefresh.roleProbe_norm_sq, map_zero, add_zero, add_zero,
    norm_add_sq_real, norm_add_sq_real, J.symm.norm_map]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The two-character function itself is the original Gaussian Fourier probe. -/
theorem pair_probe_wave (J : E ≃ₗᵢ[ℝ] E) (p : WithLp 2 (E × E)) (a b : E) :
    ((rolePhase (LinearIsometryEquiv.refl ℝ E) p a *
      (rolePhase J p / rolePhase (LinearIsometryEquiv.refl ℝ E) p) b : Circle) : ℂ) =
      BKLMJointPhaseRefresh.wave (BKLMJointPhaseRefresh.roleProbe J (a-b) b 0) p := by
  rw [two_probe, Circle.coe_mul]
  change Complex.exp ((↑⟪a-b, (Real.sqrt 2)⁻¹ • (p.fst+p.snd)⟫ : ℂ)*Complex.I) *
    Complex.exp ((↑⟪b, (Real.sqrt 2)⁻¹ • (p.fst+J p.snd)⟫ : ℂ)*Complex.I) = _
  rw [← Complex.exp_add, BKLMJointPhaseRefresh.wave, BKLMJointPhaseRefresh.roleProbe_apply]
  simp only [inner_zero_left, add_zero, Complex.ofReal_add, add_mul]

end Gaussian

/-- A nontrivial probe on the two regrouped phases diverges whenever the
frequency representatives lie in the exact high subspace. -/
theorem variance_tendsto {A I : Type*} [AddCommGroup A] {L : Filter I}
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (J : ∀ i, E i ≃ₗᵢ[ℝ] E i)
    (hS : ∀ i (x : E i), x + (J i).symm x + J i x = 0)
    (f : ∀ i, A →+ E i) (hf : ∀ a ≠ 0, Tendsto (fun i => ‖f i a‖) L atTop)
    (a b : A) (hab : (a,b) ≠ (0,0)) :
    Tendsto (fun i => ‖BKLMJointPhaseRefresh.roleProbe (J i) (f i (a-b)) (f i b) 0‖^2)
      L atTop := by
  have hor : a - b ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hab (Prod.ext ((sub_eq_zero.mp h.1).trans h.2) h.2)
  obtain ⟨c, hc, hl⟩ : ∃ c : A, c ≠ 0 ∧ ∀ i,
      ‖f i c‖^2 / 2 ≤ ‖BKLMJointPhaseRefresh.roleProbe (J i) (f i (a-b)) (f i b) 0‖^2 := by
    rcases hor with ha | hb
    · exact ⟨a-b,ha,fun i => (by nlinarith only [sq_nonneg ‖f i b‖] :
        ‖f i (a-b)‖^2 / 2 ≤ (‖f i (a-b)‖^2 + ‖f i b‖^2) / 2).trans
        (pair_variance_lower (J i) (hS i) _ _)⟩
    · exact ⟨b,hb,fun i => (by nlinarith only [sq_nonneg ‖f i (a-b)‖] :
        ‖f i b‖^2 / 2 ≤ (‖f i (a-b)‖^2 + ‖f i b‖^2) / 2).trans
        (pair_variance_lower (J i) (hS i) _ _)⟩
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [(tendsto_atTop.1 (hf c hc)) (max 1 (2*M))] with i hi
  have h1 := (le_max_left 1 (2*M)).trans hi
  have h2 := (le_max_right 1 (2*M)).trans hi
  apply le_trans _ (hl i)
  nlinarith only [h1,h2,mul_nonneg (show 0 ≤ ‖f i c‖ - 1 by linarith) (norm_nonneg (f i c))]


#print axioms third_phase
#print axioms two_probe
#print axioms gaussian_resonance
#print axioms gaussian_third_phase
#print axioms pair_variance_lower
#print axioms pair_probe_wave
#print axioms variance_tendsto
end BKLMTwoPhase
