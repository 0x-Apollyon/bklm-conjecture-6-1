module

public import BKLMHermiteComplete
public import Mathlib.Analysis.InnerProductSpace.l2Space
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace BKLMHermiteBasis

open BKLMHermiteTensor BKLMHermiteComplete
variable {ι : Type*} [Fintype ι]

def mass (a : ι → ℕ) : ℝ := ∏ i, ((a i).factorial : ℝ)

theorem mass_pos (a : ι → ℕ) : 0 < mass a := by
  exact Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (a i)))

def scal (a : ι → ℕ) : ℝ := (Real.sqrt (mass a))⁻¹

theorem scal_pos (a : ι → ℕ) : 0 < scal a := by
  unfold scal
  exact inv_pos.mpr (Real.sqrt_pos.2 (mass_pos a))

theorem scal_sq_mul (a : ι → ℕ) : (scal a)^2 * mass a = 1 := by
  unfold scal
  rw [inv_pow, Real.sq_sqrt (mass_pos a).le, inv_mul_cancel₀ (mass_pos a).ne']

theorem cmode_gram (a b : ι → ℕ) [DecidableEq ι] :
    inner ℂ (cmode a) (cmode b) = if a = b then (mass a : ℂ) else 0 := by
  rw [L2.inner_def]
  have h (c : ι → ℕ) : (cmode c : ((ι → ℝ) → ℂ)) =ᵐ[law ι]
      fun x => (mode c x : ℂ) := by
    exact (show MemLp (fun x => (mode c x : ℂ)) 2 (law ι) from (memLp_mode c).ofReal).coeFn_toLp
  have he :
      (fun x => inner ℂ (cmode a x) (cmode b x)) =ᵐ[law ι]
      fun x => ((mode a x * mode b x : ℝ) : ℂ) := by
    filter_upwards [h a, h b] with x ha hb
    rw [RCLike.inner_apply, ha, hb, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [integral_congr_ae he, integral_complex_ofReal, integral_mode_mul_mode]
  split <;> simp [mass, *]

def normalized (a : ι → ℕ) : Lp ℂ 2 (law ι) := (scal a : ℂ) • cmode a

theorem orthonormal_normalized : Orthonormal ℂ (normalized (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  simp only [normalized, inner_smul_left, inner_smul_right, cmode_gram, Complex.conj_ofReal]
  split
  · subst b
    have hc : ((scal a : ℂ)^2) * (mass a : ℂ) = 1 := by
      exact_mod_cast scal_sq_mul a
    calc
      _ = (scal a : ℂ)^2 * (mass a : ℂ) := by ring
      _ = _ := hc
  · simp

theorem span_normalized_eq :
    Submodule.span ℂ (Set.range (normalized (ι := ι))) =
      Submodule.span ℂ (Set.range (cmode (ι := ι))) := by
  apply le_antisymm <;> apply Submodule.span_le.2
  · rintro _ ⟨a,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  · rintro _ ⟨a,rfl⟩
    have ha : (scal a : ℂ) ≠ 0 := by exact_mod_cast (scal_pos a).ne'
    change cmode a ∈ Submodule.span ℂ (Set.range (normalized (ι := ι)))
    have hm : (scal a : ℂ)⁻¹ • normalized a ∈
        Submodule.span ℂ (Set.range (normalized (ι := ι))) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
    rw [normalized, smul_smul, inv_mul_cancel₀ ha, one_smul] at hm
    exact hm

/-- Normalized polynomial Hermite functions are a Hilbert basis for the
actual finite-product Gaussian L², not an abstract completion by definition. -/
def hermiteBasis : HilbertBasis (ι → ℕ) ℂ (Lp ℂ 2 (law ι)) := by
  refine HilbertBasis.mk orthonormal_normalized ?_
  rw [span_normalized_eq, Submodule.dense_iff_topologicalClosure_eq_top.mp dense_cmodes]

theorem hermiteBasis_apply (a : ι → ℕ) :
    (hermiteBasis (ι := ι)) a = normalized a := by
  unfold hermiteBasis
  exact congrFun (HilbertBasis.coe_mk _ _) a

#print axioms cmode_gram
#print axioms orthonormal_normalized
#print axioms hermiteBasis_apply
end BKLMHermiteBasis
