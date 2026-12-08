module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Tactic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

@[expose] public section


open scoped InnerProductSpace ENNReal

namespace BKLMEnergyIncrement

section Hilbert

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {U V : Submodule 𝕜 E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The component gained by refining a projected factor is orthogonal to the old factor. -/
theorem gained_inner_eq_zero (huv : U ≤ V) (x : E) (w : E) (hw : w ∈ U) :
    ⟪V.starProjection x - U.starProjection x, w⟫_𝕜 = 0 := by
  have h₁ := U.starProjection_inner_eq_zero x w hw
  have h₂ := V.starProjection_inner_eq_zero x w (huv hw)
  rw [inner_sub_left] at h₁ h₂ ⊢
  exact sub_eq_zero.mpr ((sub_eq_zero.mp h₂).symm.trans (sub_eq_zero.mp h₁))

/-- Exact energy increment for nested closed factors. -/
theorem projection_pythagoras (huv : U ≤ V) (x : E) :
    ‖V.starProjection x‖ ^ 2 =
      ‖U.starProjection x‖ ^ 2 + ‖V.starProjection x - U.starProjection x‖ ^ 2 := by
  have ho := gained_inner_eq_zero huv x (U.starProjection x) (U.starProjection_apply_mem x)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [sub_add_cancel] at he
  simpa only [add_comm, pow_two] using he

/-- A unit-norm witness in the new factor transfers residual correlation into energy. -/
theorem projection_energy_increment (huv : U ≤ V) (x w : E) (hw : w ∈ V)
    (hwNorm : ‖w‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : δ ≤ ‖⟪x - U.starProjection x, w⟫_𝕜‖) :
    ‖U.starProjection x‖ ^ 2 + δ ^ 2 ≤ ‖V.starProjection x‖ ^ 2 := by
  have hinner : ⟪x - U.starProjection x, w⟫_𝕜 =
      ⟪V.starProjection x - U.starProjection x, w⟫_𝕜 := by
    have hz := V.starProjection_inner_eq_zero x w hw
    rw [inner_sub_left] at hz
    rw [inner_sub_left, inner_sub_left, sub_eq_zero.mp hz]
  rw [projection_pythagoras huv x]
  have hbound := norm_inner_le_norm (𝕜 := 𝕜) (V.starProjection x - U.starProjection x) w
  rw [hinner] at hc
  have he : δ ≤ ‖V.starProjection x - U.starProjection x‖ :=
    hc.trans (hbound.trans ((mul_le_mul_of_nonneg_left hwNorm (norm_nonneg _)).trans_eq (mul_one _)))
  gcongr

end Hilbert

section Iteration

variable {S : Type*} [Preorder S]

/-- A uniformly bounded energy cannot admit better refinements everywhere that the target fails. -/
theorem exists_refinement_of_energy_increment (energy : S → ℝ) (good : S → Prop)
    (K η : ℝ) (hη : 0 < η) (hbound : ∀ s, energy s ≤ K)
    (hstep : ∀ s, ¬ good s → ∃ t, s ≤ t ∧ energy s + η ≤ energy t)
    (s₀ : S) : ∃ s, s₀ ≤ s ∧ good s := by
  by_contra! hn
  have chain : ∀ n : ℕ, ∃ s, s₀ ≤ s ∧ energy s₀ + (n : ℝ) * η ≤ energy s := by
    intro n
    induction n with
    | zero => exact ⟨s₀, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨s, hs, hen⟩ := ih
      obtain ⟨t, hst, htent⟩ := hstep s (hn s hs)
      refine ⟨t, hs.trans hst, ?_⟩
      push_cast
      linarith
  obtain ⟨n, hn'⟩ := exists_nat_gt ((K - energy s₀) / η)
  obtain ⟨s, _, hs⟩ := chain n
  have hg := (div_lt_iff₀ hη).mp hn'
  linarith [hbound s]

/-- Once every requested precision admits a refinement, the refinements can be
chosen as one nested tower, with no assumption that success of earlier stages persists. -/
theorem exists_refinement_tower (good : ℕ → S → Prop)
    (h : ∀ k s, ∃ t, s ≤ t ∧ good k t) (s₀ : S) :
    ∃ seq : ℕ → S, s₀ ≤ seq 0 ∧ Monotone seq ∧ ∀ n, good n (seq n) := by
  classical
  choose next hle hgood using h
  let seq : ℕ → S := Nat.rec (next 0 s₀) (fun n s => next (n + 1) s)
  refine ⟨seq, hle 0 s₀, monotone_nat_of_le_succ (fun n => ?_), fun n => ?_⟩
  · exact hle (n + 1) (seq n)
  · cases n with
    | zero => exact hgood 0 s₀
    | succ n => exact hgood (n + 1) (seq n)

end Iteration

section ConditionalExpectation

open MeasureTheory
open scoped MeasureTheory

variable {X : Type*} [m₀ : MeasurableSpace X] {μ : Measure X}
variable {m n : MeasurableSpace X} (hm : m ≤ m₀) (hn : n ≤ m₀)
variable {𝕜 : Type*} [RCLike 𝕜]

/-- The (L^2) conditional expectation viewed in the ambient (L^2). -/
noncomputable def factorProjection (f : Lp 𝕜 (m := m₀) 2 μ) : Lp 𝕜 (m := m₀) 2 μ :=
  condExpL2 𝕜 𝕜 hm f

theorem lpMeas_mono (hmn : m ≤ n) :
    @lpMeas X 𝕜 𝕜 _ _ _ m m₀ 2 μ ≤ @lpMeas X 𝕜 𝕜 _ _ _ n m₀ 2 μ := by
  intro f hf
  obtain ⟨g, hg, heq⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hf
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨g, hg.mono hmn, heq⟩

theorem factorProjection_pythagoras (hmn : m ≤ n) (f : Lp 𝕜 (m := m₀) 2 μ) :
    ‖factorProjection (m₀ := m₀) hn f‖ ^ 2 =
      ‖factorProjection (m₀ := m₀) hm f‖ ^ 2 + ‖factorProjection (m₀ := m₀) hn f - factorProjection (m₀ := m₀) hm f‖ ^ 2 := by
  have : Fact (m ≤ m₀) := ⟨hm⟩
  have : Fact (n ≤ m₀) := ⟨hn⟩
  exact projection_pythagoras (lpMeas_mono (m₀ := m₀) (μ := μ) (𝕜 := 𝕜) hmn) f

theorem factorProjection_energy_increment (hmn : m ≤ n) (f w : Lp 𝕜 (m := m₀) 2 μ)
    (hw : @AEStronglyMeasurable X 𝕜 _ n m₀ w μ) (hwNorm : ‖w‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : δ ≤ ‖⟪f - factorProjection (m₀ := m₀) hm f, w⟫_𝕜‖) :
    ‖factorProjection (m₀ := m₀) hm f‖ ^ 2 + δ ^ 2 ≤ ‖factorProjection (m₀ := m₀) hn f‖ ^ 2 := by
  have : Fact (m ≤ m₀) := ⟨hm⟩
  have : Fact (n ≤ m₀) := ⟨hn⟩
  exact projection_energy_increment (lpMeas_mono (m₀ := m₀) (μ := μ) (𝕜 := 𝕜) hmn) f w
    (mem_lpMeas_iff_aestronglyMeasurable.mpr hw) hwNorm hδ hc

/-- Identification with ordinary conditional expectation on a finite measure space. -/
theorem factorProjection_ae_eq_condExp [IsFiniteMeasure μ] {f : X → 𝕜}
    (hf : MemLp (m0 := m₀) f 2 μ) :
    factorProjection (m₀ := m₀) hm (hf.toLp f) =ᵐ[μ] μ[f | m] :=
  hf.condExpL2_ae_eq_condExp hm

/-- An unsuccessful admissible factor can be refined by a correlated witness.
Uniformly positive witness size forces the existence of a successful refinement. -/
theorem exists_acceptable_factor
    (f : Lp 𝕜 (m := m₀) 2 μ)
    {ι : Type*} [Preorder ι] (factors : ι → MeasurableSpace X)
    (hambient : ∀ i, factors i ≤ m₀) (hmono : Monotone factors)
    (good : ι → Prop) (δ : ℝ) (hδ : 0 < δ)
    (hstep : ∀ i, ¬ good i → ∃ j, i ≤ j ∧
       ∃ w : Lp 𝕜 (m := m₀) 2 μ, @AEStronglyMeasurable X 𝕜 _ (factors j) m₀ w μ ∧
        ‖w‖ ≤ 1 ∧ δ ≤ ‖⟪f - factorProjection (m₀ := m₀) (hambient i) f, w⟫_𝕜‖)
    (i₀ : ι) :
    ∃ j, i₀ ≤ j ∧ good j := by
  let e : ι → ℝ := fun i => ‖factorProjection (m₀ := m₀) (hambient i) f‖ ^ 2
  apply exists_refinement_of_energy_increment e good (‖f‖ ^ 2) (δ ^ 2) (by positivity) _ _ i₀
  · intro i
    change ‖factorProjection (m₀ := m₀) (hambient i) f‖ ^ 2 ≤ ‖f‖ ^ 2
    have ha := norm_condExpL2_coe_le (𝕜 := 𝕜) (hambient i) f
    change ‖factorProjection (m₀ := m₀) (hambient i) f‖ ≤ ‖f‖ at ha
    gcongr
  · intro i hbad
    obtain ⟨j, hij, w, hwm, hwn, hwc⟩ := hstep i hbad
    exact ⟨j, hij, factorProjection_energy_increment (hambient i) (hambient j)
      (hmono hij) f w hwm hwn hδ.le hwc⟩

/-- A sequence of witness-driven targets can be met by one increasing tower
of factors, even when the witness lower bound depends on the requested precision. -/
theorem exists_acceptable_factor_tower
    (f : Lp 𝕜 (m := m₀) 2 μ)
    {ι : Type*} [Preorder ι] (factors : ι → MeasurableSpace X)
    (hambient : ∀ i, factors i ≤ m₀) (hmono : Monotone factors)
    (good : ℕ → ι → Prop) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hstep : ∀ k i, ¬ good k i → ∃ j, i ≤ j ∧
       ∃ w : Lp 𝕜 (m := m₀) 2 μ, @AEStronglyMeasurable X 𝕜 _ (factors j) m₀ w μ ∧
        ‖w‖ ≤ 1 ∧ δ k ≤ ‖⟪f - factorProjection (m₀ := m₀) (hambient i) f, w⟫_𝕜‖)
    (i₀ : ι) :
    ∃ seq : ℕ → ι, i₀ ≤ seq 0 ∧ Monotone seq ∧ ∀ k, good k (seq k) := by
  exact exists_refinement_tower good
    (fun k i => exists_acceptable_factor f factors hambient hmono (good k) (δ k) (hδ k) (hstep k) i)
    i₀

end ConditionalExpectation

end BKLMEnergyIncrement

#print axioms BKLMEnergyIncrement.gained_inner_eq_zero
#print axioms BKLMEnergyIncrement.projection_pythagoras
#print axioms BKLMEnergyIncrement.projection_energy_increment
#print axioms BKLMEnergyIncrement.exists_refinement_of_energy_increment

#print axioms BKLMEnergyIncrement.factorProjection_pythagoras
#print axioms BKLMEnergyIncrement.factorProjection_energy_increment
#print axioms BKLMEnergyIncrement.factorProjection_ae_eq_condExp

#print axioms BKLMEnergyIncrement.exists_acceptable_factor

#print axioms BKLMEnergyIncrement.exists_refinement_tower
#print axioms BKLMEnergyIncrement.exists_acceptable_factor_tower
