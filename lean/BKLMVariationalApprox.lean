module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.MeasureTheory.Function.L2Space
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


open Filter Topology
open scoped InnerProductSpace

namespace BKLMVariationalApprox

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def loss (f a : E) : ℝ := ‖f - a‖ ^ 2

noncomputable def midpoint (a b : E) : E := (1 / 2 : ℝ) • (a + b)

/-- The exact midpoint loss identity controls how far two near-minimizers can be apart. -/
theorem midpoint_identity (f a b : E) :
    4 * loss f (midpoint a b) + ‖a - b‖ ^ 2 = 2 * (loss f a + loss f b) := by
  have hadd : (f - a) + (f - b) = (2 : ℝ) • (f - midpoint a b) := by
    unfold midpoint
    module
  have hsub : (f - a) - (f - b) = -(a - b) := by abel
  have h := parallelogram_law_with_norm ℝ (f - a) (f - b)
  rw [hadd, hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at h
  unfold loss
  nlinarith [h]

theorem norm_sub_sq_le_near_min (f a b : E) (m e₁ e₂ : ℝ)
    (hm : m ≤ loss f (midpoint a b)) (ha : loss f a ≤ m + e₁)
    (hb : loss f b ≤ m + e₂) :
    ‖a - b‖ ^ 2 ≤ 2 * (e₁ + e₂) := by
  linarith [midpoint_identity f a b]

/-- The permitted error for the nth candidate in the countable selection. -/
noncomputable def tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem tendsto_tol : Tendsto tol atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Once the chosen candidates have been realized on one law, near optimality
and the midpoint test alone give a limit realizing the original infimum. -/
theorem converges_countable_near_min [CompleteSpace E] (f : E) (m : ℝ) (a : ℕ → E)
    (hlower : ∀ n, m ≤ loss f (a n)) (hupper : ∀ n, loss f (a n) ≤ m + tol n)
    (hmid : ∀ i j, m ≤ loss f (midpoint (a i) (a j))) :
    ∃ g, Tendsto a atTop (𝓝 g) ∧ loss f g = m := by
  have hc : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε₂ : 0 < ε^2 / 4 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_tol.eventually (gt_mem_nhds hε₂))
    refine ⟨N, ?_⟩
    intro i hi j hj
    rw [dist_eq_norm]
    have hh := norm_sub_sq_le_near_min f (a i) (a j) m _ _ (hmid i j) (hupper i) (hupper j)
    have hs : ‖a i - a j‖ ^ 2 < ε ^ 2 := by linarith [hN i hi, hN j hj]
    exact lt_of_not_ge (fun hn => (not_lt_of_ge (sq_le_sq₀ hε.le (norm_nonneg _)|>.2 hn)) hs)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  have hl : Tendsto (fun n => loss f (a n)) atTop (𝓝 (loss f g)) :=
    (continuous_const.sub continuous_id).norm.pow 2 |>.continuousAt.tendsto.comp hg
  have hu : Tendsto (fun n : ℕ => m + tol n) atTop (𝓝 m) := by
    simpa using tendsto_const_nhds.add tendsto_tol
  have ht : Tendsto (fun n => loss f (a n)) atTop (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu hlower hupper
  exact ⟨g, hg, tendsto_nhds_unique hl ht⟩

/-- Select countably many abstract finite feature labels before constructing their joint law.
The approximate scores and all subsequent midpoint/readout arguments retain this fixed family. -/
theorem exists_countable_label_selection {A : Type*} [Nonempty A]
    (cost : A → ℝ) (hb : BddBelow (Set.range cost)) :
    ∃ a : ℕ → A, ∀ n, sInf (Set.range cost) ≤ cost (a n) ∧
      cost (a n) < sInf (Set.range cost) + tol n := by
  have hchoose (n : ℕ) : ∃ x, cost x < sInf (Set.range cost) + tol n := by
    have ht := lt_add_of_pos_right (sInf (Set.range cost)) (show 0 < tol n by
      unfold tol
      positivity)
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) ht
    exact ⟨x, hx⟩
  choose a ha using hchoose
  exact ⟨a, fun n => ⟨csInf_le hb ⟨a n, rfl⟩, ha n⟩⟩

/-- Construct the countable family of approximants in a not-necessarily-closed class.
The conclusion keeps the actual sequence for collecting its finite feature sets. -/
theorem exists_countable_minimizers [CompleteSpace E] (f : E) (S : Set E)
    (hne : S.Nonempty) (hmid : ∀ a ∈ S, ∀ b ∈ S, midpoint a b ∈ S) :
    ∃ (g : E) (a : ℕ → E),
      (∀ n, a n ∈ S) ∧ Tendsto a atTop (𝓝 g) ∧
      loss f g = sInf (loss f '' S) ∧
      ∀ n, loss f (a n) < sInf (loss f '' S) + tol n := by
  let m := sInf (loss f '' S)
  have hn : (loss f '' S).Nonempty := hne.image _
  have hb : BddBelow (loss f '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, _, rfl⟩
    exact sq_nonneg _
  have hm (x : E) (hx : x ∈ S) : m ≤ loss f x := csInf_le hb ⟨x, hx, rfl⟩
  have hchoose (n : ℕ) : ∃ x ∈ S, loss f x < m + tol n := by
    have ht : m < m + tol n := lt_add_of_pos_right _ (by unfold tol; positivity)
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hn ht
    exact ⟨x, hx, hy⟩
  choose a ha hap using hchoose
  obtain ⟨g, hg, hcost⟩ := converges_countable_near_min f m a (fun n => hm _ (ha n))
    (fun n => (hap n).le) (fun i j => hm _ (hmid _ (ha i) _ (ha j)))
  exact ⟨g, a, ha, hg, hcost, hap⟩

theorem loss_perturbation (f a w : E) (t : ℝ) :
    loss f (a + t • w) = loss f a - 2 * t * ⟪f-a,w⟫_ℝ + t^2 * ‖w‖^2 := by
  unfold loss
  rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- A witness may live on an enlarged law. It need not belong to the original approximant
class; it suffices that each perturbation costs at least the original optimal loss. -/
theorem residual_inner_eq_zero (f g w : E) (a : ℕ → E) (m : ℝ)
    (ha : Tendsto a atTop (𝓝 g)) (hg : loss f g = m)
    (hpert : ∀ (n : ℕ) (t : ℝ), m ≤ loss f (a n + t • w)) :
    ⟪f-g,w⟫_ℝ = 0 := by
  have hlimit (t : ℝ) : m ≤ loss f (g + t • w) := by
    have hT : Tendsto (fun n => loss f (a n + t • w)) atTop (𝓝 (loss f (g+t • w))) :=
      ((continuous_const.sub (continuous_id.add continuous_const)).norm.pow 2).continuousAt.tendsto.comp ha
    exact ge_of_tendsto hT (Eventually.of_forall (fun n => hpert n t))
  let d := ⟪f-g,w⟫_ℝ
  let B := ‖w‖ ^ 2
  have hB : 0 < B+1 := by dsimp [B]; positivity
  have ht := hlimit (d/(B+1))
  rw [loss_perturbation, hg] at ht
  change m ≤ m - 2 * (d/(B+1)) * d + (d/(B+1)) ^ 2 * B at ht
  have hp := mul_le_mul_of_nonneg_right ht (sq_nonneg (B+1))
  field_simp at hp
  have hz : 0 ≤ d^2 * B := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  by_contra hd
  have hpos : 0 < d^2 := sq_pos_of_ne_zero hd
  nlinarith

end Hilbert

section Clip

def clip01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clip01_mem (x : ℝ) : clip01 x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem lipschitz_clip01 : LipschitzWith 1 clip01 :=
  (LipschitzWith.id.const_min 1).const_max 0

/-- Pointwise clipping can only improve the least-squares objective. -/
theorem clip01_loss_le {f x : ℝ} (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1) :
    (f-clip01 x)^2 ≤ (f-x)^2 := by
  unfold clip01
  rcases le_or_gt 0 x with hx | hx
  · rcases le_or_gt x 1 with hy | hy
    · rw [min_eq_right hy, max_eq_right hx]
    · rw [min_eq_left hy.le, max_eq_right zero_le_one]
      nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ x+1-2*f by linarith)]
  · rw [min_eq_right (show x ≤ 1 by linarith), max_eq_left hx.le]
    nlinarith [mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ 2*f-x by linarith)]

end Clip

section L2

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem clip01_zero : clip01 0 = 0 := by simp [clip01]

noncomputable def clipL2 (a : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  lipschitz_clip01.compLp clip01_zero a

theorem coe_clipL2 (a : Lp ℝ 2 μ) :
    clipL2 a =ᵐ[μ] clip01 ∘ a :=
  lipschitz_clip01.coeFn_compLp clip01_zero a

theorem clipL2_eq_of_ae_mem (a : Lp ℝ 2 μ)
    (ha : ∀ᵐ x ∂μ, a x ∈ Set.Icc (0 : ℝ) 1) :
    clipL2 a = a := by
  apply Lp.ext
  filter_upwards [coe_clipL2 a, ha] with x hx hm
  exact hx.trans (by simp [clip01, min_eq_right hm.2, max_eq_right hm.1])

theorem ae_mem_clipL2 (a : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, clipL2 a x ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [coe_clipL2 a] with x hx
  rw [hx]
  exact clip01_mem _

/-- The actual L² clipping class is closed, so the limit has a bounded version. -/
theorem ae_mem_of_L2_tendsto (a : ℕ → Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
    (ht : Tendsto a atTop (𝓝 g)) (hb : ∀ n, ∀ᵐ x ∂μ, a n x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, g x ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : Continuous (clipL2 : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
    lipschitz_clip01.continuous_compLp clip01_zero
  have hh := hc.continuousAt.tendsto.comp ht
  have he (n : ℕ) : clipL2 (a n) = a n := clipL2_eq_of_ae_mem _ (hb n)
  have hh' : Tendsto a atTop (𝓝 (clipL2 g)) := by simpa [Function.comp_def, he] using hh
  rw [tendsto_nhds_unique ht hh']
  exact ae_mem_clipL2 g

theorem loss_eq_integral (f a : Lp ℝ 2 μ) :
    loss f a = ∫ x, (f x - a x) ^ 2 ∂μ := by
  unfold loss
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f a] with x hx
  change (f-a) x = f x - a x at hx
  rw [real_inner_self_eq_norm_sq, hx, Real.norm_eq_abs, sq_abs]

theorem L2_loss_clip_le (f a : Lp ℝ 2 μ)
    (hf : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) 1) :
    loss f (clipL2 a) ≤ loss f a := by
  simp only [loss_eq_integral]
  apply integral_mono_ae
  · exact ((Lp.memLp f).sub (Lp.memLp (clipL2 a))).integrable_sq
  · exact ((Lp.memLp f).sub (Lp.memLp a)).integrable_sq
  · filter_upwards [hf, coe_clipL2 a] with x hx he
    rw [he]
    exact clip01_loss_le hx.1 hx.2

/-- A clipped finite witness may enlarge the law. The optimum carries no residual
correlation with that witness whenever its clipped perturbations are admissible. -/
theorem integral_residual_eq_zero (f g w : Lp ℝ 2 μ) (a : ℕ → Lp ℝ 2 μ) (m : ℝ)
    (hf : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) 1)
    (ha : Tendsto a atTop (𝓝 g)) (hg : loss f g = m)
    (hpert : ∀ (n : ℕ) (t : ℝ), m ≤ loss f (clipL2 (a n + t • w))) :
    (∫ x, (f x - g x) * w x ∂μ) = 0 := by
  have he := residual_inner_eq_zero f g w a m ha hg
    (fun n t => (hpert n t).trans (L2_loss_clip_le f _ hf))
  rw [L2.inner_def] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g] with x hx
  change (f-g) x = f x - g x at hx
  rw [hx, RCLike.inner_apply]
  simp [mul_comm]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}

noncomputable def pullbackL2 (π : Ξ → Ω) (hπ : MeasurePreserving π ν μ) :
    Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℝ π hπ

theorem loss_pullback (π : Ξ → Ω) (hπ : MeasurePreserving π ν μ) (f a : Lp ℝ 2 μ) :
    loss (pullbackL2 π hπ f) (pullbackL2 π hπ a) = loss f a := by
  unfold loss
  rw [← map_sub, LinearIsometry.norm_map]

/-- The optimizer lives on the feature-only space, even though the loss is
evaluated on a joint law that also includes the density observable. -/
theorem exists_feature_only_minimizer (π : Ξ → Ω) (hπ : MeasurePreserving π ν μ)
    (f : Lp ℝ 2 ν) (m : ℝ) (a : ℕ → Lp ℝ 2 μ)
    (ha : ∀ n, ∀ᵐ x ∂μ, a n x ∈ Set.Icc (0 : ℝ) 1)
    (hlower : ∀ n, m ≤ loss f (pullbackL2 π hπ (a n)))
    (hupper : ∀ n, loss f (pullbackL2 π hπ (a n)) ≤ m + tol n)
    (hmid : ∀ i j, m ≤ loss f (midpoint (pullbackL2 π hπ (a i)) (pullbackL2 π hπ (a j)))) :
    ∃ g : Lp ℝ 2 μ, Tendsto a atTop (𝓝 g) ∧ loss f (pullbackL2 π hπ g) = m ∧
      ∀ᵐ x ∂μ, g x ∈ Set.Icc (0 : ℝ) 1 := by
  let T := pullbackL2 π hπ
  obtain ⟨g', hg', hloss⟩ := converges_countable_near_min f m (fun n => T (a n)) hlower hupper hmid
  have hc' := hg'.cauchySeq
  have hc : CauchySeq a := by
    rw [Metric.cauchySeq_iff] at hc' ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc' ε hε
    exact ⟨N, fun i hi j hj => by simpa only [T.isometry.dist_eq] using hN i hi j hj⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  have ht : Tendsto (fun n => T (a n)) atTop (𝓝 (T g)) :=
    T.continuous.continuousAt.tendsto.comp hg
  have he := tendsto_nhds_unique ht hg'
  exact ⟨g, hg, by rw [show pullbackL2 π hπ g = g' from he]; exact hloss, ae_mem_of_L2_tendsto a g hg ha⟩

/-- Transfer the variational orthogonality test to an enlarged probability space
along the actual measure-preserving prefix map. Only an objective lower bound is
needed for the enlarged clipped candidates, never membership in the original class. -/
theorem integral_residual_eq_zero_pullback (π : Ξ → Ω) (hπ : MeasurePreserving π ν μ)
    (f g : Lp ℝ 2 μ) (w : Lp ℝ 2 ν) (a : ℕ → Lp ℝ 2 μ) (m : ℝ)
    (hf : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) 1)
    (ha : Tendsto a atTop (𝓝 g)) (hg : loss f g = m)
    (hpert : ∀ (n : ℕ) (t : ℝ),
      m ≤ loss (pullbackL2 π hπ f) (clipL2 (pullbackL2 π hπ (a n) + t • w))) :
    (∫ x, (f (π x) - g (π x)) * w x ∂ν) = 0 := by
  let T := pullbackL2 π hπ
  have hf' : ∀ᵐ x ∂ν, T f x ∈ Set.Icc (0 : ℝ) 1 := by
    have hq : T f =ᵐ[ν] f ∘ π := Lp.coeFn_compMeasurePreserving f hπ
    filter_upwards [hq, hπ.quasiMeasurePreserving.ae hf] with x hx hx'
    rw [hx]
    exact hx'
  have he := integral_residual_eq_zero (T f) (T g) w (fun n => T (a n)) m
    hf' (T.continuous.continuousAt.tendsto.comp ha) ((loss_pullback π hπ f g).trans hg) hpert
  rw [← he]
  apply integral_congr_ae
  have hfq : T f =ᵐ[ν] f ∘ π := Lp.coeFn_compMeasurePreserving f hπ
  have hgq : T g =ᵐ[ν] g ∘ π := Lp.coeFn_compMeasurePreserving g hπ
  filter_upwards [hfq, hgq] with x hx hy
  rw [hx, hy]
  rfl

end L2

#print axioms midpoint_identity
#print axioms norm_sub_sq_le_near_min
#print axioms converges_countable_near_min
#print axioms exists_countable_label_selection
#print axioms exists_countable_minimizers
#print axioms loss_perturbation
#print axioms residual_inner_eq_zero
#print axioms lipschitz_clip01
#print axioms clip01_loss_le
#print axioms ae_mem_of_L2_tendsto
#print axioms L2_loss_clip_le
#print axioms integral_residual_eq_zero
#print axioms loss_pullback
#print axioms exists_feature_only_minimizer
#print axioms integral_residual_eq_zero_pullback
end BKLMVariationalApprox
