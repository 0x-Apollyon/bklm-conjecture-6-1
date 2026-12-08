module

public import BKLMCompat
public import BKLMPhasePair
public import Mathlib.Data.Fin.Tuple.Basic
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open BoundedContinuousFunction MeasureTheory
open scoped BoundedContinuousFunction ComplexConjugate NNReal

noncomputable section
namespace BKLMCylinderTests

variable {A : Type*}

def read {n : ℕ} (j : Fin n → A) : C(A → ℂ, Fin n → ℂ) :=
  ⟨fun x i => x (j i), continuous_pi (fun i => continuous_apply (j i))⟩

def restrictTuple {n m : ℕ} (j : Fin n → Fin m) : C(Fin m → ℂ, Fin n → ℂ) := read j

theorem restrict_lipschitz {n m : ℕ} (j : Fin n → Fin m) :
    LipschitzWith 1 (restrictTuple j) := by
  apply LipschitzWith.of_edist_le
  intro x y
  apply edist_pi_le_iff.mpr
  intro i
  exact edist_le_pi_edist x y (j i)

theorem bounded_mul_lipschitz {Z : Type*} [PseudoMetricSpace Z]
    (f g : Z →ᵇ ℂ) (K L : ℝ≥0) (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    LipschitzWith (K*‖g‖₊+‖f‖₊*L) (f*g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [mul_apply, dist_eq_norm, NNReal.coe_add, NNReal.coe_mul, coe_nnnorm]
  calc
    ‖f x*g x-f y*g y‖ = ‖(f x-f y)*g x+f y*(g x-g y)‖ := by congr 1; ring
    _ ≤ ‖f x-f y‖*‖g x‖ + ‖f y‖*‖g x-g y‖ := by
      simpa only [norm_mul] using norm_add_le ((f x-f y)*g x) (f y*(g x-g y))
    _ ≤ ((K:ℝ)*dist x y)*‖g‖ + ‖f‖*((L:ℝ)*dist x y) := by
      apply add_le_add
      · exact mul_le_mul (by simpa [dist_eq_norm] using hf.dist_le_mul x y)
          (g.norm_coe_le_norm x) (norm_nonneg _) (by positivity)
      · exact mul_le_mul (f.norm_coe_le_norm y)
          (by simpa [dist_eq_norm] using hg.dist_le_mul x y) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

/-- A cylinder can read any finite list of coordinates, with repetition allowed.
The finite-coordinate test must be bounded and Lipschitz in the sup metric. -/
def cylinder : Submonoid ((A → ℂ) →ᵇ ℂ) where
  carrier := {f | ∃ (n : ℕ) (j : Fin n → A) (g : (Fin n → ℂ) →ᵇ ℂ) (K : ℝ≥0),
    LipschitzWith K g ∧ f = g.compContinuous (read j)}
  one_mem' := by
    change ∃ (n : ℕ) (j : Fin n → A) (g : (Fin n → ℂ) →ᵇ ℂ) (K : ℝ≥0),
      LipschitzWith K g ∧ 1 = g.compContinuous (read j)
    refine ⟨0, Fin.elim0, 1, 0, ?_, ?_⟩
    · exact LipschitzWith.const 1
    · ext x
      rfl
  mul_mem' := by
    intro f g hf hg
    obtain ⟨m,i,p,K,hp,rfl⟩ := hf
    obtain ⟨n,j,q,L,hq,rfl⟩ := hg
    let p' := p.compContinuous (restrictTuple (Fin.castAdd n))
    let q' := q.compContinuous (restrictTuple (Fin.natAdd m))
    have hp' : LipschitzWith K p' := by
      change LipschitzWith K (p ∘ restrictTuple (Fin.castAdd n))
      simpa only [mul_one] using hp.comp (restrict_lipschitz (Fin.castAdd n))
    have hq' : LipschitzWith L q' := by
      change LipschitzWith L (q ∘ restrictTuple (Fin.natAdd m))
      simpa only [mul_one] using hq.comp (restrict_lipschitz (Fin.natAdd m))
    refine ⟨m+n, Fin.append i j, p'*q', K*‖q'‖₊+‖p'‖₊*L,
      bounded_mul_lipschitz _ _ _ _ hp' hq', ?_⟩
    ext x
    have h₁ : (fun a => x (Fin.append i j (Fin.castAdd n a))) = fun a => x (i a) := by
      funext a; rw [Fin.append_left]
    have h₂ : (fun a => x (Fin.append i j (Fin.natAdd m a))) = fun a => x (j a) := by
      funext a; rw [Fin.append_right]
    change p (fun a => x (i a)) * q (fun a => x (j a)) =
      p (fun a => x (Fin.append i j (Fin.castAdd n a))) *
        q (fun a => x (Fin.append i j (Fin.natAdd m a)))
    rw [h₁,h₂]

theorem cylinder_star (f : (A → ℂ) →ᵇ ℂ) (hf : f ∈ cylinder) : star f ∈ cylinder := by
  obtain ⟨n,j,p,K,hp,rfl⟩ := hf
  refine ⟨n,j,star p,K, ?_, ?_⟩
  · change LipschitzWith K (conj ∘ p)
    simpa only [one_mul] using Complex.isometry_conj.lipschitz.comp hp
  · ext x
    rfl

def clippedDistance (z : ℂ) : ℂ → ℂ := fun w => (min (dist z w) 1 : ℝ)

theorem clipped_lip (z : ℂ) : LipschitzWith 1 (clippedDistance z) := by
  have h : LipschitzWith 1 (fun w => min (dist z w) 1) := by
    simpa only [max_self] using (LipschitzWith.dist_right z).min
      (LipschitzWith.const' (K := 1) (1 : ℝ))
  change LipschitzWith 1 ((RCLike.ofReal : ℝ → ℂ) ∘ fun w => min (dist z w) 1)
  simpa only [one_mul] using (RCLike.lipschitzWith_ofReal (K := ℂ)).comp h

theorem clippedTuple_lip (z : ℂ) :
    LipschitzWith 1 (fun x : Fin 1 → ℂ => clippedDistance z (x 0)) := by
  apply LipschitzWith.of_edist_le
  intro x y
  have h := (clipped_lip z) (x 0) (y 0)
  simp only [ENNReal.coe_one, one_mul] at h
  exact h.trans (edist_le_pi_edist x y 0)

def clippedRead (z : ℂ) : (Fin 1 → ℂ) →ᵇ ℂ := by
  let f : (Fin 1 → ℂ) → ℂ := fun x => clippedDistance z (x 0)
  have hf : LipschitzWith 1 f := clippedTuple_lip z
  refine BoundedContinuousFunction.mkOfBound ⟨f, hf.continuous⟩ 2 ?_
  intro x y
  have hnorm (w : Fin 1 → ℂ) : ‖f w‖ ≤ 1 := by
    change ‖((min (dist z (w 0)) 1 : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg (by norm_num))]
    exact min_le_right _ _
  apply (dist_le_norm_add_norm _ _).trans
  change ‖f x‖ + ‖f y‖ ≤ 2
  linarith [hnorm x, hnorm y]

theorem cylinder_sep (x y : A → ℂ) (hxy : x ≠ y) : ∃ f ∈ cylinder, f x ≠ f y := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  let p := clippedRead (x i)
  let j : Fin 1 → A := fun _ => i
  refine ⟨p.compContinuous (read j), ⟨1,j,p,1, ?_,rfl⟩, ?_⟩
  · exact clippedTuple_lip (x i)
  · change clippedDistance (x i) (x i) ≠ clippedDistance (x i) (y i)
    have hp : 0 < min (dist (x i) (y i)) 1 := lt_min (dist_pos.mpr hi) (by norm_num)
    intro h
    have he := Complex.ofReal_injective h
    simp only [dist_self, min_eq_left (show (0 : ℝ) ≤ 1 by norm_num)] at he
    linarith

/-- Two phases factor from an entire countable primitive law once the mixed
Fourier tests vanish against bounded Lipschitz tests of finite coordinate lists. -/
theorem factor_of_cylinders {G : Type*} [Group G] [Countable G] [Countable A]
    (μ : Measure (BKLMCompactPhases.Phase G)) [IsProbabilityMeasure μ]
    (ξ : Measure ((BKLMCompactPhases.Phase G × BKLMCompactPhases.Phase G) × (A → ℂ)))
    [IsFiniteMeasure ξ]
    (hμ : ∀ g ≠ 1, ∫ x, BKLMCompactPhases.evaluation g x ∂μ = 0)
    (hξ : ∀ g : G × G, g ≠ 1 → ∀ (n : ℕ) (j : Fin n → A)
      (f : (Fin n → ℂ) →ᵇ ℂ), (∃ K, LipschitzWith K f) →
      ∫ p, BKLMPhasePair.evalPair g p.1 * f (fun i => p.2 (j i)) ∂ξ = 0) :
    ξ = (μ.prod μ).prod (ξ.map Prod.snd) := by
  refine BKLMPhaseJointLaw.factor_of_mixed_zero_monoid
    BKLMPhasePair.evalPair BKLMPhasePair.evalPair_star BKLMPhasePair.evalPair_sep
    cylinder cylinder_star cylinder_sep (μ.prod μ) ξ ?_ ?_
  · intro g hg
    simp_rw [BKLMPhasePair.evalPair_apply]
    rw [integral_prod_mul]
    by_cases h : g.1 = 1
    · have hn : g.2 ≠ 1 := fun hh => hg (Prod.ext h hh)
      rw [hμ _ hn, mul_zero]
    · rw [hμ _ h, zero_mul]
  · intro g hg f hf
    obtain ⟨n,j,p,K,hp,rfl⟩ := hf
    exact hξ g hg n j p ⟨K,hp⟩

/-- The base measure is read from the first marginal of the limit itself.
All other phase measures are identified with it, without constructing a
separate dual-group Haar law. -/
theorem haar_factor_of_cylinders {G : Type*} [Group G] [Countable G] [Countable A]
    (ξ : Measure ((BKLMCompactPhases.Phase G × BKLMCompactPhases.Phase G) × (A → ℂ)))
    [IsProbabilityMeasure ξ]
    (hξ : ∀ g : G × G, g ≠ 1 → ∀ (n : ℕ) (j : Fin n → A)
      (f : (Fin n → ℂ) →ᵇ ℂ), (∃ K, LipschitzWith K f) →
      ∫ p, BKLMPhasePair.evalPair g p.1 * f (fun i => p.2 (j i)) ∂ξ = 0) :
    let μ := ξ.map (fun p => p.1.1)
    μ.IsHaarMeasure ∧ ξ = (μ.prod μ).prod (ξ.map Prod.snd) := by
  let μ := ξ.map (fun p => p.1.1)
  change μ.IsHaarMeasure ∧ _
  have hm : Measurable (fun p : (BKLMCompactPhases.Phase G × BKLMCompactPhases.Phase G) ×
        (A → ℂ) => p.1.1) := measurable_fst.comp measurable_fst
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hz (g : G) (hg : g ≠ 1) : (∫ x, BKLMCompactPhases.evaluation g x ∂μ) = 0 := by
    have hp : (g, (1 : G)) ≠ 1 := fun h => hg (congrArg Prod.fst h)
    have h := hξ (g,1) hp 0 Fin.elim0 1 ⟨0,LipschitzWith.const 1⟩
    change (∫ x, BKLMCompactPhases.evaluation g x ∂ξ.map (fun p => p.1.1)) = 0
    rw [integral_map hm.aemeasurable
      (BKLMCompactPhases.evaluation g).continuous.measurable.aestronglyMeasurable]
    simpa using h
  exact ⟨BKLMCompactPhases.phase_law_haar μ hz, factor_of_cylinders μ ξ hz hξ⟩

#print axioms haar_factor_of_cylinders
#print axioms cylinder_star
#print axioms cylinder_sep
#print axioms factor_of_cylinders
end BKLMCylinderTests
