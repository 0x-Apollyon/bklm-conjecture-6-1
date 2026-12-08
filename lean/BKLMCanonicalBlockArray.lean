module

public import BKLMCanonicalActualMask
public import BKLMActualCountableOrbit

@[expose] public section


open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMCanonicalBlockArray
open BKLMActualGramModel BKLMActualOrbitRotation BKLMActualBlockLimits
open BKLMActualTensorRead BKLMApproximantParts BKLMActualSplitSpan
open BKLMActualRoleBlocks BKLMActualOrbitCovariance BKLMOrbitCountable
open BKLMActualCountableOrbit BKLMActualFiniteCovLimit BKLMWickGaugedRoleCovariance
open BKLMRolePolynomialPhase BKLMSequenceGramCore

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i : ℕ, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
variable (h3 : ∀ i x, (T i).symm ((T i).symm x) = T i x)
variable (hS : ∀ i x, x + (T i).symm x + T i x = 0)
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "W" => fun i => WithLp 2 (V i × V i)
local notation "R" => rotate U (fullRotation T)
variable (a : ∀ d : ℕ, ℕ → Model U ω (d+1))

structure Index where
  grade : ℕ
  block : ℕ
  slot : Fin 3
  role : Fin 3

def target (q : Index) : Model U ω (q.grade+1) :=
  blocks R (a q.grade) q.block q.slot

def sequence (q : Index) : Seq (ω := ω) (q.grade+1) :=
  concrete (rep U (target U T a q))

def predicted (j l : Index) : ℝ :=
  if j.grade = l.grade ∧ j.block = l.block then
    ((j.grade+1).factorial : ℝ) * rho j.role l.role ^ (j.grade+1) *
      ∑ t, (roleTurn j.role j.slot t * roleTurn l.role l.slot t) *
        ⟪blocks R (a j.grade) j.block t, blocks R (a j.grade) j.block t⟫
  else 0

include h3 hS in
theorem entry_limit (j l : Index) :
    Tendsto (fun i => ∫ x : W i,
      (sequence U T a j i).eval (roleMap (rotation (T i) j.role) x) *
      (sequence U T a l i).eval (roleMap (rotation (T i) l.role) x) ∂stdGaussian (W i))
      (U : Filter ℕ) (𝓝 (predicted U T a j l)) := by
  rcases j with ⟨dj,n,s,r⟩
  rcases l with ⟨dl,m,t,l⟩
  by_cases h : dj=dl
  · subst dl
    have H := model_covariance U T h3 hS r l
      (blocks R (a dj) n s) (blocks R (a dj) m t)
    change Tendsto _ _ (𝓝 (if dj=dj ∧ n=m then _ else 0))
    by_cases e : n=m
    · subst m
      rw [if_pos ⟨rfl,rfl⟩]
      rwa [same_block_gram U T (square_to_symm T h3)] at H
    · rw [if_neg (fun z => e z.2)]
      rwa [different_blocks U T (square_to_symm T h3) (a dj) e, mul_zero] at H
  · rw [predicted, if_neg (fun z => h z.1)]
    refine tendsto_const_nhds.congr fun i => ?_
    exact (different_grade (T i) (h3 i) (hS i) r l (by simpa using h) _ _).symm

theorem sequence_small (ha : ∀ d j, a d j ∈ smallModel U) (q : Index)
    (hC : ∀ i x, T i (T i (T i x)) = x) :
    ∀ ε, 0 < ε → ∀ᶠ i in (U : Filter ℕ),
      FlatGood (q.grade+1) (sequence U T a q i).val ε := by
  have hb := (actual_blocks U (fullRotation T) hC (a q.grade) (ha q.grade)).1 q.block q.slot
  intro ε hε
  exact hb ε hε

include h3 hS in
/-- Every finite list of actual block coordinates converges on the original
ultrafilter, with explicit zero cross-block entries across all grades. -/
theorem finite_block_law {J : Type*} [Fintype J] [DecidableEq J]
    (q : J → Index) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : ∀ d j, a d j ∈ smallModel U) :
    let d j := (q j).grade
    let A j := sequence U T a (q j)
    let Q i j := rotation (T i) (q j).role
    Tendsto (BKLMActualFiniteRoleLaw.law d A Q) (U : Filter ℕ)
      (𝓝 (⟨multivariateGaussian (0 : EuclideanSpace ℝ J)
          (Matrix.of (fun j l => predicted U T a (q j) (q l))), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ J))) := by
  dsimp only
  have hC (i : ℕ) (x : V i) : T i (T i (T i x)) = x :=
    (congrArg (T i) (square_to_symm T h3 i x)).trans ((T i).apply_symm_apply x)
  refine actual_from_covariance _ _ _ U hU ?_ (fun j => sequence_small U T a ha (q j) hC)
    _ (fun j l => entry_limit U T h3 hS a (q j) (q l))
  intro j
  let z := target U T a (q j)
  obtain ⟨C,hC⟩ := (rep U z).property.1
  refine ⟨max C 0, le_max_right _ _, fun i => ?_⟩
  exact (hC i).trans (le_max_left _ _)

#print axioms entry_limit
#print axioms finite_block_law
end BKLMCanonicalBlockArray
