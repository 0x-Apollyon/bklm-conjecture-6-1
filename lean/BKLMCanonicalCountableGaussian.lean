module

public import BKLMCompat
public import BKLMCanonicalBlockBridge
public import BKLMGradeOneActualCoefficient
public import BKLMHigherActualCoefficient

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMCanonicalCountableGaussian
open BKLMCanonicalBlockArray BKLMCanonicalBlockBridge BKLMCanonicalSeedBlocks
open BKLMActualGramModel BKLMActualCountableOrbit BKLMWickGaugedRoleCovariance
open BKLMHigherCoefficient

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i : ℕ, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
variable (h3 : ∀ i x, (T i).symm ((T i).symm x) = T i x)
variable (hS : ∀ i x, x + (T i).symm x + T i x = 0)
variable (a : ∀ d : ℕ, ℕ → Model U ω (d+1))

def coeff : Index → Seed → ℝ
  | ⟨0,n,s,r⟩ => BKLMGradeOneActualCoefficient.rawCoefficient U T (a 0) n (r,s)
  | ⟨d+1,n,s,r⟩ => BKLMHigherActualCoefficient.rawCoefficient U T (a (d+1)) n (r,s)

include h3 hS in
theorem coeff_match (j l : Index) (h : label j = label l) :
    (∑ i, coeff U T a j i * coeff U T a l i) = predicted U T a j l := by
  rcases j with ⟨d,n,s,r⟩
  rcases l with ⟨e,m,t,l⟩
  have he : d=e := congrArg Prod.fst h
  have hn : n=m := congrArg Prod.snd h
  subst e
  subst m
  rw [predicted, if_pos ⟨rfl,rfl⟩]
  cases d with
  | zero =>
    simpa only [coeff, Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
      using BKLMGradeOneActualCoefficient.raw_pair U T h3 hS (a 0) n (r,s) (l,t)
  | succ d =>
    exact BKLMHigherActualCoefficient.raw_pair U T h3 (a (d+1)) (by omega) n (r,s) (l,t)

include h3 hS in
/-- One literal countable seed array realizes all finite observations
of the original three-role Wick block law, on one ultrafilter. -/
theorem actual_countable_joint_marginals {J : Type*} [Fintype J] [DecidableEq J]
    (q : J → Index) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : ∀ d j, a d j ∈ smallModel U) :
    let obs := probe (label ∘ q) (coeff U T a ∘ q)
    let γ := Measure.infinitePi (fun _ : (ℕ × ℕ) × Seed => gaussianReal 0 1)
    let m : ProbabilityMeasure (EuclideanSpace ℝ J) :=
      ⟨γ.map obs, Measure.isProbabilityMeasure_map (show Measurable obs from by
        unfold obs probe
        apply (WithLp.measurable_toLp 2 (J → ℝ)).comp
        fun_prop).aemeasurable⟩
    Tendsto (BKLMActualFiniteRoleLaw.law (fun j => (q j).grade)
      (fun j => sequence U T a (q j)) (fun i j => rotation (T i) (q j).role))
      (U : Filter ℕ) (𝓝 m) :=
  from_one_block U T h3 hS a q hU ha (coeff U T a) (coeff_match U T h3 hS a)

#print axioms actual_countable_joint_marginals
end BKLMCanonicalCountableGaussian
