module

public import BKLMCanonicalGradeOne
public import BKLMCanonicalActualMask
public import BKLMCanonicalGaussianGram

@[expose] public section


open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMCanonicalGradeOneLaw
open BKLMCanonicalGradeOne BKLMCanonicalGaussianGram
open BKLMActualBlockLimits BKLMActualGramModel BKLMActualOrbitRotation
open BKLMActualRoleBlocks BKLMActualOrbitCovariance BKLMOrbitCountable
open BKLMGradeOnePlane BKLMCanonicalActualMask

abbrev Slot := Fin 3 × Fin 3

def coefficientMatrix : Matrix Slot Slot ℝ := fun (r,s) (b,j) => coeff r s b j

/-- This block is built from genuinely independent coordinates, including the
common positive-variance three-dimensional base in seed group zero. -/
theorem law_from_independent_seeds :
    (Measure.pi (fun _ : Slot => gaussianReal 0 1)).map
      (fun seed => clm coefficientMatrix (WithLp.toLp 2 seed)) =
      multivariateGaussian 0 (gram coefficientMatrix) := by
  rw [← Function.comp_def, ← Measure.map_map (clm coefficientMatrix).continuous.measurable
    (PiLp.continuous_toLp 2 (fun _ : Slot => ℝ)).measurable, map_pi_eq_stdGaussian]
  exact matrix_map coefficientMatrix

theorem predicted_covariance (r l s t : Fin 3) (hs : s ≠ 0) (ht : t ≠ 0) :
    gram coefficientMatrix (r,s) (l,t) =
      rho r l * ∑ j, roleTurn r s j * roleTurn l t j := by
  rw [gram_entry, Fintype.sum_prod_type]
  exact covariance_active r l s t hs ht

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
variable (U : Ultrafilter ℕ)
variable (T : ∀ i : ℕ, EuclideanSpace ℝ (ω i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ω i))
variable (h3 : ∀ i x, (T i).symm ((T i).symm x) = T i x)
variable (hS : ∀ i x, x + (T i).symm x + T i x = 0)
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "W" => fun i => WithLp 2 (V i × V i)
local notation "R" => rotate U (fullRotation T)
variable (a : ℕ → Model U ω 1)

include h3 hS in
theorem active_slot_moving (n : ℕ) (s : Fin 3) (hs : active U T a n s) : s ≠ 0 := by
  intro h
  subst s
  unfold active at hs
  rw [grade_one_no_fixed_slot U T (square_to_symm T h3) hS, inner_zero_left] at hs
  exact zero_ne_one hs

include h3 hS in
theorem actual_grade_one_covariance (n : ℕ) (r l s t : Fin 3)
    (hs : active U T a n s) (ht : active U T a n t) :
    Tendsto (fun i => ∫ x : W i, blockObservation U T a n s r i x *
      blockObservation U T a n t l i x ∂stdGaussian (W i)) (U : Filter ℕ)
      (𝓝 (gram coefficientMatrix (r,s) (l,t))) := by
  rw [predicted_covariance r l s t (active_slot_moving U T h3 hS a n s hs)
    (active_slot_moving U T h3 hS a n t ht)]
  simpa only [pow_one] using same_block_active_limit U T h3 hS a n r l s t hs

#print axioms law_from_independent_seeds
#print axioms actual_grade_one_covariance
end BKLMCanonicalGradeOneLaw
