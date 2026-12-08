module

public import BKLMCanonicalPaddedMarginal
public import BKLMGaussianHeadDensity

@[expose] public section


open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
namespace BKLMCanonicalHeadPositivity
open BKLMHigherResidualPSD BKLMHigherCoefficient BKLMCanonicalPaddedMarginal

variable {L H : Type*} [AddCommGroup H] [TopologicalSpace H]
variable (S : H →+ H) (hS : Continuous S)

/-- The right summand drives only the continuous residual shifts; across all
grades the common left summand has already been normalized to variance 1/12. -/
def shift (d : L → ℕ) (x : (L × I → ℝ) × H) (r : Fin 3) :
    (L × Fin 3 → ℝ) × H :=
  (fun p => ∑ e : I, unifiedCoefficient (d p.1) (r,p.2) (.inr e) * x.1 (p.1,e),
   (![0, id, S] : Fin 3 → H → H) r x.2)

include hS in
theorem shift_continuous (d : L → ℕ) : Continuous (shift S d) := by
  apply continuous_pi
  intro r
  apply Continuous.prodMk
  · apply continuous_pi
    intro p
    fun_prop
  · fin_cases r
    · exact continuous_const
    · exact continuous_snd
    · exact hS.comp continuous_snd

omit [TopologicalSpace H] in
theorem shift_origin (d : L → ℕ) : shift S d (0,0) = 0 := by
  funext r
  fin_cases r <;> simp [shift, Pi.zero_def]

theorem standard_ac_shared {K : Type*} [Fintype K] :
    Measure.pi (fun _ : K => gaussianReal 0 1) ≪
      Measure.pi (fun _ : K => gaussianReal 0 (1/12)) := by
  let v : K → ℝ≥0 := fun _ => 1/12
  let w : K → ℝ≥0 := fun _ => 1
  have hv (i : K) : v i ≠ 0 := by norm_num [v]
  have hw (i : K) : w i ≠ 0 := by norm_num [w]
  change Measure.pi (fun i => gaussianReal 0 (w i)) ≪
    Measure.pi (fun i => gaussianReal 0 (v i))
  rw [BKLMGaussianHeadDensity.law_density v hv, BKLMGaussianHeadDensity.law_density w hw]
  apply (withDensity_absolutelyContinuous _ _).trans
  exact withDensity_absolutelyContinuous'
    ((BKLMGaussianHeadDensity.continuous_density v).measurable.ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (BKLMGaussianHeadDensity.density_pos v hv x)).ne')

variable [Fintype L] [IsTopologicalAddGroup H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [CompactSpace H] [PseudoMetrizableSpace H]

include hS in
/-- Any positive one-role standard-Gaussian–Haar head set is hit by all
three roles with positive probability, for the same split used in the
actual Gaussian finite marginals, with arbitrary mixed grades. -/
theorem mixed_head_hit (d : L → ℕ) (ν : Measure H)
    [IsProbabilityMeasure ν] [Measure.IsAddHaarMeasure ν]
    (B : Set ((L × Fin 3 → ℝ) × H)) (hB : MeasurableSet B)
    (hBpos : 0 < ((Measure.pi fun _ : L × Fin 3 => gaussianReal 0 1).prod ν) B) :
    0 < ((((Measure.pi fun _ : L × I => gaussianReal 0 1).prod ν).map (shift S d)).prod
      ((Measure.pi fun _ : L × Fin 3 => gaussianReal 0 (1/12)).prod ν))
        {p | ∀ j, p.2 + p.1 j ∈ B} := by
  have hac :
      ((Measure.pi fun _ : L × Fin 3 => gaussianReal 0 1).prod ν) ≪
      ((Measure.pi fun _ : L × Fin 3 => gaussianReal 0 (1/12)).prod ν) :=
    standard_ac_shared.prod (Measure.AbsolutelyContinuous.rfl)
  have hb :
      0 < ((Measure.pi fun _ : L × Fin 3 => gaussianReal 0 (1/12)).prod ν) B :=
    pos_iff_ne_zero.mpr fun h => hBpos.ne' (hac h)
  exact BKLMGaussianHeadDensity.gaussian_haar_head_hit ν (fun _ => 1/12)
    (fun _ => by norm_num) (fun _ => 1) (fun _ => by norm_num)
    (shift S d) (shift_continuous S hS d) (shift_origin S d) B hB hb

/-- Split one unmasked role into precisely the shared and residual streams
used by the finite-head theorem. The masks and factorial scales are part of
the later same observable, not part of the Gaussian–Haar role law. -/
theorem unmaskedRole_split (d : ℕ) (r s : Fin 3) (x : Seed → ℝ) :
    unmaskedRole d r x s = Real.sqrt (1/12) * x (.inl s) +
      ∑ e : I, unifiedCoefficient d (r,s) (.inr e) * x (.inr e) := by
  unfold unmaskedRole
  rw [Fintype.sum_sum_type]
  simp_rw [unified_left, ite_mul, zero_mul]
  congr 1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

#print axioms unmaskedRole_split
#print axioms mixed_head_hit
end BKLMCanonicalHeadPositivity
