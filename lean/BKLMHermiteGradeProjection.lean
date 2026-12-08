module

public import BKLMRealHermiteDegreeSpan
public import BKLMWickGradeSurjective
public import BKLMHermiteComplete

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace BKLMHermiteGradeProjection
open BKLMHermiteTensor BKLMHermiteComplete BKLMWickHermiteGrade BKLMWickGradeSurjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

def series (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ a ∈ t, c a * mode a x

def band (t : Finset (ι → ℕ)) (k : ℕ) := t.filter (fun a => degree a = k)

omit [DecidableEq ι] in
theorem band_in_grade (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (k : ℕ) :
    series (band t k) c ∈ graded Finset.univ k := by
  have hs : series (band t k) c = ∑ a ∈ band t k, c a • mode a := by
    funext x
    simp [series,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hs]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨a,⟨(Finset.mem_filter.mp ha).2,by simp⟩,rfl⟩

omit [DecidableEq ι] in
theorem series_memLp (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    MemLp (series t c) 2 (law ι) := by
  unfold series
  exact memLp_finsetSum _ fun a _ => (memLp_mode a).const_mul (c a)

omit [DecidableEq ι] in
theorem series_pair (s t : Finset (ι → ℕ)) (c d : (ι → ℕ) → ℝ) :
    (∫ x, series s c x * series t d x ∂law ι) =
      ∑ a ∈ s, ∑ b ∈ t, (c a*d b) * ∫ x, mode a x * mode b x ∂law ι := by
  have hs (x : ι → ℝ) : series s c x * series t d x =
      ∑ a ∈ s, ∑ b ∈ t, (c a*d b) * (mode a x * mode b x) := by
    unfold series
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hi (a b : ι → ℕ) :
      Integrable (fun x => (c a*d b) * (mode a x * mode b x)) (law ι) :=
    ((memLp_mode a).integrable_mul (memLp_mode b)).const_mul _
  simp_rw [hs]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  simp_rw [integral_const_mul]

omit [DecidableEq ι] in
theorem band_self_test (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (k : ℕ) :
    (∫ x, series (band t k) c x * series (band t k) c x ∂law ι) =
    ∫ x, series t c x * series (band t k) c x ∂law ι := by
  rw [series_pair, series_pair]
  simp_rw [integral_mode_mul_mode]
  rw [band, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hk : degree a = k
  · rw [if_pos hk]
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hab : a ≠ b := fun e => hk (e ▸ (Finset.mem_filter.mp hb).2)
    rw [if_neg hab, mul_zero]

/-- An actual polynomial grade in the standard Gaussian law comes with
a finite Wick realization and the orthogonal self-test identity. -/
theorem polynomial_band (p : MvPolynomial ι ℝ) (D : ℕ) (hD : p.totalDegree ≤ D) :
    ∃ (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ),
      (∀ a ∈ t, degree a ≤ D) ∧
      (∀ x : ι → ℝ, MvPolynomial.eval x p = series t c x) ∧
      ∀ k, ∃ (l : ℕ) (e : Fin l → ℝ) (w : Fin l → V),
        (∀ x : V, BKLMWickPureTensor.wick k e w x = series (band t k) c x.ofLp) ∧
        (∫ x, (BKLMWickPureTensor.wick k e w x)^2 ∂stdGaussian V) =
        ∫ x, MvPolynomial.eval x.ofLp p * BKLMWickPureTensor.wick k e w x ∂stdGaussian V := by
  obtain ⟨t,c,ht,hp⟩ := BKLMRealHermiteDegreeSpan.polynomial_expansion p D hD
  refine ⟨t,c,ht,hp,fun k => ?_⟩
  obtain ⟨l,e,w,hw⟩ := grade_realizable k _ (band_in_grade t c k)
  have hW (x : V) : BKLMWickPureTensor.wick k e w x = series (band t k) c x.ofLp := by
    simpa using hw x.ofLp
  refine ⟨l,e,w,hW,?_⟩
  simp_rw [hW,hp,pow_two]
  rw [← map_pi_eq_stdGaussian]
  rw [integral_map (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → V)).aemeasurable,
    integral_map (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → V)).aemeasurable]
  · exact band_self_test t c k
  all_goals
    have hC (s : Finset (ι → ℕ)) : Continuous (series s c) := by
      unfold series
      exact continuous_finsetSum _ (fun a _ => continuous_const.mul (continuous_mode a))
    exact (((hC _).comp (PiLp.continuous_ofLp _ _)).mul
      ((hC _).comp (PiLp.continuous_ofLp _ _))).aestronglyMeasurable

#print axioms polynomial_band
end BKLMHermiteGradeProjection
