module

public import BKLMHermiteGradeProjection

@[expose] public section


open MeasureTheory ProbabilityTheory
noncomputable section
namespace BKLMHermiteBandPairing
open BKLMHermiteGradeProjection BKLMHermiteTensor BKLMHermiteComplete
open BKLMWickHermiteGrade
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

theorem band_test (s t : Finset (ι → ℕ)) (c d : (ι → ℕ) → ℝ) (k : ℕ)
    (ht : ∀ b ∈ t, degree b = k) :
    (∫ x, series (band s k) c x * series t d x ∂law ι) =
    ∫ x, series s c x * series t d x ∂law ι := by
  rw [series_pair, series_pair]
  simp_rw [integral_mode_mul_mode]
  rw [band, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hk : degree a = k
  · rw [if_pos hk]
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hab : a ≠ b := fun e => hk (e ▸ ht b hb)
    rw [if_neg hab, mul_zero]

theorem exists_series_of_grade (k : ℕ) (f : (ι → ℝ) → ℝ) (hf : f ∈ graded Finset.univ k) :
    ∃ (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ),
      (∀ a ∈ s, degree a = k) ∧ f = series s c := by
  classical
  let G := {a : ι → ℕ // degree a = k}
  have hr : mode '' {a : ι → ℕ | degree a = k ∧ ∀ i ∉ (Finset.univ : Finset ι), a i = 0} =
      Set.range (fun a : G => mode a.val) := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha.1⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,⟨a.property,by simp⟩,rfl⟩
  rw [graded,hr] at hf
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  let e : G ↪ (ι → ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  let d (a : ι → ℕ) := if h : degree a = k then c ⟨a,h⟩ else 0
  refine ⟨c.support.map e,d,?_,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp ha
    exact b.property
  · funext x
    unfold series
    rw [Finset.sum_map]
    calc
      f x = ∑ a ∈ c.support, c a * mode a.val x := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
          using (congrFun hc x).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [e, d, Function.Embedding.coeFn_mk, dif_pos a.property]
        rfl

theorem band_test_of_grade (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (k : ℕ)
    (f : (ι → ℝ) → ℝ) (hf : f ∈ graded Finset.univ k) :
    (∫ x : V, series (band s k) c x.ofLp * f x.ofLp ∂stdGaussian V) =
    ∫ x : V, series s c x.ofLp * f x.ofLp ∂stdGaussian V := by
  obtain ⟨t,d,ht,rfl⟩ := exists_series_of_grade k f hf
  rw [← map_pi_eq_stdGaussian]
  rw [integral_map (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → V)).aemeasurable,
    integral_map (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → V)).aemeasurable]
  · exact band_test s t c d k ht
  all_goals
    have hC (u : Finset (ι → ℕ)) (a : (ι → ℕ) → ℝ) : Continuous (series u a) := by
      unfold series
      exact continuous_finsetSum _ (fun z _ => continuous_const.mul (continuous_mode z))
    exact (((hC _ _).comp (PiLp.continuous_ofLp _ _)).mul
      ((hC _ _).comp (PiLp.continuous_ofLp _ _))).aestronglyMeasurable

#print axioms band_test_of_grade
end BKLMHermiteBandPairing
