module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Tactic

@[expose] public section


open MeasureTheory ProbabilityTheory

namespace BKLMMomentDeterminate

/-- Finite real measures with all exponential moments are determined by
their ordinary moments. This is used before the finite-dimensional
Cramér–Wold step in polynomial density. -/
theorem eq_of_moments (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : integrableExpSet id μ = Set.univ) (hν : integrableExpSet id ν = Set.univ)
    (h : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) : μ = ν := by
  let f := complexMGF id μ
  let g := complexMGF id ν
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    simpa [f, hμ] using (analyticOnNhd_complexMGF (X := (id : ℝ → ℝ)) (μ := μ))
  have hg : AnalyticOnNhd ℂ g Set.univ := by
    simpa [g, hν] using (analyticOnNhd_complexMGF (X := (id : ℝ → ℝ)) (μ := ν))
  have hf0 := hf 0 (Set.mem_univ _)
  have hg0 := hg 0 (Set.mem_univ _)
  have hd (n : ℕ) : iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
    dsimp only [f, g]
    rw [iteratedDeriv_complexMGF (by simp [hμ]), iteratedDeriv_complexMGF (by simp [hν])]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one,
      ← Complex.ofReal_pow, integral_complex_ofReal]
    rw [h n]
  have ho : analyticOrderAt (fun z => f z - g z) (0 : ℂ) = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf0.fun_sub hg0)).mpr
    intro i _
    rw [iteratedDeriv_fun_sub hf0.contDiffAt hg0.contDiffAt, hd, sub_self]
  have he : f =ᶠ[nhds 0] g := by
    have hh := analyticOrderAt_eq_top.mp ho
    filter_upwards [hh] with z hz
    exact sub_eq_zero.mp hz
  exact Measure.ext_of_complexMGF_id_eq (hf.eq_of_eventuallyEq hg he)

/-- Directional moment determinacy in the ambient normed real space. -/
theorem eq_of_directional_moments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ (L : StrongDual ℝ E) (t : ℝ), Integrable (fun x => Real.exp (t*L x)) μ)
    (hν : ∀ (L : StrongDual ℝ E) (t : ℝ), Integrable (fun x => Real.exp (t*L x)) ν)
    (h : ∀ (L : StrongDual ℝ E) (n : ℕ), (∫ x, (L x)^n ∂μ) = ∫ x, (L x)^n ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  simp only [charFunDual_eq_charFun_map_one]
  congr 1
  have aux (ξ : Measure E) (hh : ∀ t : ℝ, Integrable (fun x => Real.exp (t*L x)) ξ) :
      integrableExpSet id (ξ.map L) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun x : ℝ => Real.exp (t*x)) (ξ.map L)
    apply (integrable_map_measure (by fun_prop) L.continuous.measurable.aemeasurable).2
    exact hh t
  apply eq_of_moments _ _ (aux μ (hμ L)) (aux ν (hν L))
  intro n
  rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop),
    integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
  exact h L n

#print axioms eq_of_directional_moments
#print axioms eq_of_moments
end BKLMMomentDeterminate
