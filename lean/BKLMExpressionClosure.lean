module

public import BKLMCountableExpression

@[expose] public section


open Filter MeasureTheory
namespace BKLMExpressionClosure
open BKLMCountableExpression BKLMProductDisagreement
variable {ι J : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {U : Filter ι} {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {p : ℕ → Obs Ω} {x y z : Obs Ω}

theorem delta_triangle (x y z : ℝ) : delta x z ≤ delta x y + delta y z := by
  have h := delta_add x y 0 (z-y)
  rw [add_zero, show y + (z-y) = z by ring] at h
  have he : delta 0 (z-y) = delta y z := by
    unfold delta
    rw [show 0 - (z-y) = y-z by ring]
  simpa only [he] using h

theorem err_triangle (i : ι) (hx : Measurable (x i)) (hy : Measurable (y i))
    (hz : Measurable (z i)) : err μ x z i ≤ err μ x y i + err μ y z i := by
  unfold err
  rw [← integral_add (integrable_delta hx hy) (integrable_delta hy hz)]
  exact integral_mono (integrable_delta hx hz) ((integrable_delta hx hy).add (integrable_delta hy hz))
    (fun w => delta_triangle _ _ _)

theorem of_arbitrarily_close (hp : ∀ n i, Measurable (p n i))
    (hx : ∀ i, Measurable (x i))
    (h : ∀ ε > (0 : ℝ), ∃ y : Obs Ω, (∀ i, Measurable (y i)) ∧ Approx U μ p y ∧
      ∀ᶠ i in U, err μ x y i < ε) : Approx U μ p x := by
  intro ε hε
  obtain ⟨y, hy, ha, hb⟩ := h (ε/2) (by positivity)
  obtain ⟨e, he⟩ := ha (ε/2) (by positivity)
  refine ⟨e, ?_⟩
  filter_upwards [hb, he] with i hi hj
  linarith [err_triangle (μ := μ) (z := read p e) i (hx i) (hy i) (e.measurable_read hp i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem approx_const (c : ℝ) : Approx U μ p (fun _ _ => c) := by
  intro ε hε
  refine ⟨.const c, Eventually.of_forall fun i => ?_⟩
  simpa [err, BKLMCountableExpression.read, Expr.eval, delta] using hε

theorem approx_const_mul (hp : ∀ n i, Measurable (p n i))
    (hx : ∀ i, Measurable (x i)) (hx₂ : ∀ i, Integrable (fun z => x i z ^ 2) (μ i))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᶠ i in U, (∫ z, x i z ^ 2 ∂μ i) ≤ B)
    (ax : Approx U μ p x) (c : ℝ) : Approx U μ p (fun i z => c * x i z) := by
  apply Approx.mul hp (fun _ => measurable_const) hx
    (fun _ => integrable_const _) hx₂ (C := c^2 + B) (by positivity) _ (approx_const c) ax
  filter_upwards [hb] with i hi
  simpa using add_le_add_left hi (c^2)

theorem approx_sum (hp : ∀ n i, Measurable (p n i)) (s : Finset J) (x : J → Obs Ω)
    (hm : ∀ j ∈ s, ∀ i, Measurable (x j i))
    (ha : ∀ j ∈ s, Approx U μ p (x j)) :
    Approx U μ p (fun i z => ∑ j ∈ s, x j i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (approx_const (U := U) (μ := μ) (p := p) 0)
  | @insert j s hs ih =>
    simp only [Finset.sum_insert hs]
    exact Approx.add hp (hm j (Finset.mem_insert_self _ _))
      (fun i => Finset.measurable_sum _ fun k hk => hm k (Finset.mem_insert_of_mem hk) i)
      (ha j (Finset.mem_insert_self _ _))
      (ih (fun k hk => hm k (Finset.mem_insert_of_mem hk)) (fun k hk => ha k (Finset.mem_insert_of_mem hk)))

/-- A small squared tensor/Wick error is enough for bounded disagreement. -/
theorem err_lt_of_square (i : ι) (hx : Measurable (x i)) (hy : Measurable (y i))
    (hm : Integrable (fun z => (x i z - y i z)^2) (μ i))
    {ε : ℝ} (hε : 0 < ε) (h : (∫ z, (x i z - y i z)^2 ∂μ i) < ε^2) :
    err μ x y i < ε := by
  have point (t : ℝ) : min 1 |t| ≤ ε/2 + t^2/(2*ε) := by
    apply (min_le_right _ _).trans
    have hh : |t| - ε/2 ≤ t^2/(2*ε) := by
      apply (le_div_iff₀ (show 0 < 2*ε by positivity)).mpr
      rw [← sq_abs t]
      nlinarith [sq_nonneg (|t| - ε)]
    linarith
  unfold err
  calc
    _ ≤ ∫ z, ε/2 + (x i z - y i z)^2/(2*ε) ∂μ i :=
      integral_mono (integrable_delta hx hy) ((integrable_const _).add (hm.div_const _))
        (fun z => point _)
    _ = ε/2 + (∫ z, (x i z - y i z)^2 ∂μ i)/(2*ε) := by
      rw [integral_add (integrable_const _) (hm.div_const _)]
      simp [integral_div]
    _ < ε := by
      have hh : (∫ z, (x i z - y i z)^2 ∂μ i)/(2*ε) < ε/2 := by
        apply (div_lt_iff₀ (show 0 < 2*ε by positivity)).mpr
        rwa [show ε / 2 * (2 * ε) = ε^2 by ring]
      linarith

#print axioms of_arbitrarily_close
#print axioms approx_const_mul
#print axioms approx_sum
#print axioms err_lt_of_square
end BKLMExpressionClosure
