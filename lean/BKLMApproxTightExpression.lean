module

public import BKLMExpressionClosure
public import BKLMTripleLpContinuity

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace BKLMApproxTightExpression
open BKLMProductDisagreement BKLMCountableExpression BKLMExpressionClosure

variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] {L : Filter I}
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

def tail (R : ℝ) (x : ℝ) := delta (x/R) 0
def Tight (L : Filter I) (μ : ∀ i, Measure (Ω i)) (x : Obs Ω) :=
  ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ i in L, (∫ z, tail R (x i z) ∂μ i) < ε

theorem tail_eq {R : ℝ} (hR : 0 < R) (x : ℝ) : tail R x = min 1 (|x|/R) := by
  simp [tail,delta,abs_div,abs_of_nonneg hR.le]

theorem integrable_tail {i : I} {f : Ω i → ℝ} (hm : Measurable f) (R : ℝ) :
    Integrable (fun z => tail R (f z)) (μ i) :=
  integrable_delta (hm.div_const _) measurable_const

theorem tail_antitone {R S : ℝ} (hR : 0 < R) (h : R ≤ S) (x : ℝ) :
    tail S x ≤ tail R x := by
  rw [tail_eq (hR.trans_le h),tail_eq hR]
  exact min_le_min_left _ (div_le_div_of_nonneg_left (abs_nonneg _) hR h)

theorem Tight.add {x y : Obs Ω} (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (tx : Tight L μ x) (ty : Tight L μ y) : Tight L μ (fun i z => x i z+y i z) := by
  intro ε hε
  obtain ⟨R,hR,hr⟩ := tx (ε/2) (by positivity)
  obtain ⟨S,hS,hs⟩ := ty (ε/2) (by positivity)
  let M := max R S
  have hrm : R ≤ M := le_max_left _ _
  have hsm : S ≤ M := le_max_right _ _
  refine ⟨M,hR.trans_le hrm,?_⟩
  filter_upwards [hr,hs] with i hi hj
  have hh : (∫ z, tail M (x i z+y i z) ∂μ i) ≤
      (∫ z, tail R (x i z) ∂μ i)+(∫ z, tail S (y i z) ∂μ i) := by
    rw [← integral_add (integrable_tail (hx i) _) (integrable_tail (hy i) _)]
    apply integral_mono (integrable_tail ((hx i).add (hy i)) _)
      ((integrable_tail (hx i) _).add (integrable_tail (hy i) _))
    intro z
    have h := delta_add (x i z/M) 0 (y i z/M) 0
    rw [zero_add,← add_div] at h
    exact h.trans (add_le_add (tail_antitone hR hrm _) (tail_antitone hS hsm _))
  linarith

theorem Tail_mul {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    tail (R*R) (x*y) ≤ tail R x + tail R y := by
  rw [tail_eq (mul_pos hR hR),tail_eq hR,tail_eq hR,abs_mul,mul_div_mul_comm]
  let a := |x|/R
  let b := |y|/R
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  change min 1 (a*b) ≤ min 1 a + min 1 b
  by_cases h1 : 1 ≤ a
  · rw [min_eq_left h1]
    linarith [min_le_left 1 (a*b),le_min zero_le_one hb]
  by_cases h2 : 1 ≤ b
  · rw [min_eq_left h2]
    linarith [min_le_left 1 (a*b),le_min zero_le_one ha]
  rw [min_eq_right (le_of_not_ge h1),min_eq_right (le_of_not_ge h2)]
  have h := mul_le_of_le_one_right ha (le_of_not_ge h2)
  linarith [min_le_right 1 (a*b)]

theorem Tight.mul {x y : Obs Ω} (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (tx : Tight L μ x) (ty : Tight L μ y) : Tight L μ (fun i z => x i z*y i z) := by
  intro ε hε
  obtain ⟨R,hR,hr⟩ := tx (ε/2) (by positivity)
  obtain ⟨S,hS,hs⟩ := ty (ε/2) (by positivity)
  let M := max R S
  have hrm : R ≤ M := le_max_left _ _
  have hsm : S ≤ M := le_max_right _ _
  have hM : 0 < M := hR.trans_le hrm
  refine ⟨M*M,mul_pos hM hM,?_⟩
  filter_upwards [hr,hs] with i hi hj
  have hh : (∫ z, tail (M*M) (x i z*y i z) ∂μ i) ≤
      (∫ z, tail R (x i z) ∂μ i)+(∫ z, tail S (y i z) ∂μ i) := by
    rw [← integral_add (integrable_tail (hx i) _) (integrable_tail (hy i) _)]
    apply integral_mono (integrable_tail ((hx i).mul (hy i)) _)
      ((integrable_tail (hx i) _).add (integrable_tail (hy i) _))
    intro z
    exact (Tail_mul hM _ _).trans (add_le_add (tail_antitone hR hrm _) (tail_antitone hS hsm _))
  linarith

theorem product_pointwise_tail {R : ℝ} (hR : 0 < R) (x y u v : ℝ) :
    delta (x*y) (u*v) ≤ (R+1)*(delta x u+delta y v)+tail R x+tail R y := by
  have hc : 0 ≤ R+1 := by linarith
  have h0 : 0 ≤ (R+1)*(delta x u+delta y v) := by
    exact mul_nonneg hc (add_nonneg (delta_nonneg _ _) (delta_nonneg _ _))
  have htn (a : ℝ) : 0 ≤ tail R a := delta_nonneg _ _
  have ht (a : ℝ) (h : R ≤ |a|) : tail R a = 1 := by
    rw [tail_eq hR, min_eq_left]
    exact (le_div_iff₀ hR).mpr (by simpa using h)
  by_cases hx : |x| ≤ R
  swap
  · rw [ht x (le_of_not_ge hx)]
    linarith [delta_le_one (x*y) (u*v),htn y]
  by_cases hy : |y| ≤ R
  swap
  · rw [ht y (le_of_not_ge hy)]
    linarith [delta_le_one (x*y) (u*v),htn x]
  have hmain : delta (x*y) (u*v) ≤ (R+1)*(delta x u+delta y v) := by
    by_cases hu : |x-u| ≤ 1
    swap
    · rw [show delta x u = 1 from min_eq_left (le_of_not_ge hu)]
      exact (delta_le_one _ _).trans (by nlinarith [delta_nonneg y v,mul_nonneg hc (delta_nonneg y v)])
    by_cases hv : |y-v| ≤ 1
    swap
    · rw [show delta y v = 1 from min_eq_left (le_of_not_ge hv)]
      exact (delta_le_one _ _).trans (by nlinarith [delta_nonneg x u,mul_nonneg hc (delta_nonneg x u)])
    have hnorm : |u| ≤ R+1 := by
      calc
        |u| = |x-(x-u)| := by ring_nf
        _ ≤ |x| + |x-u| := abs_sub _ _
        _ ≤ _ := add_le_add hx hu
    calc
      _ ≤ |x*y-u*v| := min_le_right _ _
      _ = |(x-u)*y+u*(y-v)| := by ring_nf
      _ ≤ |(x-u)*y|+|u*(y-v)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,delta,delta,min_eq_right hu,min_eq_right hv,mul_add,mul_comm (R+1) |x-u|]
        exact add_le_add (mul_le_mul_of_nonneg_left (hy.trans (by linarith)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hnorm (abs_nonneg _))
  linarith [htn x,htn y]

theorem approx_mul_tight {x y : Obs Ω} {p : ℕ → Obs Ω}
    (hp : ∀ n i, Measurable (p n i)) (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (tx : Tight L μ x) (ty : Tight L μ y)
    (ax : Approx L μ p x) (ay : Approx L μ p y) :
    Approx L μ p (fun i z => x i z*y i z) := by
  intro ε hε
  obtain ⟨R,hR,hr⟩ := tx (ε/4) (by positivity)
  obtain ⟨S,hS,hs⟩ := ty (ε/4) (by positivity)
  let M := max R S
  have hm : 0 < M := hR.trans_le (le_max_left _ _)
  let d := ε/(4*(M+1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hde : (M+1)*(d+d) = ε/2 := by dsimp [d]; field_simp; ring
  obtain ⟨e,he⟩ := ax d hd
  obtain ⟨f,hf⟩ := ay d hd
  refine ⟨.mul e f,?_⟩
  filter_upwards [hr,hs,he,hf] with i hi hj he' hf'
  let j : Obs Ω := read p e
  let k : Obs Ω := read p f
  have h₁ := ((integrable_delta (μ := μ i) (hx i) (e.measurable_read hp i)).add
    (integrable_delta (μ := μ i) (hy i) (f.measurable_read hp i))).const_mul (M+1)
  have h₂ := integrable_tail (μ := μ) (hx i) R
  have h₃ := integrable_tail (μ := μ) (hy i) S
  have h : err μ (fun i z => x i z*y i z) (read p (.mul e f)) i ≤
      ∫ z, (M+1)*(delta (x i z) (j i z)+delta (y i z) (k i z))+
        tail R (x i z)+tail S (y i z) ∂μ i := by
    apply integral_mono (integrable_delta ((hx i).mul (hy i)) ((e.measurable_read hp i).mul (f.measurable_read hp i)))
      ((h₁.add h₂).add h₃)
    intro z
    exact (product_pointwise_tail hm _ _ _ _).trans (by
      simp only [Pi.add_apply]
      linarith [tail_antitone hR (le_max_left R S) (x i z),
        tail_antitone hS (le_max_right R S) (y i z)])
  have h4 := integral_add (h₁.add h₂) h₃
  have h5 := integral_add h₁ h₂
  simp only [Pi.add_apply] at h4 h5
  rw [h4,h5,integral_const_mul,integral_add (integrable_delta (μ := μ i) (hx i) (e.measurable_read hp i))
    (integrable_delta (μ := μ i) (hy i) (f.measurable_read hp i))] at h
  change _ ≤ (M+1)*(err μ x (read p e) i+err μ y (read p f) i)+_+_ at h
  have hh := mul_lt_mul_of_pos_left (add_lt_add he' hf') (show 0 < M+1 by positivity)
  linarith

theorem tight_of_sq {x : Obs Ω} (hx : ∀ i, Measurable (x i))
    (hi : ∀ i, Integrable (fun z => x i z ^ 2) (μ i)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᶠ i in L, (∫ z, x i z^2 ∂μ i) ≤ B) : Tight L μ x := by
  intro ε hε
  let R : ℝ := 2*(1+B)/ε
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R,hR,?_⟩
  filter_upwards [hb] with i hbi
  calc
    _ ≤ ∫ z, (1 + x i z^2) / R ∂μ i := by
      apply integral_mono (integrable_tail (hx i) R) (((integrable_const _).add (hi i)).div_const _)
      intro z
      change tail R (x i z) ≤ (1 + x i z^2) / R
      rw [tail_eq hR]
      refine (min_le_right _ _).trans (div_le_div_of_nonneg_right ?_ hR.le)
      rw [← sq_abs (x i z)]
      nlinarith [sq_nonneg (|x i z|-1/2)]
    _ = (1 + ∫ z, x i z^2 ∂μ i) / R := by
      rw [integral_div,integral_add (integrable_const _) (hi i)]
      simp
    _ ≤ (1+B)/R := div_le_div_of_nonneg_right (by gcongr) hR.le
    _ < ε := by
      rw [div_lt_iff₀ hR]
      dsimp [R]
      field_simp
      linarith

theorem tight_const (c : ℝ) : Tight (Ω := Ω) L μ (fun _ _ => c) :=
  tight_of_sq (fun _ => measurable_const) (fun _ => integrable_const _) (sq_nonneg c)
    (Eventually.of_forall fun i => by simp)

theorem approx_expr {p q : ℕ → Obs Ω} (hp : ∀ n i, Measurable (p n i))
    (hq : ∀ n i, Measurable (q n i)) (tq : ∀ n, Tight L μ (q n))
    (aq : ∀ n, Approx L μ p (q n)) (e : Expr) :
    Tight L μ (read q e) ∧ Approx L μ p (read q e) := by
  induction e with
  | const c => exact ⟨tight_const c,approx_const c⟩
  | var n => exact ⟨tq n,aq n⟩
  | add e f he hf =>
    exact ⟨he.1.add (e.measurable_read hq) (f.measurable_read hq) hf.1,
      Approx.add hp (e.measurable_read hq) (f.measurable_read hq) he.2 hf.2⟩
  | mul e f he hf =>
    exact ⟨he.1.mul (e.measurable_read hq) (f.measurable_read hq) hf.1,
      approx_mul_tight hp (e.measurable_read hq) (f.measurable_read hq) he.1 hf.1 he.2 hf.2⟩

theorem approx_trans {p q : ℕ → Obs Ω} {x : Obs Ω} (hp : ∀ n i, Measurable (p n i))
    (hq : ∀ n i, Measurable (q n i)) (tq : ∀ n, Tight L μ (q n))
    (aq : ∀ n, Approx L μ p (q n)) (hx : ∀ i, Measurable (x i)) (h : Approx L μ q x) :
    Approx L μ p x := by
  apply of_arbitrarily_close hp hx
  intro ε hε
  obtain ⟨e,he⟩ := h ε hε
  exact ⟨read q e,e.measurable_read hq,(approx_expr hp hq tq aq e).2,he⟩

#print axioms approx_mul_tight
#print axioms tight_of_sq
#print axioms approx_trans
end BKLMApproxTightExpression
