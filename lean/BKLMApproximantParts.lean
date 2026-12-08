module

public import BKLMActualWickChildren
public import BKLMActualWickLinear

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace BKLMApproximantParts
open BKLMCountableExpression BKLMExpressionClosure BKLMActualTensorRead
open BKLMSymmetricSplitWitness BKLMSymmetricSplitProjection
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)]
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "γ" => fun i : ℕ => stdGaussian (V i)
abbrev Seq (k : ℕ) := ∀ i, ST (ι := ω i) k
def read (A : Seq (ω := ω) k) : Obs V := fun i => (A i).eval
def Uniform (A : Seq (ω := ω) k) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖(A i).val‖ ≤ C

theorem measurable_read (A : Seq (ω := ω) k) : ∀ i, Measurable (read A i) :=
  fun i => (A i).measurable_eval

theorem sq_read (A : Seq (ω := ω) k) (i : ℕ) :
    Integrable (fun z => (read A i z)^2) (γ i) := by
  have h := (A i).memLp_eval
  exact (h.integrable_mul h).congr
    (ae_of_all _ fun z => (pow_two (read A i z)).symm)

theorem moment (A : Seq (ω := ω) k) (hA : Uniform A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (∫ z, (read A i z)^2 ∂γ i) ≤ C := by
  obtain ⟨C, hc, hA⟩ := hA
  refine ⟨(k.factorial : ℝ)*C^2, by positivity, fun i => ?_⟩
  rw [read, (A i).eval_sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hA i) _) (by positivity)

theorem approx_of_ae {U : Filter ℕ} {p : ℕ → Obs V} {x y : Obs V}
    (h : ∀ i, x i =ᵐ[γ i] y i)
    (ha : Approx U γ p x) : Approx U γ p y := by
  intro ε hε
  obtain ⟨e, he⟩ := ha ε hε
  refine ⟨e, he.mono fun i hi => ?_⟩
  have heq : err γ x (BKLMCountableExpression.read p e) i =
      err γ y (BKLMCountableExpression.read p e) i := by
    apply integral_congr_ae
    filter_upwards [h i] with z hz
    rw [hz]
  rwa [← heq]

def outerSeq {a b : ℕ} (A : Seq (ω := ω) a) (B : Seq (ω := ω) b) :
    Seq (ω := ω) (a+b) := fun i =>
  ⟨symOuter (A i).val.ofLp (B i).val.ofLp, symAverage_sym _⟩

theorem uniform_of_moment (A : Seq (ω := ω) k)
    {C : ℝ} (hc : 0 ≤ C) (hA : ∀ i, (∫ z, (read A i z)^2 ∂γ i) ≤ C) :
    Uniform A := by
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun i => ?_⟩
  have hh := hA i
  rw [read, (A i).eval_sq] at hh
  have hn : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    have h : 1 ≤ k.factorial := Nat.factorial_pos _
    exact_mod_cast h
  have hs : ‖(A i).val‖^2 ≤ C := (le_mul_of_one_le_left (sq_nonneg _) hn).trans hh
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hc])

theorem outer_children {a b : ℕ} (A : Seq (ω := ω) a) (B : Seq (ω := ω) b)
    (hA : Uniform A) (hB : Uniform B) :
    ∃ C : (k : Fin (a+b)) → Seq (ω := ω) k, (∀ k, Uniform (C k)) ∧
      ∀ i, read (outerSeq A B) i =ᵐ[γ i]
        fun x => read A i x * read B i x - ∑ k, read (C k) i x := by
  classical
  choose C hC hE using fun i => BKLMActualWickChildren.lower_children (A i) (B i)
  refine ⟨fun k i => C i k, fun k => ?_, hE⟩
  obtain ⟨L, hL, ha⟩ := hA
  obtain ⟨R, hR, hb⟩ := hB
  refine uniform_of_moment (C := BKLMActualWickChildren.bandBound a b k * (L^2*R^2))
    _ ?_ (fun i => (hC i k).trans ?_)
  · exact mul_nonneg (BKLMActualWickChildren.bandBound_nonneg _ _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ha i) _)
        (pow_le_pow_left₀ (norm_nonneg _) (hb i) _) (sq_nonneg _) (sq_nonneg _))
      (BKLMActualWickChildren.bandBound_nonneg _ _ _)

theorem approx_outer {U : Filter ℕ} {p : ℕ → Obs V}
    (hp : ∀ j i, Measurable (p j i)) {a b : ℕ} (A : Seq (ω := ω) a) (B : Seq (ω := ω) b)
    (hA : Uniform A) (hB : Uniform B)
    (C : (k : Fin (a+b)) → Seq (ω := ω) k) (hC : ∀ k, Uniform (C k))
    (hE : ∀ i, read (outerSeq A B) i =ᵐ[γ i]
        fun x => read A i x * read B i x - ∑ k, read (C k) i x)
    (ha : Approx U γ p (read A)) (hb : Approx U γ p (read B))
    (hc : ∀ k, Approx U γ p (read (C k))) :
    Approx U γ p (read (outerSeq A B)) := by
  obtain ⟨L, hL, ha₂⟩ := moment A hA
  obtain ⟨R, hR, hb₂⟩ := moment B hB
  have hab := Approx.mul hp (measurable_read A) (measurable_read B) (sq_read A)
    (sq_read B) (add_nonneg hL hR) (Eventually.of_forall fun i => add_le_add (ha₂ i) (hb₂ i)) ha hb
  have hall (k : Fin (a+b)) : Approx U γ p (fun i x => (-1 : ℝ) * read (C k) i x) := by
    obtain ⟨S, hS, hSc⟩ := moment (C k) (hC k)
    exact approx_const_mul hp (measurable_read (C k)) (sq_read (C k)) hS
      (Eventually.of_forall hSc) (hc k) _
  have hmeas : ∀ i, Measurable (fun x => ∑ k, (-1 : ℝ) * read (C k) i x) :=
    fun i => Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_read (C k) i)
  have hsum := approx_sum hp Finset.univ (fun k : Fin (a+b) => fun i x =>
    (-1 : ℝ) * read (C k) i x)
    (fun k _ i => measurable_const.mul (measurable_read (C k) i)) (fun k _ => hall k)
  apply approx_of_ae _ (Approx.add hp (fun i => (measurable_read A i).mul (measurable_read B i))
    hmeas hab hsum)
  intro i
  filter_upwards [hE i] with x hx
  simp only [hx, Pi.mul_apply, neg_one_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

#print axioms outer_children
#print axioms approx_of_ae
#print axioms approx_outer
end BKLMApproximantParts
