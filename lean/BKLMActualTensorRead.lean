module

public import BKLMActualSplitSpan
public import BKLMWickProductBands
public import BKLMExpressionClosure

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace BKLMActualTensorRead
open BKLMWickPureTensor BKLMWickTensorRealization BKLMSymmetricSplitWitness
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "H" => fun k => EuclideanSpace ℝ (Fin k → ι)
local notation "γ" => stdGaussian V

abbrev ST (k : ℕ) := {a : H k // Sym a.ofLp}
namespace ST

def support {k : ℕ} (A : ST (ι := ι) k) : Finset (ι → ℝ) :=
  (exists_tensor k A.val.ofLp A.property).choose

def coeff {k : ℕ} (A : ST (ι := ι) k) : A.support → ℝ :=
  (exists_tensor k A.val.ofLp A.property).choose_spec.choose

def basis {k : ℕ} (A : ST (ι := ι) k) : A.support → V :=
  fun t => WithLp.toLp 2 t.val

theorem tensor_eq {k : ℕ} (A : ST (ι := ι) k) :
    tensor k A.coeff A.basis = A.val.ofLp :=
  (exists_tensor k A.val.ofLp A.property).choose_spec.choose_spec

def eval {k : ℕ} (A : ST (ι := ι) k) : V → ℝ := wick k A.coeff A.basis

theorem measurable_eval {k : ℕ} (A : ST (ι := ι) k) : Measurable A.eval := by
  have he : A.eval = (fun x : ι → ℝ =>
    MvPolynomial.eval x (BKLMWickProductBands.wickPolynomial k A.coeff A.basis)) ∘ WithLp.ofLp := by
    funext x
    exact (BKLMWickProductBands.wickPolynomial_eval k A.coeff A.basis x).symm
  rw [he]
  exact ((MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp 2 _)).measurable

theorem memLp_eval {k : ℕ} (A : ST (ι := ι) k) : MemLp A.eval 2 γ :=
  wick_memLp_two _ _ _

theorem eval_sq {k : ℕ} (A : ST (ι := ι) k) :
    (∫ x, A.eval x ^ 2 ∂γ) = (k.factorial : ℝ) * ‖A.val‖^2 := by
  simp only [pow_two, eval, wick_gram, tensor_eq]
  rw [← pow_two, EuclideanSpace.real_norm_sq_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

def diff {k : ℕ} (A B : ST (ι := ι) k) : ST (ι := ι) k :=
  ⟨A.val - B.val, fun w p => by
    change A.val.ofLp (w ∘ p) - B.val.ofLp (w ∘ p) = A.val.ofLp w - B.val.ofLp w
    rw [A.property, B.property]⟩

theorem eval_diff {k : ℕ} (A B : ST (ι := ι) k) :
    (A.diff B).eval =ᵐ[γ] fun x => A.eval x - B.eval x := by
  let c : A.support ⊕ B.support → ℝ := Sum.elim A.coeff (fun j => -B.coeff j)
  let u : A.support ⊕ B.support → V := Sum.elim A.basis B.basis
  have he : tensor k c u = (A.diff B).val.ofLp := by
    funext w
    simp only [tensor, Fintype.sum_sum_type, c, u, Sum.elim_inl, Sum.elim_inr, neg_mul,
      Finset.sum_neg_distrib]
    change tensor k A.coeff A.basis w + -(tensor k B.coeff B.basis w) = _
    rw [tensor_eq A, tensor_eq B]
    exact (sub_eq_add_neg _ _).symm
  have h := wick_ae_eq_of_tensor_eq k (A.diff B).coeff c (A.diff B).basis u
    (by rw [tensor_eq, he])
  refine h.trans (ae_of_all _ fun x => ?_)
  simp only [eval, wick, Fintype.sum_sum_type, c, u, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

theorem eval_diff_sq {k : ℕ} (A B : ST (ι := ι) k) :
    (∫ x, (A.eval x - B.eval x)^2 ∂γ) = (k.factorial : ℝ) * ‖A.val - B.val‖^2 := by
  apply Eq.trans (integral_congr_ae ?_) (eval_sq (A.diff B))
  filter_upwards [eval_diff A B] with x hx
  rw [hx]

#print axioms measurable_eval
#print axioms eval_sq
#print axioms eval_diff
#print axioms eval_diff_sq
end ST
end BKLMActualTensorRead

namespace BKLMActualTensorRead
open BKLMActualSplitSpan BKLMCountableExpression
variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)]
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "H" => fun i k => EuclideanSpace ℝ (Fin k → ω i)
local notation "γ" => fun i : ℕ => stdGaussian (V i)

/-- The actual tensor residual extractor gives bounded-disagreement
approximations of the corresponding Wick observations on the very same filter. -/
theorem actual_read_rows (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (k : ℕ) (f : ∀ i, H i k) (hf : f ∈ bounded k) (hs : f ∈ symmetric k) :
    ∃ R : ∀ i, H i k, R ∈ bounded k ∧ ∃ hR : R ∈ symmetric k,
      (∀ ε > (0 : ℝ), ∀ᶠ i in (U : Filter ℕ), FlatGood k (R i) ε) ∧
      ∀ ε > (0 : ℝ), ∃ P : splitSpan (ι := ω) k,
        ∀ᶠ i in (U : Filter ℕ),
          err γ (fun j => ST.eval (⟨f j, hs j⟩ : ST k))
            (fun j => ST.eval (⟨R j + P.val j, (symmetric k).add_mem hR
              (splitSpan_symmetric k P.property) j⟩ : ST k)) i < ε := by
  obtain ⟨R, hb, hR, hflat, happrox⟩ := exists_primitive_residual U hU k f hf hs
  refine ⟨R, hb, hR, hflat, ?_⟩
  intro ε hε
  let C : ℝ := k.factorial
  have hC : 1 ≤ C := by
    have hk : 1 ≤ k.factorial := Nat.factorial_pos k
    dsimp [C]
    exact_mod_cast hk
  let η := ε / (C+1)
  have hη : 0 < η := by positivity
  obtain ⟨P, hP⟩ := happrox η hη
  refine ⟨P, ?_⟩
  filter_upwards [hP] with i hi
  let A : ST (ι := ω i) k := ⟨f i, hs i⟩
  let B : ST (ι := ω i) k := ⟨R i + P.val i, (symmetric k).add_mem hR
    (splitSpan_symmetric k P.property) i⟩
  refine BKLMExpressionClosure.err_lt_of_square i A.measurable_eval B.measurable_eval
    ?_ hε ?_
  · have hm := A.memLp_eval.sub B.memLp_eval
    apply (hm.integrable_mul hm).congr
    exact ae_of_all _ fun z => by
      change (A.eval z - B.eval z) * (A.eval z - B.eval z) = (A.eval z - B.eval z)^2
      exact (pow_two _).symm
  · change (∫ z, (A.eval z - B.eval z)^2 ∂γ i) < ε^2
    rw [ST.eval_diff_sq]
    have he : A.val - B.val = (f i - R i) - P.val i := by
      dsimp only [A, B]
      abel
    rw [he]
    change C * ‖(f i - R i) - P.val i‖^2 < ε^2
    have hlt := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hi (norm_nonneg _) (by norm_num : 2 ≠ 0))
      (show 0 < C by linarith)
    refine hlt.trans_le ?_
    have hηeq : η*(C+1) = ε := by
      dsimp [η]
      exact div_mul_cancel₀ ε (by positivity)
    have hfac : C ≤ (C+1)^2 := by nlinarith
    calc
      C * η^2 ≤ (C+1)^2 * η^2 := mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
      _ = ε^2 := by rw [← mul_pow, mul_comm, hηeq]

#print axioms actual_read_rows
end BKLMActualTensorRead
