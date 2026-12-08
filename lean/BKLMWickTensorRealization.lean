module

public import BKLMWickSymmetricSpan
public import BKLMWickPureTensor

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace BKLMWickTensorRealization
open BKLMWickPureTensor BKLMWickJetLeibniz BKLMWickJetIntegrability

variable {ι J K : Type*} [Fintype ι] [Fintype J] [Fintype K]
local notation "V" => EuclideanSpace ℝ ι

/-- Every concrete symmetric word tensor has an actual finite pure-power
representation. No restriction on rank or dimension is necessary. -/
theorem exists_tensor (n : ℕ) (A : (Fin n → ι) → ℝ)
    (hA : ∀ (v : Fin n → ι) (p : Equiv.Perm (Fin n)), A (v ∘ p) = A v) :
    ∃ (s : Finset (ι → ℝ)) (c : s → ℝ),
      tensor n c (fun j => WithLp.toLp 2 j.val) = A := by
  classical
  have hm := BKLMWickSymmetricSpan.symmetric_mem_powers A hA
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  refine ⟨c.support, fun j => c j.val, ?_⟩
  funext w
  have hceq := congrFun hc w
  have hceq' : (∑ j ∈ c.support, c j * ∏ i, j (w i)) = A w := by
    simpa [BKLMWickSymmetricSpan.pure, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_apply, Pi.smul_apply] using hceq
  exact (Finset.sum_attach c.support (fun j => c j * ∏ i, j (w i))).trans hceq'

theorem wick_memLp_two (n : ℕ) (c : J → ℝ) (u : J → V) :
    MemLp (wick n c u) 2 (stdGaussian V) := by
  unfold wick
  exact memLp_finsetSum _ fun j _ =>
    ((directional_memLp_four (u j) n (-‖u j‖^2/2)).mono_exponent (by norm_num)).const_mul _

/-- Independence of the chosen finite expansion, for the actual L² Gaussian
functions obtained from a symmetric input tensor. -/
theorem wick_ae_eq_of_tensor_eq (n : ℕ) (c : J → ℝ) (d : K → ℝ) (u : J → V) (v : K → V)
    (h : tensor n c u = tensor n d v) :
    wick n c u =ᵐ[stdGaussian V] wick n d v := by
  let f := wick n c u
  let g := wick n d v
  have hf := wick_memLp_two n c u
  have hg := wick_memLp_two n d v
  have hi := (hf.sub hg).integrable_mul (hf.sub hg)
  have he : (∫ x, (f x-g x)*(f x-g x) ∂stdGaussian V) = 0 := by
    have hh (x : V) : (f x-g x)*(f x-g x) = f x*f x-2*(f x*g x)+g x*g x := by ring
    simp_rw [hh]
    have hf2 : Integrable (f*f) (stdGaussian V) := hf.integrable_mul hf
    have hg2 : Integrable (g*g) (stdGaussian V) := hg.integrable_mul hg
    have hfg : Integrable (fun x => 2*(f*g) x) (stdGaussian V) := (hf.integrable_mul hg).const_mul 2
    refine (integral_add (hf2.sub hfg) hg2).trans ?_
    refine (congrArg (· + _) (integral_sub hf2 hfg)).trans ?_
    rw [integral_const_mul]
    dsimp [f,g]
    rw [wick_gram, wick_gram, wick_gram, h]
    ring
  have hh := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_self_nonneg (f x-g x)) hi).mp he
  filter_upwards [hh] with x hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).elim id id)

#print axioms exists_tensor
#print axioms wick_ae_eq_of_tensor_eq
end BKLMWickTensorRealization
