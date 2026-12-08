module

public import BKLMMeasurableGaussianInverse
public import BKLMBoxExactCompatibility

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ComplexConjugate
noncomputable section
namespace BKLMPolynomialInverseWitness

open BKLMHermiteTensor BKLMHermiteBasis BKLMHermiteComplete BKLMHermiteKernelMatrix
open BKLMFullMehlerCutoff BKLMModulatedCorrelation BKLMWeightedActualPolynomial
open BKLMModulatedHermiteDerivative BKLMWeightedMidpointApprox BKLMMeasurableGaussianInverse

variable {ι : Type*} [Fintype ι]
local notation "X" => (ι → ℝ)
local notation "γ" => law ι
local notation "L" => Lp ℂ 2 γ

def coeff (F : L) (a : ι → ℕ) : ℂ := (hermiteBasis (ι := ι)).repr F a

def truncates (D : ℕ) (F : L) : L :=
  ∑ a ∈ low D, coeff F a • hermiteBasis a

def witness (D : ℕ) (F : L) : MvPolynomial ι ℂ :=
  actualSeries (low D) (fun a => coeff F a * (scal a : ℂ)) 1

theorem witness_eval (D : ℕ) (F : L) (x : X) :
    evalR (witness D F) x = ∑ a ∈ low D, coeff F a * φ a x := by
  rw [witness, actualSeries_eval]
  unfold BKLMHermiteCorrelation.series φ
  simp only [one_mul, mul_assoc]

theorem witness_memLp (D : ℕ) (F : L) : MemLp (evalR (witness D F)) 2 γ := by
  rw [show evalR (witness D F) = _ from funext (witness_eval D F)]
  exact memLp_finsetSum _ fun a _ => (BKLMHermiteKernelGram.memLp_φ a).const_mul _

theorem basis_ae (a : ι → ℕ) : (hermiteBasis a : X → ℂ) =ᵐ[γ] φ a := by
  rw [hermiteBasis_apply, normalized]
  have h0 : (cmode a : X → ℂ) =ᵐ[γ] fun x => (mode a x : ℂ) :=
    (show MemLp (fun x => (mode a x : ℂ)) 2 γ from (memLp_mode a).ofReal).coeFn_toLp
  exact (Lp.coeFn_smul (scal a : ℂ) (cmode a)).trans (h0.mono fun x hx => by
    simp [φ,hx,smul_eq_mul])

theorem witness_lp (D : ℕ) (F : L) :
    (witness_memLp D F).toLp (evalR (witness D F)) = truncates D F := by
  apply Lp.ext
  refine (witness_memLp D F).coeFn_toLp.trans ?_
  symm
  unfold truncates
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hb : ∀ a : ι → ℕ,
      (↑(coeff F a • hermiteBasis a : L) : X → ℂ) =ᵐ[γ] fun x => coeff F a * φ a x :=
    fun a => (Lp.coeFn_smul _ _).trans ((basis_ae a).mono fun x h => by
      change coeff F a * hermiteBasis a x = _
      rw [h])
  filter_upwards [ae_all_iff.mpr hb] with x hx
  simp [witness_eval,hx]

theorem partial_inner (D : ℕ) (F : L) :
    inner ℂ (truncates D F) F = ((∑ a ∈ low D, coeffMass F a : ℝ) : ℂ) := by
  unfold truncates
  rw [sum_inner,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  have h : inner ℂ (hermiteBasis a) F = coeff F a := ((hermiteBasis (ι := ι)).repr_apply_apply F a).symm
  rw [inner_smul_left, h, mul_comm, Complex.mul_conj]
  rfl

theorem partial_norm (D : ℕ) (F : L) : ‖truncates D F‖ ≤ ‖F‖ := by
  have horth : Orthonormal ℂ (hermiteBasis (ι := ι)) := (hermiteBasis (ι := ι)).orthonormal
  have h := horth.inner_sum (coeff F) (coeff F) (low D)
  change inner ℂ (truncates D F) (truncates D F) = _ at h
  rw [inner_self_eq_norm_sq_to_K] at h
  have he (a : ι → ℕ) : conj (coeff F a) * coeff F a = (coeffMass F a : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
    rfl
  simp_rw [he] at h
  rw [← Complex.ofReal_sum] at h
  have hh := congrArg Complex.re h
  change (((‖truncates D F‖ : ℝ) : ℂ)^2).re = ((∑ a ∈ low D, coeffMass F a : ℝ) : ℂ).re at hh
  rw [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re] at hh
  have hm := (sum_mass F).summable.sum_le_tsum (low D) (fun _ _ => Complex.normSq_nonneg _)
  change (∑ a ∈ low D, coeffMass F a) ≤ ∑' a, coeffMass F a at hm
  rw [(sum_mass F).tsum_eq] at hm
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg F) (hh.trans_le hm)

theorem witness_integral (D : ℕ) {f : X → ℂ} (h : MemLp f 2 γ) :
    let F := h.toLp f
    (∫ x, f x * conj (evalR (witness D F) x) ∂γ) = ((∑ a ∈ low D, coeffMass F a : ℝ) : ℂ) := by
  dsimp only
  let F := h.toLp f
  let P := (witness_memLp D F).toLp (evalR (witness D F))
  have hI := partial_inner D F
  rw [← witness_lp D F,L2.inner_def] at hI
  refine (integral_congr_ae ?_).trans hI
  filter_upwards [h.coeFn_toLp, (witness_memLp D F).coeFn_toLp] with x hx hy
  rw [RCLike.inner_apply,hx,hy]

theorem measurable_witness (δ : ℝ) (hδ : 0 < δ) :
    ∃ (D : ℕ) (b : ℝ), 0 < b ∧
    ∀ (ι : Type*) [Fintype ι] (f : (ι → ℝ) → ℂ) (_hf : Measurable f)
      (_hFp : MemLp f 2 (law ι)),
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ BKLMBoxDefinitions.boxValue f →
      ∃ (ξ : ι → ℝ) (q : MvPolynomial ι ℂ),
        (∃ c : (ι → ℕ) → ℂ, ∀ x, evalR q x = ∑ a ∈ low D, c a * φ a x) ∧
        (∫ x, ‖evalR q x‖^2 ∂law ι) ≤ 1 ∧
        b ≤ (∫ x, modulation ξ f x * conj (evalR q x) ∂law ι).re := by
  obtain ⟨D,b,hb,h⟩ := measurable_inverse δ hδ
  refine ⟨D,b,hb,?_⟩
  intro J _ f hf hFp hbF hbB
  obtain ⟨ξ,hξ⟩ := h J f hf hFp hbF hbB
  let F := (memLp_modulation ξ hf hFp).toLp (modulation ξ f)
  let q := witness D F
  refine ⟨ξ,q,⟨coeff F,witness_eval D F⟩,?_,?_⟩
  · rw [← norm_sq_toLp (witness_memLp D F), witness_lp D F]
    have hn : ‖F‖ ≤ 1 := (modulation_norm ξ hf hFp).trans_le
      (bounded_norm hFp 1 (by norm_num) hbF)
    nlinarith [partial_norm D F, norm_nonneg (truncates D F)]
  · rw [witness_integral D (memLp_modulation ξ hf hFp), Complex.ofReal_re]
    exact hξ

#print axioms witness_eval
#print axioms measurable_witness
end BKLMPolynomialInverseWitness
