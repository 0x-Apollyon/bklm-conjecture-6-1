module

public import BKLMWickDirectionalGram

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace BKLMWickPureTensor
open BKLMWickJetLeibniz BKLMWickDirectionalGram BKLMWickJetIntegrability

variable {ι J K : Type*} [Fintype ι] [Fintype J] [Fintype K]
local notation "V" => EuclideanSpace ℝ ι

def power (n : ℕ) (u : V) (w : Fin n → ι) : ℝ := ∏ i, u (w i)

def tensor (n : ℕ) (c : J → ℝ) (u : J → V) (w : Fin n → ι) : ℝ :=
  ∑ j, c j * power n (u j) w

def wick (n : ℕ) (c : J → ℝ) (u : J → V) (x : V) : ℝ :=
  ∑ j, c j * direction n (u j) x

theorem power_gram (n : ℕ) (u v : V) :
    (∑ w : Fin n → ι, power n u w * power n v w) = ⟪u,v⟫^n := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial, Fintype.sum_pow, power, ← Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.prod_congr rfl
  intro i _
  exact mul_comm _ _

theorem tensor_gram (n : ℕ) (c : J → ℝ) (d : K → ℝ) (u : J → V) (v : K → V) :
    (∑ w : Fin n → ι, tensor n c u w * tensor n d v w) =
      ∑ j, ∑ k, c j * d k * ⟪u j,v k⟫^n := by
  classical
  unfold tensor
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [show ∀ w, c j * power n (u j) w * (d k * power n (v k) w) =
    (c j*d k) * (power n (u j) w * power n (v k) w) by intro w; ring,
    ← Finset.mul_sum, power_gram]

theorem integral_wick (p q : ℕ) (c : J → ℝ) (d : K → ℝ) (u : J → V) (v : K → V) :
    (∫ x, wick p c u x * wick q d v x ∂stdGaussian V) =
      ∑ j, ∑ k, c j * d k * (if p=q then (p.factorial : ℝ) * ⟪u j,v k⟫^p else 0) := by
  classical
  have hi (j : J) (k : K) :
      Integrable (fun x => direction p (u j) x * direction q (v k) x) (stdGaussian V) := by
    have hg (r : ℕ) (a : V) : MemLp (direction r a) 2 (stdGaussian V) :=
      (directional_memLp_four a r (-‖a‖^2/2)).mono_exponent (by norm_num)
    exact (hg p (u j)).integrable_mul (hg q (v k))
  have hs (x : V) : wick p c u x * wick q d v x =
      ∑ j, ∑ k, (c j*d k) * (direction p (u j) x * direction q (v k) x) := by
    unfold wick
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hs]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => (hi j k).const_mul _))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => (hi j k).const_mul _)]
  simp_rw [integral_const_mul, BKLMWickDirectionalGram.integral_pair]

/-- The Gaussian Wick correspondence on finite sums of pure symmetric
powers exactly preserves their Frobenius Gram, with the (n!) scaling. -/
theorem wick_gram (n : ℕ) (c : J → ℝ) (d : K → ℝ) (u : J → V) (v : K → V) :
    (∫ x, wick n c u x * wick n d v x ∂stdGaussian V) =
      (n.factorial : ℝ) * ∑ w : Fin n → ι, tensor n c u w * tensor n d v w := by
  rw [integral_wick, tensor_gram, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [if_true]
  ring

#print axioms power_gram
#print axioms integral_wick
#print axioms wick_gram
end BKLMWickPureTensor
