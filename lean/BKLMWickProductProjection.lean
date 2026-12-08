module

public import BKLMWickTensorProjection
public import BKLMWickTripleMoment

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickProductProjection

open BKLMWickJetLeibniz BKLMWickJetIntegrability BKLMWickTripleMoment
open BKLMWickPureTensor BKLMWickPureContraction BKLMWickContractionLinearity

variable {ι J K L : Type*} [Fintype ι] [Fintype J] [Fintype K] [Fintype L]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

theorem integral_product_triple (p q m : ℕ) (c : J → ℝ) (d : K → ℝ) (e : L → ℝ)
    (u : J → V) (v : K → V) (w : L → V) :
    (∫ x, wick p c u x * wick q d v x * wick m e w x ∂γ) =
      ∑ j, ∑ k, ∑ l, (c j*d k*e l) * tripleMoment p q m (u j) (v k) (w l) := by
  have hi (j : J) (k : K) (l : L) : Integrable
    (fun x => direction p (u j) x * direction q (v k) x * direction m (w l) x) γ :=
    triple_integrable (u j) (v k) (w l) p q m (-‖u j‖^2/2) (-‖v k‖^2/2) (-‖w l‖^2/2)
  have he (x : V) : wick p c u x * wick q d v x * wick m e w x =
      ∑ j, ∑ k, ∑ l, (c j*d k*e l) *
        (direction p (u j) x * direction q (v k) x * direction m (w l) x) := by
    simp only [wick, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset J))]
    rw [Finset.sum_comm (s := (Finset.univ : Finset L)) (t := (Finset.univ : Finset J))]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm (s := (Finset.univ : Finset L)) (t := (Finset.univ : Finset K))]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
    integrable_finsetSum _ (fun l _ => (hi j k l).const_mul _)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => (hi j k l).const_mul _))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => (hi j k l).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

/-- Product contractions do not require a forced derivative pair. In
particular the zero-contraction band is covered at the same Gaussian law. -/
theorem integral_product_contraction (i a b : ℕ) (c : J → ℝ) (d : K → ℝ) (e : L → ℝ)
    (u : J → V) (v : K → V) (w : L → V) :
    (∫ x, wick (i+a) c u x * wick (i+b) d v x * wick (a+b) e w x ∂γ) =
    (((i+a).factorial : ℝ) * ((i+b).factorial : ℝ) * ((a+b).factorial : ℝ)) /
      ((i.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ)) *
      pairing (contraction (tensor (a+i) c u) (tensor (b+i) d v)) (tensor (a+b) e w) := by
  rw [integral_product_triple, pairing_tensor]
  simp_rw [tripleMoment_matches, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem integral_product_of_none (p q m : ℕ) (c : J → ℝ) (d : K → ℝ) (e : L → ℝ)
    (u : J → V) (v : K → V) (w : L → V)
    (hn : ¬ ∃ i a b : ℕ, p=i+a ∧ q=i+b ∧ m=a+b) :
    (∫ x, wick p c u x * wick q d v x * wick m e w x ∂γ) = 0 := by
  rw [integral_product_triple]
  simp_rw [tripleMoment_of_none p q m _ _ _ hn, mul_zero, Finset.sum_const_zero]

#print axioms integral_product_contraction
#print axioms integral_product_of_none
end BKLMWickProductProjection
