module

public import BKLMWickProductProjection
public import BKLMGradientBandEnergy

@[expose] public section


open MeasureTheory ProbabilityTheory MvPolynomial
open scoped RealInnerProductSpace
noncomputable section
namespace BKLMWickProductBands
open BKLMWickProductProjection BKLMHermiteGradeProjection BKLMWickGradientPolynomial
open BKLMWickProjectionEnergy BKLMWickProjectionBound BKLMWickPureTensor
open BKLMWickPureContraction BKLMWickContractionLinearity

variable {ι J K L : Type*} [Fintype ι] [Fintype J] [Fintype K] [Fintype L]
local notation "V" => EuclideanSpace ℝ ι
local notation "Word" => fun p => Fin p → ι
local notation "γ" => stdGaussian V

def wickPolynomial (p : ℕ) (c : J → ℝ) (u : J → V) : MvPolynomial ι ℝ :=
  ∑ j, C (c j) * jetPolynomial p (u j)

theorem wickPolynomial_degree (p : ℕ) (c : J → ℝ) (u : J → V) :
    (wickPolynomial p c u).totalDegree ≤ p := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact jetPolynomial_degree _ _

theorem wickPolynomial_eval (p : ℕ) (c : J → ℝ) (u : J → V) (x : V) :
    eval x.ofLp (wickPolynomial p c u) = wick p c u x := by
  simp only [wickPolynomial, map_sum, map_mul, eval_C, jetPolynomial_eval, wick]

theorem frobenius_contraction {a b i : ℕ} (A : Word (a+i) → ℝ) (B : Word (b+i) → ℝ) :
    (∑ x : Word a, ∑ y : Word b, (contraction A B x y)^2) ≤
      (∑ w, (A w)^2) * ∑ w, (B w)^2 := by
  calc
    _ ≤ ∑ x : Word a, ∑ y : Word b,
        (∑ z : Word i, (A (Fin.append x z))^2) * ∑ z : Word i, (B (Fin.append y z))^2 := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ x : Word a, ∑ z : Word i, (A (Fin.append x z))^2) *
        (∑ y : Word b, ∑ z : Word i, (B (Fin.append y z))^2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      exact (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [append_sum a i (fun w => (A w)^2), append_sum b i (fun w => (B w)^2)]

def productFactor (i a b : ℕ) : ℝ :=
  (((i+a).factorial : ℝ) * ((i+b).factorial : ℝ) * ((a+b).factorial : ℝ)) /
    ((i.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ))

theorem projection_energy (i a b : ℕ)
    (c : J → ℝ) (d : K → ℝ) (e : L → ℝ)
    (u : J → V) (v : K → V) (w : L → V)
    (hproj :
      (∫ x, (wick (a+b) e w x)^2 ∂γ) =
      ∫ x, wick (i+a) c u x * wick (i+b) d v x * wick (a+b) e w x ∂γ) :
    ((a+b).factorial : ℝ)*(∫ x, (wick (a+b) e w x)^2 ∂γ) ≤
      (productFactor i a b)^2 *
      ((∑ z, (tensor (a+i) c u z)^2) * ∑ z, (tensor (b+i) d v z)^2) := by
  let A := tensor (a+i) c u
  let B := tensor (b+i) d v
  let T := tensor (a+b) e w
  let M : ℝ := (∑ z, (A z)^2) * ∑ z, (B z)^2
  apply energy_of_pairing _ (∑ z, (T z)^2) (pairing (contraction A B) T) M
    _ _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by dsimp [M]; positivity)
  · simp only [pow_two, wick_gram, T]
  · rw [hproj, integral_product_contraction, productFactor]
  · exact (pairing_sq _ T).trans (mul_le_mul_of_nonneg_right (frobenius_contraction A B)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Exact actual polynomial decomposition and dimension-free lower-grade
second-moment control for the primitive recursion. -/
theorem product_bands [DecidableEq ι] (p q : ℕ) (c : J → ℝ) (d : K → ℝ)
    (u : J → V) (v : K → V) :
    ∃ (t : Finset (ι → ℕ)) (C : (ι → ℕ) → ℝ),
      (∀ z ∈ t, BKLMHermiteTensor.degree z ≤ p+q) ∧
      (∀ x : V, series t C x.ofLp = wick p c u x * wick q d v x) ∧
      (∀ k, (¬ ∃ i a b : ℕ, p=i+a ∧ q=i+b ∧ k=a+b) →
        (∫ x : V, (series (band t k) C x.ofLp)^2 ∂γ) = 0) ∧
      ∀ (i a b : ℕ), p=i+a → q=i+b →
      ((a+b).factorial : ℝ) * (∫ x : V, (series (band t (a+b)) C x.ofLp)^2 ∂γ) ≤
        (productFactor i a b)^2 *
        ((∑ z, (tensor p c u z)^2) * ∑ z, (tensor q d v z)^2) := by
  have hdeg := (totalDegree_mul (wickPolynomial p c u) (wickPolynomial q d v)).trans
    (Nat.add_le_add (wickPolynomial_degree p c u) (wickPolynomial_degree q d v))
  obtain ⟨t,C,ht,hpoly,hproj⟩ := polynomial_band _ _ hdeg
  have hp (x : V) : series t C x.ofLp = wick p c u x * wick q d v x := by
    rw [← hpoly, map_mul, wickPolynomial_eval, wickPolynomial_eval]
  refine ⟨t,C,ht,hp,?_,?_⟩
  · intro k hn
    obtain ⟨l,e,w,hw,he⟩ := hproj k
    simp_rw [map_mul, wickPolynomial_eval] at he
    simp_rw [← hw]
    exact he.trans (integral_product_of_none p q k c d e u v w hn)
  · intro i a b hpa hqb
    subst p
    subst q
    obtain ⟨l,e,w,hw,he⟩ := hproj (a+b)
    simp_rw [map_mul, wickPolynomial_eval] at he
    have hh := projection_energy i a b c d e u v w he
    let Ec (n : ℕ) := ∑ z, (tensor n c u z)^2
    let Ed (n : ℕ) := ∑ z, (tensor n d v z)^2
    change _ ≤ _ * (Ec (a+i) * Ed (b+i)) at hh
    change _ ≤ _ * (Ec (i+a) * Ed (i+b))
    rw [Nat.add_comm i a, Nat.add_comm i b]
    simpa only [hw] using hh

#print axioms frobenius_contraction
#print axioms product_bands
end BKLMWickProductBands
