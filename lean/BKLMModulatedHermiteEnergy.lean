module

public import BKLMModulatedHermiteDerivative
public import BKLMGaussianDirectional
public import BKLMHeadDerivativeBudget

@[expose] public section


open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators
noncomputable section
namespace BKLMModulatedHermiteEnergy
open BKLMModulatedHermiteDerivative BKLMHermiteKernelMatrix BKLMHermiteTensor
open BKLMHermiteKernelGram BKLMHermiteBoxIntertwining BKLMTakagiActualFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

theorem memLp_series (c : (ι → Fin n) → ℂ) : MemLp (series c) 2 γ := by
  have hp (a : ι → Fin n) : MemLp (fun x : V => φ (modes n a) x.ofLp) 2 γ := by
    have hφ : Continuous (φ (modes n a)) := by
      unfold φ
      exact continuous_const.mul (Complex.continuous_ofReal.comp (BKLMHermiteComplete.continuous_mode _))
    rw [← map_pi_eq_stdGaussian]
    apply (memLp_map_measure_iff
      (g := fun x : V => φ (modes n a) x.ofLp)
      (hφ.comp (PiLp.continuous_ofLp _ _)).aestronglyMeasurable
      (by fun_prop : AEMeasurable (WithLp.toLp 2 : (ι → ℝ) → V) (law ι))).2
    exact memLp_φ (modes n a)
  simp_rw [show series c = fun x => ∑ a, c a * φ (modes n a) x.ofLp from funext (series_eval c)]
  exact memLp_finsetSum _ fun a _ => (hp a).const_mul (c a)

theorem memLp_observable (ξ : ι → ℝ) (c : (ι → Fin n) → ℂ) :
    MemLp (observable ξ c) 2 γ := by
  have hm : Continuous (observable ξ c) := (continuous_phase ξ).mul (continuous_series c)
  apply (memLp_series c).norm.mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by simp [observable, phase_norm]

theorem series_mass (c : (ι → Fin n) → ℂ) :
    (∫ x, ‖series c x‖^2 ∂γ) = BKLMHermitianRecurse.vecSq c := by
  let U : Matrix (ι → Fin n) Unit ℂ := fun a _ => c a
  have hh : Continuous (fun x => ‖series c x‖^2) := (continuous_series c).norm.pow 2
  rw [← map_pi_eq_stdGaussian, integral_map
    (by fun_prop : AEMeasurable (WithLp.toLp 2 : (ι → ℝ) → V) (law ι))
    hh.aestronglyMeasurable]
  have hs (x : ι → ℝ) :
      series c (WithLp.toLp 2 x) = BKLMTakagiKernelVector.vector (modes n) U () x :=
    series_eval c _
  simp_rw [hs, column_mass (modes n) (modes_injective n), BKLMHermitianRecurse.vecSq, Complex.sq_norm]
  rfl

theorem observable_mass (ξ : ι → ℝ) (c : (ι → Fin n) → ℂ) :
    (∫ x, ‖observable ξ c x‖^2 ∂γ) = BKLMHermitianRecurse.vecSq c := by
  simp only [observable, norm_mul, phase_norm, one_mul, series_mass]

theorem linear_basis (c : ι → ℂ) (i : ι) : linear c (EuclideanSpace.basisFun ι ℝ i) = c i := by
  rw [linear_apply, EuclideanSpace.basisFun_apply, Finset.sum_eq_single i]
  · simp 
  · intro j _ hj
    simp [hj]
  · simp

theorem derivative_basis_sq (ξ : ι → ℝ) (c : (ι → Fin n) → ℂ) (x : V) (i : ι) :
    ‖derivative ξ c x (EuclideanSpace.basisFun ι ℝ i)‖^2 = ‖series (shifted ξ c i) x‖^2 := by
  rw [derivative, linear_basis, norm_mul, phase_norm, one_mul]

theorem gradient_energy (ξ : ι → ℝ) (c : (ι → Fin n) → ℂ) :
    (∫ x, ∑ i, ‖derivative ξ c x (EuclideanSpace.basisFun ι ℝ i)‖^2 ∂γ) =
      ∑ i, BKLMHermitianRecurse.vecSq (shifted ξ c i) := by
  simp_rw [derivative_basis_sq]
  rw [integral_finsetSum _ (fun i _ => (memLp_two_iff_integrable_sq_norm (memLp_series
    (shifted ξ c i)).aestronglyMeasurable).1 (memLp_series _))]
  simp_rw [series_mass]

theorem actual_mehler_difference (a : ℝ) (ha : 0 < a) (ξ : ι → ℝ) (c : (ι → Fin n) → ℂ) :
    (∫ x, ‖(∫ y, observable ξ c (BKLMGaussianPath.path x y a) ∂γ) -
        observable ξ c x‖^2 ∂γ) ≤
      a^2 * (∑ i, BKLMHermitianRecurse.vecSq (shifted ξ c i)) := by
  rw [← gradient_energy ξ c]
  refine BKLMGaussianDirectional.mehler_difference_of_basis a ha _ _
    (hasFDerivAt_observable ξ c) (continuous_derivative ξ c) (memLp_observable ξ c)
    (EuclideanSpace.basisFun ι ℝ) ?_
  simp_rw [derivative_basis_sq]
  exact integrable_finsetSum _ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (memLp_series (shifted ξ c i)).aestronglyMeasurable).1 (memLp_series _)

#print axioms observable_mass
#print axioms gradient_energy
#print axioms actual_mehler_difference
end BKLMModulatedHermiteEnergy
