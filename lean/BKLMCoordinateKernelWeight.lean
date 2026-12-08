module

public import BKLMGaussianKernelWeight
public import BKLMTakagiActualFrame

@[expose] public section


open MeasureTheory ProbabilityTheory WithLp
noncomputable section
namespace BKLMCoordinateKernelWeight
open BKLMGaussianKernelWeight BKLMGaussianPositionError
open BKLMHermiteTensor BKLMHermiteKernelMatrix BKLMTakagiActualFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

def functional (v : ι → ℂ) : E →L[ℝ] ℂ :=
  ({toFun := fun x => linearTest v x.ofLp
    map_add' := fun x y => by
      unfold linearTest
      simp only [ofLp_add, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
    map_smul' := fun t x => by
      unfold linearTest
      simp only [RingHom.id_apply, ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.real_smul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring} : E →ₗ[ℝ] ℂ).toContinuousLinearMap

theorem functional_basis (v : ι → ℂ) (j : ι) :
    functional v (EuclideanSpace.basisFun ι ℝ j) = v j := by
  change linearTest v (EuclideanSpace.basisFun ι ℝ j).ofLp = _
  rw [show (EuclideanSpace.basisFun ι ℝ j).ofLp = Pi.single (M := fun _ => ℝ) j 1 by
    rw [EuclideanSpace.basisFun_apply]; rfl]
  unfold linearTest
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

/-- Weighted midpoint budget in the native product coordinates of the finite
Hermite coefficient matrix, with no change in the numerical constant. -/
theorem coordinate_midpoint (f q : (ι → ℝ) → ℂ) (hf : Measurable f) (hq : Measurable q)
    (hbound : ∀ x, ‖f x‖ ≤ 1)
    (hI : Integrable (fun x => (1+‖(toLp 2 x : E)‖^2)*‖q x - f x‖^2) (law ι))
    (η : ℝ) (he : (∫ x, (1+‖(toLp 2 x : E)‖^2)*‖q x - f x‖^2 ∂law ι) ≤ η)
    (v : ι → ℂ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
        ‖linearTest v p.1‖^2 * ‖q (midpoint r p.1 p.2)‖^2) ((law ι).prod (law ι)) ∧
      (∫ p : (ι → ℝ) × (ι → ℝ), ‖linearTest v p.1‖^2 * ‖q (midpoint r p.1 p.2)‖^2
        ∂(law ι).prod (law ι)) ≤ (2+η) * ∑ j, ‖v j‖^2 := by
  let m := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hmp : MeasurePreserving m (law ι) (stdGaussian E) :=
    ⟨m.measurable,map_pi_eq_stdGaussian⟩
  let F : E → ℂ := f ∘ m.symm
  let Q : E → ℂ := q ∘ m.symm
  let W : E → ℝ := fun x => (1+‖x‖^2)*‖Q x-F x‖^2
  have hW : W ∘ m = fun x => (1+‖(toLp 2 x : E)‖^2)*‖q x - f x‖^2 := by
    funext x
    simp only [W, Q, F, Function.comp_apply, m.symm_apply_apply]
    rfl
  have hint : Integrable W (stdGaussian E) := by
    rw [← hmp.map_eq, integrable_map_measure]
    · rw [hW]; exact hI
    · exact ((continuous_const.add (continuous_norm.pow 2)).measurable.mul
        (((hq.sub hf).comp m.symm.measurable).norm.pow_const 2)).aestronglyMeasurable
    · exact m.measurable.aemeasurable
  have hboundW : ∫ x, W x ∂stdGaussian E ≤ η := by
    rw [← hmp.integral_comp m.measurableEmbedding]
    change (∫ x, (W ∘ m) x ∂law ι) ≤ η
    rwa [hW]
  obtain ⟨hi, hb⟩ := weighted_midpoint (EuclideanSpace.basisFun ι ℝ) (functional v) F Q
    (hf.comp m.symm.measurable) (hq.comp m.symm.measurable) (fun x => hbound _) hint η hboundW
  simp only [functional_basis] at hb
  have hprod := hmp.prod hmp
  have hme' : MeasurableEmbedding (Prod.map m m) := m.measurableEmbedding.prodMap m.measurableEmbedding
  let G : E × E → ℝ := fun p => ‖functional v p.1‖^2 * ‖Q (pair p).1‖^2
  have hg (p : (ι → ℝ) × (ι → ℝ)) : G (Prod.map m m p) =
      ‖linearTest v p.1‖^2 * ‖q (midpoint r p.1 p.2)‖^2 := by
    rfl
  have hgm : Measurable G := by
    dsimp [G,Q]
    fun_prop
  have hmap : Integrable G (((law ι).prod (law ι)).map (Prod.map m m)) := hprod.map_eq.symm ▸ hi
  have hi' := (integrable_map_measure hgm.aestronglyMeasurable hprod.measurable.aemeasurable).mp hmap
  have hb' := hprod.integral_comp hme' G
  change Integrable (fun p => G (Prod.map m m p)) _ at hi'
  change (∫ p, G (Prod.map m m p) ∂(law ι).prod (law ι)) =
    ∫ p, G p ∂(stdGaussian E).prod (stdGaussian E) at hb'
  simp_rw [hg] at hi' hb'
  exact ⟨hi', hb'.le.trans hb⟩

#print axioms functional_basis
#print axioms coordinate_midpoint
end BKLMCoordinateKernelWeight
