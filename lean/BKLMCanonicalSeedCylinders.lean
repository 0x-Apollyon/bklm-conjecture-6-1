module

public import BKLMCanonicalGaussianGram
public import Mathlib.Probability.ProductMeasure

@[expose] public section


open MeasureTheory ProbabilityTheory Matrix WithLp
noncomputable section
namespace BKLMCanonicalSeedCylinders
open BKLMCanonicalGaussianGram

variable {S J : Type*} [DecidableEq S] [Fintype J] [DecidableEq J]
variable (s : Finset S)
local notation "γ" => Measure.infinitePi (fun _ : S => gaussianReal 0 1)

/-- A finite linear probe of an actual countable independent seed array.
The covariance is determined before extending the resulting law by cylinders. -/
theorem finite_cylinder_gaussian (A : Matrix J s ℝ) :
    (γ).map (fun x => clm A (toLp 2 (s.restrict x))) =
      multivariateGaussian 0 (gram A) := by
  let f : (s → ℝ) → EuclideanSpace ℝ J := fun x => clm A (toLp 2 x)
  have hf : Measurable f := (clm A).continuous.measurable.comp
    (PiLp.continuous_toLp 2 (fun _ : s => ℝ)).measurable
  have hR : Measurable (s.restrict (π := fun _ => ℝ)) := Finset.measurable_restrict _
  calc
    _ = ((γ).map (s.restrict (π := fun _ => ℝ))).map f := (Measure.map_map hf hR).symm
    _ = _ := by
      rw [Measure.infinitePi_map_restrict]
      change (Measure.pi (fun _ : s => gaussianReal 0 1)).map ((clm A) ∘ (toLp 2)) = _
      rw [← Measure.map_map (clm A).continuous.measurable
        (PiLp.continuous_toLp 2 (fun _ : s => ℝ)).measurable, map_pi_eq_stdGaussian, matrix_map]

#print axioms finite_cylinder_gaussian
end BKLMCanonicalSeedCylinders
