module

public import BKLMRotationalBox

@[expose] public section


open MeasureTheory ProbabilityTheory WithLp
open scoped ComplexConjugate
namespace BKLMComplexRotationalBox

open BKLMGaussianCenter BKLMCenteredBox

/-- The two conjugate sectors, each with n complex coordinates, equipped
with their real Hilbert structure. -/
abbrev Output (n : ℕ) := PiLp 2 (fun _ : Fin 2 × Fin n => ℂ)

noncomputable def ζ : ℂ := ⟨-1/2, Real.sqrt 3/2⟩

theorem ζ_norm : ‖ζ‖ = 1 := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : ‖ζ‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change (-1/2 : ℝ)*(-1/2)+(Real.sqrt 3/2)*(Real.sqrt 3/2)=1
    nlinarith only [h]
  nlinarith [norm_nonneg ζ]

noncomputable def planeRotate (a : ℂ) (ha : ‖a‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := a*z
  invFun z := conj a*z
  left_inv z := by
    change conj a * (a*z) = z
    rw [← mul_assoc, Complex.conj_mul', ha]
    simp
  right_inv z := by
    change a * (conj a*z) = z
    rw [← mul_assoc, Complex.mul_conj', ha]
    simp
  map_add' z w := mul_add _ _ _
  map_smul' r z := by
    change a * ((r : ℂ)*z) = (r : ℂ)*(a*z)
    ring
  norm_map' z := by simp [ha]

/-- Multiplication by the conjugate of ζ in the first sector, and by ζ in the second. -/
noncomputable def rotation (n : ℕ) : Output n ≃ₗᵢ[ℝ] Output n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    planeRotate (if i.1 = 0 then conj ζ else ζ) (by split <;> simp [ζ_norm])

theorem rotation_apply (n : ℕ) (z : Output n) (i : Fin 2 × Fin n) :
    rotation n z i = (if i.1 = 0 then conj ζ else ζ) * z i := rfl

theorem rotation_symm_apply (n : ℕ) (z : Output n) (i : Fin 2 × Fin n) :
    (rotation n).symm z i = conj (if i.1 = 0 then conj ζ else ζ) * z i := rfl

theorem rotation_cancellation (n : ℕ) (z : Output n) :
    rotation n z + (rotation n).symm z + z = 0 := by
  have hζ : ζ + conj ζ + 1 = 0 := by
    apply Complex.ext <;> simp [ζ]
  have hζ' : conj ζ + ζ + 1 = 0 := by rw [add_comm (conj ζ) ζ, hζ]
  apply PiLp.ext
  intro i
  change rotation n z i + (rotation n).symm z i + z i = 0
  rw [rotation_apply, rotation_symm_apply]
  by_cases h : i.1 = 0
  · simp only [if_pos h, Complex.conj_conj]
    rw [show conj ζ * z i + ζ * z i + z i = (conj ζ + ζ + 1)*z i by ring, hζ', zero_mul]
  · simp only [if_neg h]
    rw [show ζ * z i + conj ζ * z i + z i = (ζ + conj ζ + 1)*z i by ring, hζ, zero_mul]

/-- Independent proper Gaussian seeds in two conjugate sectors. Each real
coordinate of a seed has variance 1/4, so the resulting complex role has
variance one. -/
noncomputable def seedLaw (n : ℕ) : Measure (Output n) := scaledGaussian (1/2) (Output n)

instance (n : ℕ) : IsProbabilityMeasure (seedLaw n) := by unfold seedLaw; infer_instance

/-- The explicit same-coordinate complex seed model of BKLM recurrence,
before applying the same set or different test functions in each role. -/
noncomputable def readTriple (n : ℕ) (z : Output n × Output n) : Output n × Output n × Output n :=
  (z.1+z.2, z.1+rotation n z.2, z.1+(rotation n).symm z.2)

theorem measurable_readTriple (n : ℕ) : Measurable (readTriple n) := by
  unfold readTriple
  fun_prop

/-- Exponent-four box estimate for arbitrary measurable bounded complex test functions
in the two conjugate-sector model, uniformly over all dimensions. -/
theorem complex_box_bound (n : ℕ) {f g h : Output n → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1) :
    ‖∫ r, f r.1 * g r.2.1 * h r.2.2 ∂((seedLaw n).prod (seedLaw n)).map (readTriple n)‖^4 ≤
      centeredBox (seedLaw n) (seedLaw n) f := by
  rw [integral_map (measurable_readTriple n).aemeasurable (by fun_prop)]
  exact BKLMRotationalBox.rotational_box_bound (rotation n) (rotation_cancellation n)
    (1/2) hf hg hh bf bg bh

#print axioms rotation_cancellation
#print axioms complex_box_bound
end BKLMComplexRotationalBox
