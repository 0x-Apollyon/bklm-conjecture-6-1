/-
Copyright 2026 Aditya Manuja.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib
public import BKLMConjecture61

/-!
# Proof of BKLM Conjecture 6.1

The definitions below are identical to those in `Challenge.lean`. They are the same terms as the
definitions used by the proof library in `lean/` (`BKLMComplexRotationalBox`,
`BKLMGaussianCenter`, `BKLMComplexBoxMoments`, `BKLMConjecture61`), so the final theorem is
`BKLMConjecture61.conjecture61` read through these definitions. See `README.md` for the proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal

namespace BKLM61

/-- Two conjugate sectors of `n` complex coordinates, with the real Euclidean structure. -/
abbrev Output (n : ℕ) := PiLp 2 (fun _ : Fin 2 × Fin n => ℂ)

/-- Standard Gaussian rescaled by a scalar `s`; its covariance is `s²` times the identity. -/
noncomputable def scaledGaussian (s : ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] : Measure E :=
  (stdGaussian E).map ((s • ContinuousLinearMap.id ℝ E : E →L[ℝ] E))

/-- The primitive cube root of unity `ζ = e^{2πi/3}`. -/
noncomputable def ζ : ℂ := ⟨-1/2, Real.sqrt 3/2⟩

theorem ζ_norm : ‖ζ‖ = 1 := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : ‖ζ‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change (-1/2 : ℝ)*(-1/2)+(Real.sqrt 3/2)*(Real.sqrt 3/2)=1
    nlinarith only [h]
  nlinarith [norm_nonneg ζ]

/-- Multiplication by a unit complex number, as a real linear isometry of `ℂ`. -/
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

/-- Multiplication by `ζ̄` in sector `0` and by `ζ` in sector `1`. -/
noncomputable def rotation (n : ℕ) : Output n ≃ₗᵢ[ℝ] Output n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    planeRotate (if i.1 = 0 then conj ζ else ζ) (by split <;> simp [ζ_norm])

/-- Proper complex Gaussian seed: each real coordinate has variance `1/4`. -/
noncomputable def seedLaw (n : ℕ) : Measure (Output n) := scaledGaussian (1/2) (Output n)

/-- The three roles built from two independent seeds. -/
noncomputable def readTriple (n : ℕ) (z : Output n × Output n) :
    Output n × Output n × Output n :=
  (z.1+z.2, z.1+rotation n z.2, z.1+(rotation n).symm z.2)

/-- Joint law of the three roles: the Gaussian law of Eq. (18), coordinatewise. -/
noncomputable def tripleLaw (n : ℕ) : Measure (Output n × Output n × Output n) :=
  ((seedLaw n).prod (seedLaw n)).map (readTriple n)

/-- Proper standard complex Gaussian on `Output n` (real variance `1/2` per real coordinate). -/
noncomputable def properMarginal (n : ℕ) : Measure (Output n) :=
  scaledGaussian (Real.sqrt 2)⁻¹ (Output n)

/-- **BKLM Conjecture 6.1.** Dimension-uniform lower bound on the probability that all three
roles of the Eq. (18) Gaussian land in the same set `D` of `properMarginal`-measure at least `α`. -/
theorem conjecture61 (α : ℝ≥0∞) (hα : 0 < α) :
    ∃ β : ℝ≥0∞, 0 < β ∧ ∀ n (D : Set (Output n)), MeasurableSet D →
      α ≤ properMarginal n D →
        β ≤ tripleLaw n {x | x.1 ∈ D ∧ x.2.1 ∈ D ∧ x.2.2 ∈ D} := by
  obtain ⟨β, hβ, H⟩ := BKLMConjecture61.conjecture61 α hα
  exact ⟨β, hβ, fun n D hD hm => H n D hD hm⟩

end BKLM61
