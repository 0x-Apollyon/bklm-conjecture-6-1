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

/-!
# Bhangale–Khot–Liu–Minzer, Conjecture 6.1

Source: A. Bhangale, S. Khot, Y. P. Liu, D. Minzer, *A Counting Lemma for Somewhat Restricted
3-APs*, arXiv:2608.17365v1, Section 6, Conjecture 6.1 and Eq. (18).

## The conjecture in the source

For every `α > 0` there is `β > 0` such that for every `n` and every `f : ℂ^{2n} → {0,1}` of
measure at least `α`,
`E[f(G₁, G₄) f(G₂, G₅) f(G₃, G₆)] ≥ β`,
where each `Gᵢ` is `n`-dimensional, coordinates are independent, and in each coordinate
`(G₁, …, G₆)` is a centred complex Gaussian with covariance matrix `M` from Eq. (18):
`M((a,i),(b,j)) = E[ω^{a xᵢ} ω^{-b xⱼ}]` for `(x₁,x₂,x₃)` uniform on `{(x, x+a, x+2a)}` with
`x ∈ 𝔽₃`, `a ∈ {0,1}`.

## How it is encoded here

* `Output n` is `ℂ^{{0,1} × [n]}` with its real Euclidean structure. Sector `0` holds the
  coordinates of `G₁, G₂, G₃` (one role at a time) and sector `1` those of `G₄, G₅, G₆`, so a
  point of `Output n` is one argument pair `(Gᵢ, Gᵢ₊₃)` of `f`.
* `ζ = e^{2πi/3}`. `rotation n` multiplies sector `0` by `ζ̄` and sector `1` by `ζ`.
* `seedLaw n` is a proper complex Gaussian on `Output n` with `E|zₖ|² = 1/2` in every coordinate
  (each real coordinate has variance `1/4`). For independent seeds `z, w ∼ seedLaw n`, the
  three roles are `z + w`, `z + rotation n w`, `z + (rotation n)⁻¹ w` (`readTriple`), and
  `tripleLaw n` is their joint law.
* Then, coordinatewise, each role has `E|G|² = 1`, the two sectors are independent, and two
  distinct roles have correlation `(1 + ω)/2` or `(1 + ω²)/2` with the pattern of Eq. (18).
  The pseudo-covariance `E[G Gᵀ]` vanishes, i.e. the Gaussian is **proper** (circular).
* `properMarginal n` is the standard proper complex Gaussian on `Output n` (`E|zₖ|² = 1`); it is
  the law of each single role, i.e. the measure in which `f` must have mass at least `α`.
* `f` is the indicator of a measurable set `D`; the same `D` is used in all three roles.

## Known interpretation choices

* The source says "centred complex Gaussian with covariance matrix `M`" without the word
  "proper". This file reads it as proper (`E[G Gᵀ] = 0`), the convention of the source's
  Section 5.1.3 (`G = P^{1/2} Z` with `Z ∼ CN(0, I)`; footnote 6 defines properness).
* The covariance used is the Hermitian matrix `E[ω^{a xᵢ} ω^{-b xⱼ}]` from the definition of
  Eq. (18), with the two sectors uncorrelated.
* `α` and `β` range over `ℝ≥0∞`; `α > 1` makes the hypothesis vacuous.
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
  sorry

end BKLM61
