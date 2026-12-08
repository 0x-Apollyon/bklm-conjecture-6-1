module

public import BKLMPhaseHaar

@[expose] public section


open MeasureTheory BoundedContinuousFunction
open scoped BoundedContinuousFunction ComplexConjugate

noncomputable section
namespace BKLMCompactPhases

/-- Frequency characters as a closed subgroup of the coordinate torus.
The topology is pointwise from the ambient product, not a separately
chosen dual topology. -/
def phaseSubgroup (G : Type*) [Group G] : Subgroup (G → Circle) where
  carrier := { f | f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b }
  one_mem' := by simp
  mul_mem' := by
    rintro f g ⟨hf,hfm⟩ ⟨hg,hgm⟩
    constructor
    · simp [hf,hg]
    · intro a b
      simp only [Pi.mul_apply, hfm, hgm]
      exact mul_mul_mul_comm _ _ _ _
  inv_mem' := by
    rintro f ⟨hf,hfm⟩
    constructor
    · simp [hf]
    · intro a b
      simp only [Pi.inv_apply, hfm, mul_inv_rev, mul_comm]

abbrev Phase (G : Type*) [Group G] := phaseSubgroup G

theorem closed_phase (G : Type*) [Group G] : IsClosed (phaseSubgroup G : Set (G → Circle)) := by
  have h : (phaseSubgroup G : Set (G → Circle)) = Set.range ((↑) : (G →* Circle) → G → Circle) := by
    ext f
    constructor
    · rintro ⟨h₁,hm⟩
      exact ⟨{ toFun := f, map_one' := h₁, map_mul' := hm },rfl⟩
    · rintro ⟨c,rfl⟩
      exact ⟨map_one c, map_mul c⟩
  rw [h]
  exact MonoidHom.isClosed_range_coe G Circle

instance {G : Type*} [Group G] : CompactSpace (Phase G) :=
  isCompact_iff_compactSpace.mp (closed_phase G).isCompact

instance {G : Type*} [Group G] [Countable G] : PolishSpace (Phase G) := by
  let : PolishSpace Circle :=
    (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  exact (closed_phase G).polishSpace

instance {G : Type*} [Group G] : MeasurableSpace (Phase G) := borel _
instance {G : Type*} [Group G] : BorelSpace (Phase G) := ⟨rfl⟩

variable {G : Type*} [Group G]

def evaluation : G →* (Phase G →ᵇ ℂ) where
  toFun g := BoundedContinuousFunction.mkOfCompact
    ⟨fun h => (h.val g : ℂ), continuous_subtype_val.comp ((continuous_apply g).comp continuous_subtype_val)⟩
  map_one' := by
    ext h
    change (h.val 1 : ℂ) = 1
    rw [h.property.1, Circle.coe_one]
  map_mul' a b := by
    ext h
    change (h.val (a*b) : ℂ) = (h.val a : ℂ) * (h.val b : ℂ)
    rw [h.property.2, Circle.coe_mul]

@[simp] theorem evaluation_apply (g : G) (h : Phase G) :
    evaluation g h = (h.val g : ℂ) := rfl

theorem evaluation_star (g : G) : star (evaluation g) = evaluation g⁻¹ := by
  ext h
  have h0 : h.val g * h.val g⁻¹ = 1 := by rw [← h.property.2, mul_inv_cancel, h.property.1]
  have hi : h.val g⁻¹ = (h.val g)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h0)
  change conj (h.val g : ℂ) = (h.val g⁻¹ : ℂ)
  rw [hi, Circle.coe_inv_eq_conj]

theorem evaluation_sep (x y : Phase G) (hxy : x ≠ y) :
    ∃ g, evaluation g x ≠ evaluation g y := by
  contrapose! hxy
  apply Subtype.ext
  funext g
  exact Subtype.ext (hxy g)

theorem evaluation_mul_phase (g : G) (h k : Phase G) :
    evaluation g (h*k) = evaluation g h * evaluation g k := by
  rw [evaluation_apply, evaluation_apply, evaluation_apply]
  rfl

theorem equal_phase_laws [Countable G] (μ ν : Measure (Phase G))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g, (∫ x, evaluation g x ∂μ) = ∫ x, evaluation g x ∂ν) : μ = ν :=
  BKLMPhaseHaar.ext_of_characters evaluation evaluation_star evaluation_sep μ ν h

/-- A phase marginal whose nontrivial evaluation Fourier coefficients
vanish is itself an invariant full-support probability measure. -/
theorem phase_law_haar [Countable G] (μ : Measure (Phase G))
    [IsProbabilityMeasure μ] (h : ∀ g ≠ 1, (∫ x, evaluation g x ∂μ) = 0) :
    μ.IsHaarMeasure := by
  let : μ.IsMulLeftInvariant :=
    BKLMPhaseHaar.invariant_of_vanishing evaluation evaluation_star evaluation_sep evaluation_mul_phase μ h
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ
    (by simp) (by simp) (by simp)

#print axioms closed_phase
#print axioms evaluation
#print axioms equal_phase_laws
#print axioms phase_law_haar
end BKLMCompactPhases
