module

public import BKLMUniformEuclidean

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace BKLMUniformHilbert
open BKLMHilbertSeedResidualWitness BKLMRolePolynomialPhase

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [SecondCountableTopology F]

def conjugate (e : E ≃ₗᵢ[ℝ] F) (J : E ≃ₗᵢ[ℝ] E) : F ≃ₗᵢ[ℝ] F :=
  (e.symm.trans J).trans e

def pairMap (e : E ≃ₗᵢ[ℝ] F) : WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (F × F) :=
  e.withLpProdCongr 2 e

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [SecondCountableTopology F] in
theorem pair_role (e : E ≃ₗᵢ[ℝ] F) (J : E ≃ₗᵢ[ℝ] E) (p : WithLp 2 (E × E)) :
    e (roleMap J p) = roleMap (conjugate e J) (pairMap e p) := by
  simp [roleMap_apply,conjugate,pairMap]

theorem triple_conjugate (e : E ≃ₗᵢ[ℝ] F) (J : E ≃ₗᵢ[ℝ] E) (f : F → ℂ)
    (hf : Measurable f) :
    triple J (f ∘ e) = triple (conjugate e J) f := by
  let w := pairMap e
  have hw : MeasurePreserving w (stdGaussian (WithLp 2 (E×E))) (stdGaussian (WithLp 2 (F×F))) :=
    ⟨w.continuous.measurable,stdGaussian_map w⟩
  let g : WithLp 2 (F×F) → ℂ := fun p => f (roleMap (LinearIsometryEquiv.refl ℝ F) p) *
    f (roleMap (conjugate e J) p) * f (roleMap (conjugate e J).symm p)
  have hg : Measurable g :=
    ((hf.comp (roleMap (LinearIsometryEquiv.refl ℝ F)).measurable).mul
      (hf.comp (roleMap (conjugate e J)).measurable)).mul
      (hf.comp (roleMap (conjugate e J).symm).measurable)
  change _ = ∫ p, g p ∂stdGaussian (WithLp 2 (F×F))
  rw [← hw.map_eq,integral_map hw.measurable.aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  change (f (e (roleMap (LinearIsometryEquiv.refl ℝ E) x)) * f (e (roleMap J x)) *
    f (e (roleMap J.symm x))) = g (w x)
  rw [pair_role,pair_role,pair_role]
  have hr : conjugate e (LinearIsometryEquiv.refl ℝ E) = LinearIsometryEquiv.refl ℝ F := by
    ext x
    simp [conjugate]
  have hs : conjugate e J.symm = (conjugate e J).symm := rfl
  rw [hr,hs]

theorem uniform_hilbert (α : ℝ) (hα : 0 < α) :
    ∃ β > 0, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
      (J : E ≃ₗᵢ[ℝ] E) (_hJ : ∀ x, x+J x+J.symm x=0)
      (f : E → ℝ) (_hf : Measurable f),
      (∀ x, f x ∈ Set.Icc 0 1) →
      α ≤ (∫ x, f x ∂stdGaussian E) →
      β ≤ (triple J (fun x => (f x : ℂ))).re := by
  obtain ⟨β,hβ,H⟩ := BKLMUniformEuclidean.uniform_recurrence α hα
  refine ⟨β,hβ,?_⟩
  intro E _ _ _ _ _ _ J hJ f hf h01 hd
  let b := stdOrthonormalBasis ℝ E
  let e := b.repr
  let w := e.symm
  let L := conjugate e J
  have hL (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : x+L x+L.symm x=0 := by
    have h := congrArg e (hJ (e.symm x))
    simpa [L,conjugate,LinearIsometryEquiv.map_add] using h
  have mp : MeasurePreserving w (stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (stdGaussian E) := ⟨w.continuous.measurable,stdGaussian_map w⟩
  have hm : α ≤ ∫ x, (f ∘ w) x ∂stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
    change α ≤ ∫ x, f (w x) ∂stdGaussian _
    rw [← integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable,mp.map_eq]
    exact hd
  have hb := H _ L hL (f ∘ w) (hf.comp mp.measurable) (fun _ => h01 _) hm
  have eq : conjugate w L = J := by
    ext x
    simp [w,L,conjugate]
  have ht := triple_conjugate w L (fun x => (f x : ℂ)) hf.complex_ofReal
  rw [eq] at ht
  exact hb.trans_eq (congrArg Complex.re ht)

#print axioms uniform_hilbert
end BKLMUniformHilbert
