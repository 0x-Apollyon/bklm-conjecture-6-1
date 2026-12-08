module

public import BKLMHermiteBasis
public import BKLMHilbertDiagonal
public import BKLMJointPhaseRefresh

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace ENNReal
noncomputable section
namespace BKLMFullMehlerSpectrum
open BKLMHermiteTensor BKLMHermiteComplete BKLMHermiteBasis BKLMJointPhaseRefresh

variable {ι : Type*} [Fintype ι]
local notation "γ" => law ι
local notation "Pγ" => Measure.prod (law ι) (law ι)
local notation "Ω" => (ι → ℝ) × (ι → ℝ)

def gaussianMix (r s : ℝ) (p : Ω) : ι → ℝ := fun i => r*p.1 i+s*p.2 i

theorem preserving_mix (r s : ℝ) (hrs : r^2+s^2=1) :
    MeasurePreserving (gaussianMix (ι := ι) r s) Pγ γ := by
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.toLp 2 _
  have he : (γ).map e = stdGaussian (EuclideanSpace ℝ ι) := map_pi_eq_stdGaussian
  have hm : Measurable (gaussianMix (ι := ι) r s) := by unfold gaussianMix; fun_prop
  refine ⟨hm, e.map_measurableEquiv_injective ?_⟩
  have hcomp : e ∘ gaussianMix r s = (refresh r s) ∘ Prod.map e e := by
    funext p
    ext i
    rfl
  rw [Measure.map_map e.measurable hm, hcomp,
    ← Measure.map_map (refresh r s).measurable (e.measurable.prodMap e.measurable),
    ← Measure.map_prod_map _ _ e.measurable e.measurable, he]
  exact refresh_law r s hrs

def pull (φ : Ω → (ι → ℝ)) (hφ : MeasurePreserving φ Pγ γ) :
    Lp ℂ 2 γ →L[ℂ] Lp ℂ 2 Pγ :=
  (Lp.compMeasurePreservingₗᵢ ℂ φ hφ).toContinuousLinearMap

theorem fst_preserving : MeasurePreserving (Prod.fst : Ω → _) Pγ γ :=
  measurePreserving_fst

theorem ae_pull_cmode (φ : Ω → (ι → ℝ)) (hφ : MeasurePreserving φ Pγ γ)
    (a : ι → ℕ) : (pull φ hφ (cmode a) : Ω → ℂ) =ᵐ[Pγ] fun x => (mode a (φ x) : ℂ) := by
  have he : (cmode a : (ι → ℝ) → ℂ) =ᵐ[γ] fun x => (mode a x : ℂ) :=
    (show MemLp (fun x => (mode a x : ℂ)) 2 γ from (memLp_mode a).ofReal).coeFn_toLp
  exact (Lp.coeFn_compMeasurePreserving (cmode a) hφ).trans (hφ.quasiMeasurePreserving.ae_eq_comp he)

/-- The actual two-role Gaussian pairing is diagonal on polynomial modes. -/
theorem cross_gram [DecidableEq ι] (r s : ℝ) (hrs : r^2+s^2=1) (a b : ι → ℕ) :
    inner ℂ (pull (gaussianMix r s) (preserving_mix r s hrs) (cmode a))
      (pull Prod.fst fst_preserving (cmode b)) =
      if a = b then (r : ℂ)^degree a * (mass a : ℂ) else 0 := by
  let X := pull (gaussianMix r s) (preserving_mix r s hrs) (cmode a)
  let Y := pull (Prod.fst : Ω → _) fst_preserving (cmode b)
  have he : (fun p => inner ℂ (X p) (Y p)) =ᵐ[Pγ]
      fun p => ((mode b p.1 * mode a (gaussianMix r s p) : ℝ) : ℂ) := by
    filter_upwards [ae_pull_cmode _ (preserving_mix r s hrs) a,
      ae_pull_cmode _ fst_preserving b] with p hX hY
    change X p = _ at hX
    change Y p = _ at hY
    rw [RCLike.inner_apply, hX, hY, Complex.conj_ofReal, Complex.ofReal_mul]
  change inner ℂ X Y = _
  rw [L2.inner_def, integral_congr_ae he, integral_prod _ ((L2.integrable_inner X Y).congr he)]
  simp_rw [integral_complex_ofReal]
  have hin (x : ι → ℝ) :
      (∫ y, mode b x * mode a (gaussianMix r s (x,y)) ∂γ) =
        r^degree a * (mode b x * mode a x) := by
    rw [integral_const_mul]
    change mode b x * (∫ y, mode a (fun i => r*x i+s*y i) ∂γ) = _
    rw [mehler_mode _ _ _ _ hrs]
    ring
  simp_rw [hin, integral_const_mul, integral_mode_mul_mode]
  by_cases hab : a = b
  · subst b; simp [mass]
  · simp [hab, Ne.symm hab]

/-- Exact full Gaussian Mehler spectrum for every complex L² observable in
finite dimensions, without a polynomial or boundedness assumption. -/
theorem hasSum_full_mehler (r s : ℝ) (hrs : r^2+s^2=1) (f : Lp ℂ 2 γ) :
    HasSum (fun a => (r : ℂ)^degree a *
        (Complex.normSq ((hermiteBasis (ι := ι)).repr f a) : ℂ))
      (inner ℂ (pull (gaussianMix r s) (preserving_mix r s hrs) f)
        (pull Prod.fst fst_preserving f)) := by
  classical
  apply BKLMHilbertDiagonal.hasSum_diagonal
  intro a b
  simp only [hermiteBasis_apply, normalized, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, cross_gram r s hrs]
  split
  · subst b
    have hc : ((scal a : ℂ)^2) * (mass a : ℂ) = 1 := by
      exact_mod_cast scal_sq_mul a
    calc
      _ = (r : ℂ)^degree a * (((scal a : ℂ)^2) * (mass a : ℂ)) := by ring
      _ = _ := by rw [hc, mul_one]
  · simp

#print axioms preserving_mix
#print axioms cross_gram
#print axioms hasSum_full_mehler
end BKLMFullMehlerSpectrum
