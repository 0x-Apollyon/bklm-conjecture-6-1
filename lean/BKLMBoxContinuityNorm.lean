module

public import BKLMBoxDefinitions
public import BKLMWeightedMidpointApprox

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
noncomputable section
namespace BKLMBoxContinuityNorm
open BKLMBoxDefinitions BKLMHermiteTensor BKLMFullMehlerSpectrum
open BKLMHermiteKernelMatrix BKLMModulatedCorrelation

variable {ι : Type*} [Fintype ι]
local notation "X" => (ι → ℝ)
local notation "Γ" => law ι
local notation "PΓ" => Measure.prod (law ι) (law ι)
local notation "L" => Lp ℂ 2 (law ι)

def mid (f : X → ℂ) (p : X × X) : ℂ := f (midpoint midpointScale p.1 p.2)

theorem mid_preserving : MeasurePreserving (fun p : X × X =>
    midpoint midpointScale p.1 p.2) PΓ Γ := by
  have hsq : midpointScale^2 + midpointScale^2 = 1 := by simpa only [pow_two] using midpointScale_sq
  have he : gaussianMix (ι := ι) midpointScale midpointScale =
      (fun p => midpoint midpointScale p.1 p.2) := by
    funext p i
    unfold gaussianMix BKLMHermiteKernelMatrix.midpoint
    ring
  rw [← he]
  exact preserving_mix _ _ hsq

theorem mid_memLp {f : X → ℂ} (hf : MemLp f 2 Γ) : MemLp (mid f) 2 PΓ :=
  hf.comp_measurePreserving mid_preserving

theorem mid_energy {f : X → ℂ} (hf : MemLp f 2 Γ) :
    BKLMRectangleL2.energy PΓ (mid f) = ‖hf.toLp f‖^2 := by
  rw [norm_sq_toLp]
  unfold BKLMRectangleL2.energy mid
  let M := fun p : X × X => midpoint midpointScale p.1 p.2
  change (∫ p, ‖f (M p)‖^2 ∂PΓ) = _
  have hi : AEStronglyMeasurable (fun x => ‖f x‖^2) Γ :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).aestronglyMeasurable
  have hi' : AEStronglyMeasurable (fun x => ‖f x‖^2) ((Measure.prod (law ι) (law ι)).map M) := (mid_preserving (ι := ι)).map_eq.symm ▸ hi
  rw [← integral_map (mid_preserving (ι := ι)).measurable.aemeasurable hi', (mid_preserving (ι := ι)).map_eq]

theorem conj_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : MemLp f 2 μ) : MemLp (fun x => conj (f x)) 2 μ :=
  hf.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => by simp)

theorem box_distance {f g : X → ℂ} (hf : MemLp f 2 Γ) (hg : MemLp g 2 Γ)
    (hF : ‖hf.toLp f‖ ≤ 1) (hG : ‖hg.toLp g‖ ≤ 1) :
    |boxValue f - boxValue g| ≤ 4*‖hf.toLp f-hg.toLp g‖ := by
  let F := mid f
  let G := mid g
  let Fc : X × X → ℂ := fun p => conj (F p)
  let Gc : X × X → ℂ := fun p => conj (G p)
  have hv := BKLMRectangleContinuity.perturbation Γ Γ F G Fc Gc Fc Gc F G
    (mid_memLp hf) (mid_memLp hg) (conj_memLp (mid_memLp hf)) (conj_memLp (mid_memLp hg))
    (conj_memLp (mid_memLp hf)) (conj_memLp (mid_memLp hg)) (mid_memLp hf) (mid_memLp hg)
  let N := fun u : X × X → ℂ => Real.sqrt (BKLMRectangleL2.energy PΓ u)
  have hnorm : N F = ‖hf.toLp f‖ := by
    change Real.sqrt (BKLMRectangleL2.energy PΓ (mid f)) = _
    rw [mid_energy hf, Real.sqrt_sq (norm_nonneg _)]
  have hnormG : N G = ‖hg.toLp g‖ := by
    change Real.sqrt (BKLMRectangleL2.energy PΓ (mid g)) = _
    rw [mid_energy hg, Real.sqrt_sq (norm_nonneg _)]
  have hNormConj (u : X × X → ℂ) : N (fun p => conj (u p)) = N u := by
    unfold N BKLMRectangleL2.energy
    simp
  have hEq : (hf.sub hg).toLp (f-g) = hf.toLp f - hg.toLp g := (MemLp.toLp_sub hf hg).symm
  have he : N (F-G) = ‖hf.toLp f - hg.toLp g‖ := by
    change N (mid (f-g)) = _
    unfold N
    rw [mid_energy (hf.sub hg), Real.sqrt_sq (norm_nonneg _), hEq]
  have hConjD : Fc-Gc = fun p => conj ((F-G) p) := by
    funext p
    exact (map_sub _ _ _).symm
  change ‖_ - _‖ ≤ N (F-G)*N Fc*N Fc*N F + N G*N (Fc-Gc)*N Fc*N F +
    N G*N Gc*N (Fc-Gc)*N F + N G*N Gc*N Gc*N (F-G) at hv
  simp only [hConjD, hNormConj, show N Fc = N F from hNormConj F,
    show N Gc = N G from hNormConj G, hnorm, hnormG, he] at hv
  change |(BKLMRectangleContinuity.value Γ Γ F Fc Fc F).re -
      (BKLMRectangleContinuity.value Γ Γ G Gc Gc G).re| ≤ _
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (hv.trans ?_)
  calc
    _ ≤ ‖hf.toLp f-hg.toLp g‖*1*1*1 + 1*‖hf.toLp f-hg.toLp g‖*1*1 +
        1*1*‖hf.toLp f-hg.toLp g‖*1 + 1*1*1*‖hf.toLp f-hg.toLp g‖ := by gcongr
    _ = _ := by ring

theorem box_half (f : X → ℂ) :
    boxValue (fun x => (1/2 : ℂ) * f x) = boxValue f / 16 := by
  let F := mid f
  let c := fun p : X × X => conj (F p)
  let G := fun p : X × X => (1/2 : ℂ)*F p
  let d := fun p : X × X => conj (G p)
  let R := fun (A B : X × X → ℂ) (p : (X × X) × (X × X)) =>
    (A p.1*A p.2)*(B (p.1.1,p.2.2)*B (p.2.1,p.1.2))
  change (∫ p, R G d p ∂Measure.prod PΓ PΓ).re =
    (∫ p, R F c p ∂Measure.prod PΓ PΓ).re/16
  have he (p : (X × X) × (X × X)) : R G d p = (1/16 : ℂ)*R F c p := by
    simp only [R,G,d,c,map_mul,map_div₀,map_one,map_ofNat]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  simp [Complex.mul_re]
  ring

#print axioms mid_energy
#print axioms box_distance
#print axioms box_half
end BKLMBoxContinuityNorm
