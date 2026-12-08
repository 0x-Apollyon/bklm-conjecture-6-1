module

public import BKLMVariationalApprox
public import BKLMWeakTruncation
public import BKLMHilbertSeedResidualWitness

@[expose] public section


open MeasureTheory Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace BKLMClippedLoss

def cut (R : ℝ) (x y : EReal) : ℂ :=
  ⟨BKLMWeakTruncation.clip R x, BKLMWeakTruncation.clip R y⟩

def cutAt (R : ℝ) (z : ℂ) : ℂ := cut R (z.re : EReal) (z.im : EReal)

theorem continuous_cut {R : ℝ} (hR : 0 ≤ R) :
    Continuous (fun xy : EReal × EReal => cut R xy.1 xy.2) := by
  rw [show (fun xy : EReal × EReal => cut R xy.1 xy.2) =
    fun xy => (BKLMWeakTruncation.clip R xy.1 : ℂ) +
      (BKLMWeakTruncation.clip R xy.2 : ℂ) * Complex.I by
        funext xy
        apply Complex.ext <;> simp [cut,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]]
  have h := Complex.continuous_ofReal.comp (BKLMWeakTruncation.continuous_clip hR)
  exact (h.comp continuous_fst).add ((h.comp continuous_snd).mul continuous_const)

theorem norm_cutAt_le {R : ℝ} (hR : 0 ≤ R) (z : ℂ) : ‖cutAt R z‖ ≤ ‖z‖ := by
  have hr := BKLMWeakTruncation.norm_clip_coe_le R z.re hR
  have hi := BKLMWeakTruncation.norm_clip_coe_le R z.im hR
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hr hi
  have hs (x y : ℝ) (h : |x| ≤ |y|) : x ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs x,← sq_abs y]
    gcongr
  have h : ‖cutAt R z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,cutAt,cut]
    linarith [hs _ _ hr, hs _ _ hi]
  nlinarith [norm_nonneg (cutAt R z), norm_nonneg z]

theorem norm_cutAt_error {R : ℝ} (hR : 0 < R) (z : ℂ) :
    ‖z - cutAt R z‖ ≤ ‖z‖ ^ 2 / R := by
  calc
    _ ≤ |(z - cutAt R z).re| + |(z - cutAt R z).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ z.re ^ 2 / R + z.im ^ 2 / R := by
      simp only [Complex.sub_re,Complex.sub_im,cutAt,cut,← Real.norm_eq_abs]
      exact add_le_add (BKLMWeakTruncation.clip_error_le_square hR _)
        (BKLMWeakTruncation.clip_error_le_square hR _)
    _ = _ := by rw [Complex.sq_norm, Complex.normSq_apply, ← add_div]; ring

section Probability
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem bounded_integrable {h : X → ℝ} (hm : Measurable h) {c : ℝ}
    (hb : ∀ x, |h x| ≤ c) : Integrable h μ :=
  Integrable.of_bound hm.aestronglyMeasurable c (Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hb x)

theorem perturb {f a w : X → ℝ} (hf : Measurable f) (ha : Measurable a)
    (hw : Measurable w) (hf' : ∀ x, f x ∈ Set.Icc 0 1) (ha' : ∀ x, a x ∈ Set.Icc 0 1)
    (hw2 : Integrable (fun x => w x ^ 2) μ)
    (hw2' : (∫ x, w x ^ 2 ∂μ) ≤ 1) {b : ℝ} (hb : 0 < b)
    (hscore : b / 2 ≤ ∫ x, (f x - a x) * w x ∂μ) :
    (∫ x, (f x - BKLMVariationalApprox.clip01 (a x + (b / 2) * w x)) ^ 2 ∂μ) ≤
      (∫ x, (f x - a x) ^ 2 ∂μ) - b ^ 2 / 4 := by
  have hres {x : X} : |f x - a x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hf' x).1,(ha' x).2],by linarith [(hf' x).2,(ha' x).1]⟩
  have hL : Integrable (fun x => (f x - a x) ^ 2) μ :=
    bounded_integrable (c := 1) ((hf.sub ha).pow_const _) fun x => by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs (f x - a x)]
      nlinarith [hres (x := x), abs_nonneg (f x - a x)]
  have hw1 : Integrable w μ :=
    ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).2 (by
      simpa only [Real.norm_eq_abs,sq_abs] using hw2)).integrable (by norm_num)
  have hC : Integrable (fun x => (f x - a x) * w x) μ :=
    hw1.norm.mono' ((hf.sub ha).mul hw).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs (f x-a x)]
        exact mul_le_of_le_one_left (norm_nonneg _) hres)
  let t : ℝ := b / 2
  let k : X → ℝ := fun x => BKLMVariationalApprox.clip01 (a x + t * w x)
  have hkm : Measurable k := BKLMVariationalApprox.lipschitz_clip01.continuous.measurable.comp
    (ha.add (measurable_const.mul hw))
  have hK : Integrable (fun x => (f x-k x)^2) μ :=
    bounded_integrable (c := 1) ((hf.sub hkm).pow_const _) fun x => by
      have h := BKLMVariationalApprox.clip01_mem (a x + t * w x)
      change k x ∈ Set.Icc 0 1 at h
      have hr : |f x-k x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hf' x).1,h.2],by linarith [(hf' x).2,h.1]⟩
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs (f x - k x)]
      nlinarith [abs_nonneg (f x - k x)]
  let q : X → ℝ := fun x => (f x-a x)^2 - (2*t)*((f x-a x)*w x) + t^2*(w x)^2
  have hq : Integrable q μ := (hL.sub (hC.const_mul _)).add (hw2.const_mul _)
  calc
    _ ≤ ∫ x, q x ∂μ := integral_mono_ae hK hq (Filter.Eventually.of_forall fun x => by
      have h := BKLMVariationalApprox.clip01_loss_le (hf' x).1 (hf' x).2
        (x := a x + t * w x)
      change (f x-k x)^2 ≤ q x
      convert h using 1; dsimp [q]; ring)
    _ = (∫ x, (f x-a x)^2 ∂μ) - (2*t)*(∫ x, (f x-a x)*w x ∂μ) +
          t^2*(∫ x, (w x)^2 ∂μ) := by
      have h1 := integral_add (hL.sub (hC.const_mul (2*t))) (hw2.const_mul (t^2))
      have h2 := integral_sub hL (hC.const_mul (2*t))
      simp only [Pi.sub_apply] at h1 h2
      rw [show (∫ x, q x ∂μ) = _ from h1, h2, integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      have ht : 0 ≤ 2*t := by dsimp [t]; positivity
      have h := mul_le_mul_of_nonneg_left hscore ht
      have h' := mul_le_mul_of_nonneg_left hw2' (sq_nonneg t)
      dsimp [t] at h h' ⊢
      nlinarith
/-- Compose the unit phase with the clipped coefficients, not the other way round. -/
def read (R : ℝ) (v : ℂ) (x y : EReal) : ℝ := (v * conj (cut R x y)).re

theorem continuous_read {R : ℝ} (hR : 0 ≤ R) :
    Continuous (fun z : ℂ × (EReal × EReal) => read R z.1 z.2.1 z.2.2) :=
  Complex.continuous_re.comp (continuous_fst.mul
    (Complex.continuous_conj.comp ((continuous_cut hR).comp continuous_snd)))

set_option maxHeartbeats 400000 in
theorem clipped_alignment {f a : X → ℝ} (hf : Measurable f) (ha : Measurable a)
    (hf' : ∀ x, f x ∈ Set.Icc 0 1) (ha' : ∀ x, a x ∈ Set.Icc 0 1)
    (v p : X → ℂ) (hv : Measurable v) (hp : Measurable p)
    (hv' : ∀ x, ‖v x‖ = 1) (hp' : Integrable (fun x => ‖p x‖ ^ 2) μ)
    (hp2 : (∫ x, ‖p x‖ ^ 2 ∂μ) ≤ 1) {b R : ℝ} (_hb : 0 < b) (hR : 0 < R)
    (hRb : 1 / R ≤ b / 2)
    (hcorr : b ≤ ∫ x, (f x-a x) * (v x * conj (p x)).re ∂μ) :
    let w := fun x => read R (v x) ((p x).re : EReal) ((p x).im : EReal)
    Measurable w ∧ Integrable (fun x => w x ^ 2) μ ∧
      (∫ x, w x ^ 2 ∂μ) ≤ 1 ∧ b/2 ≤ ∫ x, (f x-a x)*w x ∂μ := by
  classical
  change Measurable (fun x => read R (v x) ((p x).re : EReal) ((p x).im : EReal)) ∧ _
  let w := fun x => read R (v x) ((p x).re : EReal) ((p x).im : EReal)
  let z := fun x => (v x * conj (p x)).re
  have hpr : Measurable (fun x => ((p x).re : EReal)) :=
    (continuous_coe_real_ereal.comp Complex.continuous_re).measurable.comp hp
  have hpi : Measurable (fun x => ((p x).im : EReal)) :=
    (continuous_coe_real_ereal.comp Complex.continuous_im).measurable.comp hp
  have hwm : Measurable w := by
    exact (continuous_read hR.le).measurable.comp (hv.prodMk (hpr.prodMk hpi))
  have hzm : Measurable z := Complex.continuous_re.measurable.comp
    (hv.mul (Complex.continuous_conj.measurable.comp hp))
  have hp1 : Integrable p μ :=
    ((memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).2 hp').integrable (by norm_num)
  have hw (x : X) : |w x| ≤ ‖p x‖ := calc
    _ ≤ ‖v x * conj (cutAt R (p x))‖ := Complex.abs_re_le_norm _
    _ = ‖cutAt R (p x)‖ := by rw [norm_mul,hv',one_mul,Complex.norm_conj]
    _ ≤ _ := norm_cutAt_le hR.le _
  have hz (x : X) : |z x| ≤ ‖p x‖ := calc
    _ ≤ ‖v x * conj (p x)‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [norm_mul,hv',one_mul,Complex.norm_conj]
  have hwSq (x : X) : w x ^ 2 ≤ ‖p x‖ ^ 2 := by
    rw [← sq_abs (w x)]
    gcongr
    exact hw x
  have hw2 : Integrable (fun x => w x ^ 2) μ :=
    hp'.mono' (hwm.pow_const _).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (w x))] using hwSq x)
  refine ⟨hwm, hw2, (integral_mono_ae hw2 hp' (Filter.Eventually.of_forall hwSq)).trans hp2, ?_⟩
  have hres (x : X) : |f x-a x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hf' x).1,(ha' x).2],by linarith [(hf' x).2,(ha' x).1]⟩
  have hint (u : X → ℝ) (hum : Measurable u) (hu : ∀ x, |u x| ≤ ‖p x‖) :
      Integrable (fun x => (f x-a x)*u x) μ := hp1.norm.mono'
        ((hf.sub ha).mul hum).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs,abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hres x)).trans (hu x))
  have he (x : X) : |z x-w x| ≤ ‖p x‖ ^ 2 / R := by
    change |(v x * conj (p x)).re-(v x * conj (cutAt R (p x))).re| ≤ _
    rw [← Complex.sub_re,← mul_sub,← map_sub]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,hv',one_mul,Complex.norm_conj]
    exact norm_cutAt_error hR _
  have hdiff := integral_mono_ae ((hint z hzm hz).sub (hint w hwm hw))
    (hp'.div_const R) (Filter.Eventually.of_forall fun x => show
      (f x-a x)*z x-(f x-a x)*w x ≤ ‖p x‖ ^ 2 / R by
      rw [← mul_sub]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hres x)).trans (he x))
  simp only [Pi.sub_apply] at hdiff
  rw [integral_sub (hint z hzm hz) (hint w hwm hw), integral_div] at hdiff
  have h := (div_le_div_of_nonneg_right hp2 hR.le).trans hRb
  change b ≤ ∫ x, (f x-a x)*z x ∂μ at hcorr
  change b / 2 ≤ ∫ x, (f x-a x)*w x ∂μ
  linarith
end Probability

#print axioms continuous_cut
#print axioms norm_cutAt_le
#print axioms norm_cutAt_error
#print axioms perturb
#print axioms continuous_read
#print axioms clipped_alignment
end BKLMClippedLoss
