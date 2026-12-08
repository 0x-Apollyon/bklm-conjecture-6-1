module

public import BKLMHermiteComplete
public import BKLMJointPhaseRefresh
public import BKLMGaussianPath

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate BigOperators ENNReal NNReal

noncomputable section
namespace BKLMFiniteTestStability

open BKLMHermiteTensor BKLMHermiteCorrelation BKLMHermiteComplete BKLMJointPhaseRefresh

variable {ι : Type*} [Fintype ι]

local notation "γ" => law ι
local notation "Pγ" => Measure.prod (law ι) (law ι)

def shift (r v : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
  fun i => r * p.1 i + v * p.2 i

/-- Transport the full Gaussian refresh to the coordinate product used for the
Hermite expansion. -/
theorem shift_preserving (r v : ℝ) (hrv : r^2+v^2=1) :
    MeasurePreserving (shift (ι := ι) r v) Pγ γ := by
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.toLp 2 _
  have he : (γ).map e = stdGaussian (EuclideanSpace ℝ ι) := map_pi_eq_stdGaussian
  have hshift : Measurable (shift (ι := ι) r v) := by unfold shift; fun_prop
  refine ⟨hshift, e.map_measurableEquiv_injective ?_⟩
  have hcomp : e ∘ shift r v = (refresh r v) ∘ Prod.map e e := by
    funext p
    ext i
    rfl
  rw [Measure.map_map e.measurable hshift, hcomp,
    ← Measure.map_map (refresh r v).measurable (e.measurable.prodMap e.measurable),
    ← Measure.map_prod_map _ _ e.measurable e.measurable, he]
  exact refresh_law r v hrv

theorem continuous_series (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) :
    Continuous (series t c) := by
  unfold series
  apply continuous_finsetSum
  intro a _
  exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_mode a))

theorem memLp_series (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) :
    MemLp (series t c) 2 γ := by
  unfold series
  exact memLp_finsetSum t (fun a _ => (memLp_mode a).ofReal.const_mul (c a))

def mass (c : (ι → ℕ) → ℂ) (a : ι → ℕ) : ℝ :=
  Complex.normSq (c a) * ∏ i, ((a i).factorial : ℝ)

theorem mass_nonneg (c : (ι → ℕ) → ℂ) (a : ι → ℕ) : 0 ≤ mass c a := by
  exact mul_nonneg (Complex.normSq_nonneg _) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))

theorem correlation_re (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) (r v : ℝ)
    (hrv : r^2+v^2=1) :
    (∫ x, series t c x *
      conj (∫ y, series t c (shift r v (x,y)) ∂γ) ∂γ).re =
      ∑ a ∈ t, r^degree a * mass c a := by
  have hh := correlation t c r v hrv
  have hc : (∑ a ∈ t, (r : ℂ)^degree a * (Complex.normSq (c a) : ℂ) *
      (∏ i, ((a i).factorial : ℂ))) =
      ((∑ a ∈ t, r^degree a * mass c a : ℝ) : ℂ) := by
    push_cast
    simp [mass,mul_assoc]
  rw [hc] at hh
  exact (congrArg Complex.re hh).trans (Complex.ofReal_re _)

theorem energy_mass (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) :
    (∫ x, ‖series t c x‖^2 ∂γ) = ∑ a ∈ t, mass c a := by
  have h := correlation_re t c 1 0 (by norm_num)
  have hh (x y : ι → ℝ) : shift 1 0 (x,y) = x := by
    funext i
    simp [shift]
  simp_rw [hh, integral_const] at h
  simp only [probReal_univ, one_smul, one_pow, one_mul] at h
  rw [← h]
  have hi : Integrable (fun x => series t c x * conj (series t c x)) γ := by
    have hu := memLp_series t c
    exact hu.integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hu)
  have hr : (∫ x, (series t c x * conj (series t c x)).re ∂γ) =
      (∫ x, series t c x * conj (series t c x) ∂γ).re := integral_re hi
  rw [← hr]
  simp only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Exact mean squared change of a finite Gaussian Hermite expansion under an
actual small-noise refresh. -/
theorem series_refresh_sq (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) (r v : ℝ)
    (hrv : r^2+v^2=1) :
    (∫ p, ‖series t c (shift r v p) - series t c p.1‖^2 ∂Pγ) =
    2 * ((∫ x, ‖series t c x‖^2 ∂γ) - ∑ a ∈ t, r^degree a * mass c a) := by
  let F := series t c
  let U := fun p : (ι → ℝ) × (ι → ℝ) => F p.1
  let V := fun p : (ι → ℝ) × (ι → ℝ) => F (shift r v p)
  let P := Pγ
  have hf := continuous_series t c
  have hu2 : MemLp U 2 P := (memLp_series t c).comp_measurePreserving measurePreserving_fst
  have hv2 : MemLp V 2 P := (memLp_series t c).comp_measurePreserving (shift_preserving r v hrv)
  have hu := (memLp_two_iff_integrable_sq_norm hu2.aestronglyMeasurable).mp hu2
  have hv := (memLp_two_iff_integrable_sq_norm hv2.aestronglyMeasurable).mp hv2
  have huv : Integrable (fun p => U p * conj (V p)) P :=
    hu2.integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hv2)
  have huv' : Integrable (fun p => (U p * conj (V p)).re) P := huv.re
  have hmeas : StronglyMeasurable (fun x => ‖F x‖^2) := by
    have hm : Continuous (fun x => ‖F x‖^2) := hf.norm.pow 2
    exact hm.measurable.stronglyMeasurable
  have hU : (∫ p, ‖U p‖^2 ∂P) = ∫ x, ‖F x‖^2 ∂γ := by
    dsimp [U,P]
    rw [← integral_map measurable_fst.aemeasurable hmeas.aestronglyMeasurable]
    simp
  have hV : (∫ p, ‖V p‖^2 ∂P) = ∫ x, ‖F x‖^2 ∂γ := by
    dsimp [V,P]
    have hp := shift_preserving (ι := ι) r v hrv
    rw [← integral_map hp.measurable.aemeasurable hmeas.aestronglyMeasurable, hp.map_eq]
  have hUV : (∫ p, U p * conj (V p) ∂P).re = ∑ a ∈ t, r^degree a * mass c a := by
    rw [integral_prod _ huv]
    simp only [U,V, integral_const_mul, integral_conj]
    exact correlation_re _ _ _ _ hrv
  have req (p : (ι → ℝ) × (ι → ℝ)) :
      ‖V p - U p‖^2 = ‖U p‖^2 + ‖V p‖^2 - 2*(U p*conj (V p)).re := by
    rw [norm_sub_rev, Complex.sq_norm, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  change (∫ p, ‖V p - U p‖^2 ∂P) = _
  simp_rw [req]
  have he := integral_sub (hu.add hv) (huv'.const_mul 2)
  simp only [Pi.add_apply] at he
  have hre : (∫ p, (U p * conj (V p)).re ∂P) = (∫ p, U p * conj (V p) ∂P).re :=
    integral_re huv
  rw [he, integral_add hu hv, integral_const_mul, hU,hV,hre,hUV]
  ring

theorem one_sub_pow_le {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    1-r^n ≤ (n : ℝ)*(1-r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : r^n * (1-r) ≤ 1-r :=
      mul_le_of_le_one_left (sub_nonneg.mpr hr') (pow_le_one₀ hr hr')
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,ht]

/-- Stability constant independent of dimension and number of modes, bounded
only by the degree and the marginal squared L² mass. -/
theorem finite_degree_sq_bound (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ)
    (D : ℕ) (hd : ∀ a ∈ t, degree a ≤ D) (r v : ℝ)
    (hr : 0 ≤ r) (hrv : r^2+v^2=1) :
    (∫ p, ‖series t c (shift r v p) - series t c p.1‖^2 ∂Pγ) ≤
    (2*(D : ℝ)*(1-r)) * (∫ x, ‖series t c x‖^2 ∂γ) := by
  have hr' : r ≤ 1 := by nlinarith
  rw [series_refresh_sq _ _ _ _ hrv, energy_mass, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hpow := (one_sub_pow_le hr hr' (degree a)).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hd a ha : ((degree a : ℕ) : ℝ) ≤ (D : ℝ)) (sub_nonneg.mpr hr'))
  have hm := mul_le_mul_of_nonneg_right hpow (mass_nonneg c a)
  linarith

/-- The actual mean absolute refresh error is at most a fixed constant times
the noise amplitude. -/
theorem finite_degree_L1_bound (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) (D : ℕ)
    (hd : ∀ a ∈ t, degree a ≤ D) (M : ℝ) (hM : 0 ≤ M)
    (henergy : (∫ x, ‖series t c x‖^2 ∂γ) ≤ M) (r v : ℝ)
    (hr : 0 ≤ r) (hrv : r^2+v^2=1) :
    (∫ p, ‖series t c (shift r v p) - series t c p.1‖ ∂Pγ) ≤
      Real.sqrt (2*(D : ℝ)*M) * |v| := by
  let err := fun p : (ι → ℝ) × (ι → ℝ) => ‖series t c (shift r v p) - series t c p.1‖
  have hV := (memLp_series t c).comp_measurePreserving (shift_preserving r v hrv)
  have hU : MemLp (fun p : (ι → ℝ) × (ι → ℝ) => series t c p.1) 2 Pγ :=
    (memLp_series t c).comp_measurePreserving measurePreserving_fst
  have herr : MemLp err 2 Pγ := (hV.sub hU).norm
  have err_nonneg : 0 ≤ ∫ p, err p ∂Pγ :=
    integral_nonneg (fun _ => norm_nonneg _)
  have hs := BKLMGaussianPath.sq_norm_integral_le (herr.integrable (by norm_num))
    ((memLp_two_iff_integrable_sq_norm herr.aestronglyMeasurable).mp herr)
    (by simp : 0 < (Pγ).real Set.univ)
  have hsq : (∫ p, err p ∂Pγ)^2 ≤ ∫ p, err p^2 ∂Pγ := by
    simpa only [Real.norm_of_nonneg err_nonneg, probReal_univ, one_mul, Real.norm_eq_abs,
      sq_abs] using hs
  have hR : r ≤ 1 := by nlinarith
  have hR' : 1-r ≤ v^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) hr]
  have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have hb : (∫ p, err p^2 ∂Pγ) ≤ 2*(D : ℝ)*M*v^2 := calc
    _ ≤ 2*(D : ℝ)*(1-r)*(∫ x, ‖series t c x‖^2 ∂γ) :=
      finite_degree_sq_bound t c D hd r v hr hrv
    _ ≤ 2*(D : ℝ)*(1-r)*M := mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = (2*(D : ℝ)*M)*(1-r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR' (by positivity)
  apply (sq_le_sq₀ err_nonneg (by positivity)).mp
  have hh : (Real.sqrt (2*(D : ℝ)*M) * |v|)^2 = 2*(D : ℝ)*M*v^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  rw [hh]
  exact hsq.trans hb

section RoleTransfer

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [MeasurableSpace S] [BorelSpace S] [FiniteDimensional ℝ S]

local notation "γS" => stdGaussian S
local notation "PγS" => Measure.prod (stdGaussian S) (stdGaussian S)

/-- Refreshing all seeds commutes with a linear role readout. Its contribution
to a joint Lipschitz test therefore uses the ordinary marginal stability bound,
without replacing the three-role coupling by independent roles. -/
theorem role_L1_bound (R : S →L[ℝ] (ι → ℝ)) (hR : MeasurePreserving R γS γ)
    (t : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) (D : ℕ)
    (hd : ∀ a ∈ t, degree a ≤ D) (M : ℝ) (hM : 0 ≤ M)
    (henergy : (∫ x, ‖series t c x‖^2 ∂γ) ≤ M) (r v : ℝ)
    (hr : 0 ≤ r) (hrv : r^2+v^2=1) :
    (∫ p, ‖series t c (R (refresh r v p)) - series t c (R p.1)‖ ∂PγS) ≤
      Real.sqrt (2*(D : ℝ)*M) * |v| := by
  have hm := Measure.map_prod_map γS γS hR.measurable hR.measurable
  rw [hR.map_eq] at hm
  let G : (ι → ℝ) × (ι → ℝ) → ℝ :=
    fun p => ‖series t c (shift r v p) - series t c p.1‖
  have hg : Measurable G := by
    have hC : Continuous (shift (ι := ι) r v) := by unfold shift; fun_prop
    exact (((continuous_series t c).comp hC).sub ((continuous_series t c).comp
      continuous_fst)).norm.measurable
  have he (p : S × S) : G (Prod.map R R p) =
      ‖series t c (R (refresh r v p)) - series t c (R p.1)‖ := by
    have hcomm : shift r v (Prod.map R R p) = R (refresh r v p) := by
      rw [refresh_apply, R.map_add, R.map_smul, R.map_smul]
      rfl
    dsimp only [G]
    rw [hcomm]
    rfl
  simp_rw [← he]
  rw [← integral_map (hR.measurable.prodMap hR.measurable).aemeasurable hg.aestronglyMeasurable,
    ← hm]
  exact finite_degree_L1_bound t c D hd M hM henergy r v hr hrv

/-- One bound for a finite list of coordinates spread over any roles, tested
by one Lipschitz observable of that whole list. -/
theorem joint_L1_bound {A : Type*} [Fintype A]
    (R : A → S →L[ℝ] (ι → ℝ)) (hR : ∀ j, MeasurePreserving (R j) γS γ)
    (t : A → Finset (ι → ℕ)) (c : A → (ι → ℕ) → ℂ) (D : ℕ)
    (hd : ∀ j a, a ∈ t j → degree a ≤ D) (M : ℝ) (hM : 0 ≤ M)
    (henergy : ∀ j, (∫ x, ‖series (t j) (c j) x‖^2 ∂γ) ≤ M)
    (Φ : (A → ℂ) → ℂ) (K : ℝ≥0) (hΦ : LipschitzWith K Φ)
    (r v : ℝ) (hr : 0 ≤ r) (hrv : r^2+v^2=1) :
    (∫ p, ‖Φ (fun j => series (t j) (c j) (R j (refresh r v p))) -
        Φ (fun j => series (t j) (c j) (R j p.1))‖ ∂PγS) ≤
      (K : ℝ) * (Fintype.card A : ℝ) * Real.sqrt (2*(D : ℝ)*M) * |v| := by
  classical
  let f := fun (j : A) (x : S) => series (t j) (c j) (R j x)
  let G := fun x : S => Φ (fun j => f j x)
  let δ := fun (j : A) (p : S × S) => ‖f j (refresh r v p) - f j p.1‖
  let z := fun p : S × S => ‖G (refresh r v p) - G p.1‖
  have hbound (p : S × S) : z p ≤ (K : ℝ) * ∑ j, δ j p := by
    have hnorm : ‖(fun j => f j (refresh r v p)) - (fun j => f j p.1)‖ ≤ ∑ j, δ j p :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j =>
        Finset.single_le_sum (f := fun j => δ j p) (fun i _ => norm_nonneg _) (Finset.mem_univ j))
    exact (hΦ.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)
  have hδ (j : A) : Integrable (δ j) PγS := by
    let C := fun p : S × S => Prod.map (R j) (R j) p
    have hpres : MeasurePreserving C PγS Pγ := by
      refine ⟨(hR j).measurable.prodMap (hR j).measurable, ?_⟩
      symm
      simpa only [(hR j).map_eq] using
        Measure.map_prod_map γS γS (hR j).measurable (hR j).measurable
    let err := fun p : (ι → ℝ) × (ι → ℝ) =>
      ‖series (t j) (c j) (shift r v p) - series (t j) (c j) p.1‖
    have hcoord : MemLp err 2 Pγ := by
      have hV := (memLp_series (t j) (c j)).comp_measurePreserving (shift_preserving r v hrv)
      have hU : MemLp (fun p : (ι → ℝ) × (ι → ℝ) => series (t j) (c j) p.1) 2 Pγ :=
        (memLp_series (t j) (c j)).comp_measurePreserving measurePreserving_fst
      exact (hV.sub hU).norm
    have he : err ∘ C = δ j := by
      funext p
      have hcomm : shift r v (C p) = R j (refresh r v p) := by
        rw [refresh_apply, (R j).map_add, (R j).map_smul, (R j).map_smul]
        rfl
      change ‖series (t j) (c j) (shift r v (C p)) - _‖ = _
      rw [hcomm]
      rfl
    rw [← he]
    exact (hcoord.comp_measurePreserving hpres).integrable (by norm_num)
  have hsum : Integrable (fun p => (K : ℝ) * ∑ j, δ j p) PγS :=
    (integrable_finsetSum _ (fun j _ => hδ j)).const_mul _
  have hG : Continuous G := by
    apply hΦ.continuous.comp
    exact continuous_pi (fun j => (continuous_series _ _).comp (R j).continuous)
  have hz : Integrable z PγS := by
    have hm : Continuous z := ((hG.comp (refresh r v).continuous).sub
      (hG.comp continuous_fst)).norm
    exact hsum.mono' hm.aestronglyMeasurable (ae_of_all _ (fun p => by
      rw [Real.norm_of_nonneg (show 0 ≤ z p from norm_nonneg _)]
      exact hbound p))
  have hmain := integral_mono hz hsum hbound
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hδ j)] at hmain
  have hcoord (j : A) : (∫ p, δ j p ∂PγS) ≤ Real.sqrt (2*(D : ℝ)*M) * |v| :=
    role_L1_bound (R j) (hR j) (t j) (c j) D (hd j) M hM (henergy j) r v hr hrv
  change (∫ p, z p ∂PγS) ≤ _
  calc
    _ ≤ _ := hmain
    _ ≤ (K : ℝ) * ∑ j : A, (Real.sqrt (2*(D : ℝ)*M) * |v|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hcoord j)) K.coe_nonneg
    _ = _ := by simp [mul_assoc]

end RoleTransfer

#print axioms finite_degree_L1_bound
#print axioms role_L1_bound
#print axioms joint_L1_bound
#print axioms shift_preserving
#print axioms series_refresh_sq
#print axioms finite_degree_sq_bound
end BKLMFiniteTestStability
