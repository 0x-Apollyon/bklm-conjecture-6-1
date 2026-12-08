module

public import BKLMGaussianSmoothing
public import BKLMPhaseDecay

@[expose] public section


open MeasureTheory ProbabilityTheory
open Complex
open WithLp
open scoped RealInnerProductSpace

noncomputable section
namespace BKLMJointPhaseRefresh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def wave (L : StrongDual ℝ E) (x : E) : ℂ := Complex.exp ((L x : ℂ) * I)

@[simp] theorem norm_wave (L : StrongDual ℝ E) (x : E) : ‖wave L x‖ = 1 := by
  simp [wave, Complex.norm_exp]


def refresh (r v : ℝ) : E × E →L[ℝ] E :=
  r • ContinuousLinearMap.fst ℝ E E + v • ContinuousLinearMap.snd ℝ E E

@[simp] theorem refresh_apply (r v : ℝ) (p : E × E) :
    refresh r v p = r • p.1 + v • p.2 := rfl

@[simp] theorem wave_refresh (L : StrongDual ℝ E) (r v : ℝ) (p : E × E) :
    wave L (refresh r v p) = wave (r • L) p.1 * wave (v • L) p.2 := by
  simp only [wave, refresh_apply, map_add, map_smul, smul_apply,
    smul_eq_mul, Complex.ofReal_add, ← Complex.exp_add, add_mul]

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_wave (L : StrongDual ℝ E) : Measurable (wave L) := by
  unfold wave
  fun_prop

variable [FiniteDimensional ℝ E] [SecondCountableTopology E]

local notation "γ" => stdGaussian E
local notation "Pγ" => Measure.prod (stdGaussian E) (stdGaussian E)

/-- Independently refreshing a full Gaussian seed preserves the whole seed law. -/
theorem refresh_law (r v : ℝ) (hrv : r^2 + v^2 = 1) :
    (Pγ).map (refresh (E := E) r v) = γ := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_prod]
  simp only [charFunDual_stdGaussian, ← Complex.exp_add]
  have h₁ : (L.comp (refresh r v)).comp (ContinuousLinearMap.inl ℝ E E) = r • L := by
    ext w
    simp [map_smul]
  have h₂ : (L.comp (refresh r v)).comp (ContinuousLinearMap.inr ℝ E E) = v • L := by
    ext w
    simp [map_smul]
  rw [h₁,h₂,norm_smul,norm_smul]
  congr 1
  have hh : ((‖r‖ * ‖L‖)^2 / 2 + (‖v‖ * ‖L‖)^2 / 2 : ℝ) = ‖L‖^2 / 2 := by
    simp only [mul_pow, Real.norm_eq_abs, sq_abs]
    calc
      _ = (r^2+v^2)*(‖L‖^2 / 2) := by ring
      _ = _ := by rw [hrv,one_mul]
  exact_mod_cast (show (-((‖r‖ * ‖L‖)^2) / 2 + -((‖v‖ * ‖L‖)^2) / 2 : ℝ)
    = -‖L‖^2 / 2 by linarith)

/-- Condition on the original seed. The added independent full seed multiplies
the phase of every mixed observable by its exact Gaussian characteristic factor. -/
theorem integral_frozen_test (L : StrongDual ℝ E) (r v : ℝ) (F : E → ℂ) :
    (∫ p, F p.1 * wave L (refresh r v p) ∂Pγ) =
      (∫ x, F x * wave (r • L) x ∂γ) * Complex.exp (-‖v • L‖^2/2) := by
  have h : (fun p : E × E => F p.1 * wave L (refresh r v p)) =
      fun p : E × E => (F p.1 * wave (r • L) p.1) * wave (v • L) p.2 := by
    funext p
    rw [wave_refresh,mul_assoc]
  rw [h, integral_prod_mul (fun x => F x * wave (r • L) x) (wave (v • L))]
  change _ * charFunDual γ (v • L) = _
  rw [charFunDual_stdGaussian]

/-- Joint mixing bound, before taking any limit. The ambient Gaussian space is
the full independent-seed space, so the observable may read all roles simultaneously and
the dual probe may be the sum of the three role probes. -/
theorem mixed_test_bound (L : StrongDual ℝ E) (r v : ℝ) (hrv : r^2+v^2=1)
    (F : E → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C) :
    ‖∫ x, F x * wave L x ∂γ‖ ≤
      (∫ p, ‖F (refresh r v p) - F p.1‖ ∂Pγ) +
      C * Real.exp (-‖v • L‖^2/2) := by
  let P := Pγ
  have hw : Measurable (wave L) := measurable_wave L
  have hb : Measurable (fun x => F x * wave L x) := hF.mul hw
  have ha : (∫ x, F x * wave L x ∂γ) =
      ∫ p, F (refresh r v p) * wave L (refresh r v p) ∂P := by
    rw [← integral_map (refresh r v).measurable.aemeasurable hb.aestronglyMeasurable,
      refresh_law r v hrv]
  have hb₁ : Integrable (fun p => F (refresh r v p) * wave L (refresh r v p)) P := by
    apply (integrable_const C).mono' ((hb.comp (refresh r v).measurable).aestronglyMeasurable)
    exact ae_of_all _ (fun p => by simpa using hC (refresh r v p))
  have hb₂ : Integrable (fun p => F p.1 * wave L (refresh r v p)) P := by
    have hm : Measurable (fun p : E × E => F p.1 * wave L (refresh r v p)) :=
      (hF.comp measurable_fst).mul (hw.comp ((refresh (E := E) r v).measurable))
    apply (integrable_const C).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun p => by simpa using hC p.1)
  have hdiff : ‖(∫ p, F (refresh r v p) * wave L (refresh r v p) ∂P) -
      (∫ p, F p.1 * wave L (refresh r v p) ∂P)‖ ≤
      ∫ p, ‖F (refresh r v p) - F p.1‖ ∂P := by
    rw [← integral_sub hb₁ hb₂]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1
    funext p
    simp only [← sub_mul, norm_mul, norm_wave, mul_one]
  have hbound : ‖∫ x, F x * wave (r • L) x ∂γ‖ ≤ C := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have h₁ : Integrable (fun x => ‖F x * wave (r • L) x‖) γ := by
      apply (integrable_const C).mono' ((hF.mul (measurable_wave _)).norm.aestronglyMeasurable)
      exact ae_of_all _ (fun x => by simpa using hC x)
    have h₂ := integral_mono h₁ (integrable_const C) (fun x => by simpa using hC x)
    simpa using h₂
  rw [ha]
  let a := (∫ p, F (refresh r v p) * wave L (refresh r v p) ∂P)
  let b := (∫ p, F p.1 * wave L (refresh r v p) ∂P)
  have hnorm : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := calc
    _ = ‖(a-b)+b‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
  refine hnorm.trans (add_le_add hdiff ?_)
  dsimp only [b,P]
  rw [integral_frozen_test, norm_mul]
  have hc : (-‖v • L‖^2/2 : ℂ) = ((-‖v • L‖^2/2 : ℝ) : ℂ) := by push_cast; ring
  rw [hc,Complex.norm_exp_ofReal]
  exact mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)

/-- The original two independent seeds form one standard Gaussian on the
Hilbert product, without any hypothesis on nonsingularity of the role readout. -/
theorem two_seed_hilbert_law : (Pγ).map (WithLp.toLp 2) =
    stdGaussian (WithLp 2 (E × E)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod]
  simp only [charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have h : (‖t‖ : ℂ)^2 = (‖t.ofLp.1‖ : ℂ)^2 + (‖t.ofLp.2‖ : ℂ)^2 := by
    exact_mod_cast (show ‖t‖^2 = ‖t.ofLp.1‖^2 + ‖t.ofLp.2‖^2 from
      WithLp.prod_norm_sq_eq_of_L2 t)
  rw [h]
  ring

section Probe
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]

/-- One additive character on the three-role phase space, as a linear probe of
the original independent Gaussian seeds. The third role uses J⁻¹ = J². -/
def roleProbe (J : E ≃ₗᵢ[ℝ] E) (a b c : E) : StrongDual ℝ (WithLp 2 (E × E)) :=
  innerSL ℝ ((Real.sqrt 2)⁻¹ • WithLp.toLp 2 (a+b+c, a+J.symm b+J c))

theorem roleProbe_apply (J : E ≃ₗᵢ[ℝ] E) (a b c : E) (p : WithLp 2 (E × E)) :
    roleProbe J a b c p =
      ⟪a,(Real.sqrt 2)⁻¹ • (p.fst+p.snd)⟫ +
      ⟪b,(Real.sqrt 2)⁻¹ • (p.fst+J p.snd)⟫ +
      ⟪c,(Real.sqrt 2)⁻¹ • (p.fst+J.symm p.snd)⟫ := by
  simp only [roleProbe, innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right,
    WithLp.prod_inner_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, inner_add_left, inner_add_right,
    LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  simp only [show p.fst = p.ofLp.1 from rfl, show p.snd = p.ofLp.2 from rfl]
  ring

/-- Its squared dual norm is precisely the variance of the joint phase. -/
theorem roleProbe_norm_sq (J : E ≃ₗᵢ[ℝ] E) (a b c : E) :
    ‖roleProbe J a b c‖^2 =
      (‖a+b+c‖^2 + ‖a+J.symm b+J c‖^2) / 2 := by
  rw [roleProbe, innerSL_apply_norm, norm_smul, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  change (2 : ℝ)⁻¹ * (‖a+b+c‖^2 + ‖a+J.symm b+J c‖^2) = _
  ring

end Probe

section Limit
open Filter
open scoped Topology
variable {ι : Type*} {L₀ : Filter ι} {D : ι → Type*}
    [∀ i, NormedAddCommGroup (D i)] [∀ i, InnerProductSpace ℝ (D i)]
    [∀ i, MeasurableSpace (D i)] [∀ i, BorelSpace (D i)] [∀ i, FiniteDimensional ℝ (D i)]
    [∀ i, SecondCountableTopology (D i)]

/-- A test jointly stable under small Gaussian refresh is asymptotically
orthogonal to a divergent probe, even in varying dimensions. -/
theorem mixed_test_tendsto_zero (L : ∀ i, StrongDual ℝ (D i))
    (hdiv : Tendsto (fun i => ‖L i‖^2) L₀ atTop)
    (F : ∀ i, D i → ℂ) (hm : ∀ i, Measurable (F i))
    (C : ℝ) (hC : ∀ i x, ‖F i x‖ ≤ C)
    (hstable : ∀ r v : ι → ℝ, Tendsto v L₀ (𝓝 0) →
      (∀ᶠ i in L₀, (r i)^2+(v i)^2=1) →
      Tendsto (fun i => ∫ p : D i × D i, ‖F i (refresh (r i) (v i) p) - F i p.1‖
        ∂((stdGaussian (D i)).prod (stdGaussian (D i)))) L₀ (𝓝 0)) :
    Tendsto (fun i => ∫ x, F i x * wave (L i) x ∂(stdGaussian (D i))) L₀ (𝓝 0) := by
  obtain ⟨η, hη, hpos, hdec⟩ :=
    BKLMPhaseDecay.finite_refresh (J := Unit) (L := L₀) (fun _ i => ‖L i‖^2) (fun _ => hdiv)
  let v := fun i => Real.sqrt (η i)
  let r := fun i => Real.sqrt (1 - η i)
  have hv : Tendsto v L₀ (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ η) L₀ (𝓝 0)
    simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hη)
  have hrv : ∀ᶠ i in L₀, (r i)^2 + (v i)^2 = 1 := by
    filter_upwards [hpos] with i hi
    dsimp [r,v]
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hi.1.le]
    ring
  have hD : Tendsto (fun i => Real.exp (-‖v i • L i‖ ^ 2 / 2)) L₀ (𝓝 0) := by
    refine (hdec ()).congr' ?_
    filter_upwards [hpos] with i hi
    dsimp [v]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hi.1.le]
  have hbound := (hstable r v hv hrv).add (tendsto_const_nhds.mul hD (f := fun _ => C))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (hrv.mono fun i hi => mixed_test_bound (L i) (r i) (v i) hi (F i) (hm i) C (hC i))
    (by simpa using hbound)

end Limit

#print axioms refresh_law
#print axioms integral_frozen_test
#print axioms mixed_test_bound
#print axioms two_seed_hilbert_law
#print axioms roleProbe_apply
#print axioms roleProbe_norm_sq
#print axioms mixed_test_tendsto_zero
end BKLMJointPhaseRefresh
