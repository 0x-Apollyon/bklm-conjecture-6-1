module

public import BKLMHermiteDegreeSpan
public import BKLMFiniteTestStability

@[expose] public section


open MeasureTheory ProbabilityTheory WithLp Filter
open scoped Topology NNReal ComplexConjugate

noncomputable section
namespace BKLMRolePolynomialPhase

open BKLMJointPhaseRefresh BKLMFiniteTestStability BKLMHermiteDegreeSpan
open BKLMHermiteCorrelation

section Readout
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rolePlain (Q : E ≃ₗᵢ[ℝ] E) : (E × E) →L[ℝ] E :=
  (Real.sqrt 2)⁻¹ • (ContinuousLinearMap.fst ℝ E E +
      Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E E))

/-- Two seed linear readout. Taking Q = 1, J, or J⁻¹ gives the three canonical roles. -/
def roleMap (Q : E ≃ₗᵢ[ℝ] E) : WithLp 2 (E × E) →L[ℝ] E :=
  (rolePlain Q).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap

@[simp] theorem roleMap_apply (Q : E ≃ₗᵢ[ℝ] E) (p : WithLp 2 (E × E)) :
    roleMap Q p = (Real.sqrt 2)⁻¹ • (p.fst + Q p.snd) := rfl

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]

/-- Each role readout has the exact standard real Gaussian marginal. This is
used after refreshing the whole Hilbert seed, not to assert independence of roles. -/
theorem role_map_law (Q : E ≃ₗᵢ[ℝ] E) :
    (stdGaussian (WithLp 2 (E × E))).map (roleMap Q) = stdGaussian E := by
  rw [← two_seed_hilbert_law]
  let e := MeasurableEquiv.toLp 2 (E × E)
  have he : Measurable (WithLp.toLp 2 : (E × E) → WithLp 2 (E × E)) := e.measurable
  rw [Measure.map_map (roleMap Q).measurable he]
  change ((stdGaussian E).prod (stdGaussian E)).map (rolePlain Q) = _
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_prod]
  simp only [charFunDual_stdGaussian, ← Complex.exp_add]
  let s : ℝ := (Real.sqrt 2)⁻¹
  have h₁ : (L.comp (rolePlain Q)).comp (ContinuousLinearMap.inl ℝ E E) = s • L := by
    ext w
    simp [rolePlain, s]
  have h₂ : (L.comp (rolePlain Q)).comp (ContinuousLinearMap.inr ℝ E E) =
      (s • L).comp Q.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext w
    simp [rolePlain, s]
  rw [h₁,h₂,ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,norm_smul]
  congr 1
  have hs : ‖s‖^2 = 1/2 := by
    simp only [s, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  exact_mod_cast (show (-((‖s‖ * ‖L‖)^2) / 2 + -((‖s‖ * ‖L‖)^2) / 2 : ℝ)
    = -‖L‖^2 / 2 by rw [mul_pow, hs]; ring)

end Readout

abbrev Euc (ι : Type*) := EuclideanSpace ℝ ι

def coordReadout {ι : Type*} [Fintype ι] (Q : Euc ι ≃ₗᵢ[ℝ] Euc ι) :
    WithLp 2 (Euc ι × Euc ι) →L[ℝ] (ι → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toContinuousLinearMap.comp (roleMap Q)

theorem coordReadout_preserving {ι : Type*} [Fintype ι] (Q : Euc ι ≃ₗᵢ[ℝ] Euc ι) :
    MeasurePreserving (coordReadout Q) (stdGaussian (WithLp 2 (Euc ι × Euc ι)))
      (BKLMHermiteTensor.law ι) := by
  refine ⟨(coordReadout Q).measurable, ?_⟩
  rw [show (⇑(coordReadout Q)) =
      (MeasurableEquiv.toLp 2 (ι → ℝ)).symm ∘ (roleMap Q) from rfl,
    ← Measure.map_map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable
      (roleMap Q).measurable, role_map_law, ← map_pi_eq_stdGaussian]
  exact (MeasurableEquiv.toLp 2 (ι → ℝ)).map_symm_map

/-- A finite fixed list of uniformly degree- and L²-bounded polynomials, read
at any canonical role of the same Gaussian pair, becomes jointly independent
of every mixed phase probe with divergent variance. -/
theorem joint_polynomial_phase_decay {I A : Type*} {L₀ : Filter I} [Fintype A]
    {ι : I → Type*} [∀ i, Fintype (ι i)]
    (J : ∀ i, Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (a b c : ∀ i, Euc (ι i))
    (hdiv : Tendsto (fun i => (‖a i+b i+c i‖^2+
        ‖a i+(J i).symm (b i)+J i (c i)‖^2)/2) L₀ atTop)
    (Q : ∀ i, A → Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (P : ∀ i, A → MvPolynomial (ι i) ℂ)
    (D : ℕ) (hD : ∀ i j, (P i j).totalDegree ≤ D)
    (M : ℝ) (hM : 0 ≤ M)
    (hM' : ∀ i j, (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) (P i j)‖^2
      ∂BKLMHermiteTensor.law (ι i)) ≤ M)
    (Φ : (A → ℂ) → ℂ) (K : ℝ≥0) (hΦ : LipschitzWith K Φ)
    (C : ℝ) (hC : ∀ y, ‖Φ y‖ ≤ C) :
    Tendsto (fun i => ∫ p : WithLp 2 (Euc (ι i) × Euc (ι i)),
      Φ (fun j => MvPolynomial.eval (fun k => (coordReadout (Q i j) p k : ℂ)) (P i j)) *
        wave (roleProbe (J i) (a i) (b i) (c i)) p
      ∂stdGaussian (WithLp 2 (Euc (ι i) × Euc (ι i)))) L₀ (𝓝 0) := by
  choose t q hq he using fun i j => polynomial_expansion (P i j) D (hD i j)
  let S := fun i => WithLp 2 (Euc (ι i) × Euc (ι i))
  let R := fun i j => coordReadout (Q i j)
  let L := fun i => roleProbe (J i) (a i) (b i) (c i)
  let G := fun i (p : S i) => Φ (fun j => series (t i j) (q i j) (R i j p))
  have hG i : Measurable (G i) := by
    exact (hΦ.continuous.comp (continuous_pi fun j =>
      (continuous_series _ _).comp (R i j).continuous)).measurable
  have hdiv' : Tendsto (fun i => ‖L i‖^2) L₀ atTop := by simpa only [L, roleProbe_norm_sq] using hdiv
  obtain ⟨η,hη,hpos,hdec⟩ :=
    BKLMPhaseDecay.finite_refresh (J := Unit) (L := L₀) (fun _ i => ‖L i‖^2) (fun _ => hdiv')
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
  have hdec' : Tendsto (fun i => Real.exp (-‖v i • L i‖^2/2)) L₀ (𝓝 0) := by
    refine (hdec ()).congr' ?_
    filter_upwards [hpos] with i hi
    dsimp [v]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hi.1.le]
  have hstable : Tendsto (fun i =>
      (K:ℝ) * (Fintype.card A : ℝ) * Real.sqrt (2*(D : ℝ)*M) * |v i| +
        C * Real.exp (-‖v i • L i‖^2/2)) L₀ (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul hv.abs).add (tendsto_const_nhds.mul hdec') :
      Tendsto _ L₀ (𝓝
        (((K:ℝ) * (Fintype.card A : ℝ) * Real.sqrt (2*(D : ℝ)*M)) * |(0 : ℝ)| + C*0)))
  have hb : ∀ᶠ i in L₀,
      ‖∫ p : S i, G i p * wave (L i) p ∂stdGaussian (S i)‖ ≤
      (K:ℝ) * (Fintype.card A : ℝ) * Real.sqrt (2*(D : ℝ)*M) * |v i| +
        C * Real.exp (-‖v i • L i‖^2/2) := by
    filter_upwards [hrv] with i hi
    apply (mixed_test_bound (L i) (r i) (v i) hi (G i) (hG i) C (fun p => hC _)).trans
    refine add_le_add ?_ le_rfl
    have hm (j : A) : (∫ x, ‖series (t i j) (q i j) x‖^2 ∂BKLMHermiteTensor.law (ι i)) ≤ M := by
      simpa only [he] using hM' i j
    exact joint_L1_bound (R i) (fun j => coordReadout_preserving (Q i j))
      (t i) (q i) D (hq i) M hM hm Φ K hΦ (r i) (v i) (Real.sqrt_nonneg _) hi
  simp_rw [he]
  change Tendsto (fun i => ∫ p : S i, G i p * wave (L i) p ∂stdGaussian (S i)) L₀ (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) hb hstable

#print axioms role_map_law
#print axioms coordReadout_preserving
#print axioms joint_polynomial_phase_decay
end BKLMRolePolynomialPhase
