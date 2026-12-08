module

public import BKLMCompat
public import BKLMWickProperCLT
public import BKLMPrimitiveWeakIdentification

@[expose] public section


open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BKLMWickWeakLimit
open BKLMWickPureTensor BKLMWickProbeMean BKLMPlaneWaveStein
open BKLMGradientProperFlattening BKLMWickProperCLT

variable {L K : Type*} [Fintype K] (δ : L → Type*) [∀ i, Fintype (δ i)]
variable [∀ i, DecidableEq (δ i)] (A : L → K → Type*) [∀ i j, Fintype (A i j)]
local notation "V" => fun i => EuclideanSpace ℝ (δ i)
local notation "E" => EuclideanSpace ℝ K
local notation "γ" => fun i => stdGaussian (V i)

def observe (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i) (i : L)
    (x : V i) : E :=
  WithLp.toLp 2 (fun j => wick (p j+1) (c i j) (u i j) x)

omit [∀ i, DecidableEq (δ i)] in
theorem observe_measurable (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i)
    (i : L) : Measurable (observe δ A p c u i) := by
  apply (PiLp.continuous_toLp _ _).measurable.comp
  apply Measurable.of_eval
  intro j
  unfold wick
  apply Finset.measurable_sum
  intro k _
  apply measurable_const.mul
  change Measurable (fun x : V i => BKLMWickJetLeibniz.direction (p j+1) (u i j k) x)
  simp_rw [← BKLMWickGradientPolynomial.jetPolynomial_eval]
  exact ((MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp _ _)).measurable

def jointLaw (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i) (i : L) :
    ProbabilityMeasure E :=
  ProbabilityMeasure.map ⟨γ i, inferInstance⟩ (observe_measurable δ A p c u i).fn

def weights (q : StrongDual ℝ E) : K → ℝ :=
  ((InnerProductSpace.toDual ℝ E).symm q).ofLp

omit [∀ i, DecidableEq (δ i)] in
theorem probe_eq (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i)
    (q : StrongDual ℝ E) (i : L) (x : V i) :
    q (observe δ A p c u i x) = probe p (c i) (u i) (weights q) x := by
  conv_lhs => rw [← (InnerProductSpace.toDual ℝ E).apply_symm_apply q,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial,observe,WithLp.ofLp_toLp,probe,weights]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Identify any existing weak limit of the actual finite Wick vectors on
joint Gaussian seeds, including singular target covariance. Proper
flattenings and the exact limiting second moments are the inputs. -/
theorem identify_joint_law (p : K → ℕ) (c : ∀ i j, A i j → ℝ) (u : ∀ i j, A i j → V i)
    {F : Filter L} [F.NeBot] (ν G : ProbabilityMeasure E)
    (hlim : Tendsto (jointLaw δ A p c u) F (𝓝 ν))
    (v : StrongDual ℝ E → ℝ)
    (hG : ∀ q, charFunDual G.toMeasure q = (Real.exp (-(v q / 2)) : ℂ))
    (hv : ∀ q, Tendsto
      (fun i => ∫ x, (probe p (c i) (u i) (weights q) x)^2 ∂γ i) F (𝓝 (v q)))
    (κ : L → ℝ) (hκ : Tendsto κ F (𝓝 0)) (B : ℝ) (hB : 0 ≤ B)
    (hflat : ∀ i j a r, p j=a+r → 0<a →
      operatorBound a (r+1) (tensor (a+(r+1)) (c i j) (u i j)) (κ i))
    (hnorm : ∀ i j a r, p j=a+r → ∑ z, (tensor (a+(r+1)) (c i j) (u i j) z)^2 ≤ B) :
    ν = G := by
  apply Subtype.ext
  let : IsProbabilityMeasure ν.toMeasure := ν.prop
  let : IsProbabilityMeasure G.toMeasure := G.prop
  change ν.toMeasure = G.toMeasure
  apply Measure.ext_of_charFunDual
  funext q
  have H (i : L) : charFunDual (jointLaw δ A p c u i).toMeasure q =
      characteristic (γ i) (probe p (c i) (u i) (weights q)) 1 := by
    change charFunDual ((γ i).map (observe δ A p c u i)) q = _
    rw [charFunDual_apply, integral_map (observe_measurable δ A p c u i).aemeasurable]
    · simp_rw [probe_eq δ A p c u q i]
      simp [characteristic,wave]
    · exact (continuous_wave.comp q.continuous).measurable.aestronglyMeasurable
  have hweak := BKLMPrimitiveWeakIdentification.weak_charFunDual hlim q
  simp_rw [H] at hweak
  have hchar := proper_characteristic_limit δ A p c u (weights q) (v q) 1 zero_le_one
    (hv q) κ hκ B hB hflat hnorm
  rw [hG]
  apply tendsto_nhds_unique hweak
  simpa using hchar

#print axioms identify_joint_law
end BKLMWickWeakLimit
