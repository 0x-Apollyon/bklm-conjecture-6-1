module

public import BKLMCompat
public import BKLMPhaseWeakLimit
public import BKLMRolePolynomialPhase
public import Mathlib.Topology.Algebra.MvPolynomial
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


open MeasureTheory ProbabilityTheory Filter BoundedContinuousFunction
open scoped RealInnerProductSpace BoundedContinuousFunction Topology NNReal

noncomputable section
namespace BKLMPairPolynomialLimit
open BKLMTwoPhase BKLMCompactPhases BKLMPhasePair BKLMRolePolynomialPhase

abbrev Seeds (E : Type*) := WithLp 2 (E × E)

local instance {B : Type*} [Countable B] : Countable (Multiplicative B) :=
  inferInstanceAs (Countable B)

section Readout
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Type*} [AddCommGroup B]

def phaseAt (q : E ≃ₗᵢ[ℝ] E) (r : B →+ E) (p : Seeds E) : Phase (Multiplicative B) :=
  fromAddChar ((rolePhase q p).compAddMonoidHom r)

theorem continuous_phaseAt (q : E ≃ₗᵢ[ℝ] E) (r : B →+ E) : Continuous (phaseAt q r) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  change Continuous (fun p : Seeds E => Circle.exp ⟪r a.toAdd, roleMap q p⟫)
  exact Circle.exp.continuous.comp (continuous_const.inner (roleMap q).continuous)

def twoPhaseAt (q : E ≃ₗᵢ[ℝ] E) (r : B →+ E) (p : Seeds E) :
    Phase (Multiplicative B) × Phase (Multiplicative B) :=
  (phaseAt (LinearIsometryEquiv.refl ℝ E) r p,
    phaseAt q r p / phaseAt (LinearIsometryEquiv.refl ℝ E) r p)

theorem continuous_twoPhaseAt (q : E ≃ₗᵢ[ℝ] E) (r : B →+ E) : Continuous (twoPhaseAt q r) :=
  (continuous_phaseAt _ _).prodMk ((continuous_phaseAt _ _).div' (continuous_phaseAt _ _))

theorem eval_twoPhaseAt (J : E ≃ₗᵢ[ℝ] E) (r : B →+ E)
    (g : Multiplicative B × Multiplicative B) (p : Seeds E) :
    evalPair g (twoPhaseAt J r p) = BKLMJointPhaseRefresh.wave
      (BKLMJointPhaseRefresh.roleProbe J (r (g.1.toAdd-g.2.toAdd)) (r g.2.toAdd) 0) p := by
  rw [map_sub]
  change (rolePhase (LinearIsometryEquiv.refl ℝ E) p (r g.1.toAdd) : ℂ) *
    ((rolePhase J p (r g.2.toAdd) / rolePhase (LinearIsometryEquiv.refl ℝ E) p (r g.2.toAdd) : Circle) : ℂ) = _
  have hh := pair_probe_wave J p (r g.1.toAdd) (r g.2.toAdd)
  simpa only [Circle.coe_mul, AddChar.div_apply'] using hh

/-- Exact finite-index readout on the high frequency group, with the
actual representative maps intertwining the inverse Gaussian rotation. -/
theorem gaussian_readout (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x, J.symm (J.symm x) = J x)
    (hS : ∀ x, x + J.symm x + J x = 0)
    (T : B →+ B) (h3 : ∀ a, T (T (T a)) = a)
    (hTs : ∀ a, a + T a + T (T a) = 0)
    (r : B →+ E) (hr : ∀ a, r (T a) = J.symm (r a)) (p : Seeds E) :
    readout (-(T.comp T)).toMultiplicative (twoPhaseAt J r p) =
      (phaseAt (LinearIsometryEquiv.refl ℝ E) r p, phaseAt J r p, phaseAt J.symm r p) := by
  let P₀ := (rolePhase (LinearIsometryEquiv.refl ℝ E) p).compAddMonoidHom r
  let P₁ := (rolePhase J p).compAddMonoidHom r
  let P₂ := (rolePhase J.symm p).compAddMonoidHom r
  have hr₀ (a : B) : P₀ a * P₁ (T a) * P₂ (T (T a)) = 1 := by
    dsimp [P₀,P₁,P₂]
    change rolePhase _ p (r a) * rolePhase J p (r (T a)) *
      rolePhase J.symm p (r (T (T a))) = 1
    simp only [hr]
    exact gaussian_resonance J hJ hS p (r a)
  have hdiv : fromAddChar (P₁ / P₀) = fromAddChar P₁ / fromAddChar P₀ := by
    apply Subtype.ext
    funext a
    change (P₁ / P₀) a.toAdd = P₁ a.toAdd / P₀ a.toAdd
    rw [AddChar.div_apply']
  have hh := readout_exact T h3 hTs P₀ P₁ P₂ hr₀
  rw [hdiv] at hh
  exact hh

end Readout

section Laws
variable {B A ι : Type*} [AddCommGroup B] [Countable B] [Countable A] [Fintype ι]
local notation "H" => Phase (Multiplicative B)
local notation "Z" => (H × H) × (A → ℂ)

def observe (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (P : A → MvPolynomial ι ℂ)
    (p : Seeds (Euc ι)) (a : A) : ℂ :=
  MvPolynomial.eval (fun k => (coordReadout (Q a) p k : ℂ)) (P a)

omit [Countable A] in
theorem continuous_observe (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (P : A → MvPolynomial ι ℂ) :
    Continuous (observe Q P) := by
  apply continuous_pi
  intro a
  exact (MvPolynomial.continuous_eval (P a)).comp <| continuous_pi fun k =>
    Complex.continuous_ofReal.comp ((continuous_apply k).comp (coordReadout (Q a)).continuous)

def observationLaw (J : Euc ι ≃ₗᵢ[ℝ] Euc ι) (r : B →+ Euc ι)
    (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (P : A → MvPolynomial ι ℂ) : ProbabilityMeasure Z :=
  ProbabilityMeasure.map (⟨stdGaussian (Seeds (Euc ι)), inferInstance⟩ : ProbabilityMeasure (Seeds (Euc ι)))
    ((continuous_twoPhaseAt J r).prodMk (continuous_observe Q P)).measurable.fn

theorem observationLaw_map (J : Euc ι ≃ₗᵢ[ℝ] Euc ι) (r : B →+ Euc ι)
    (Q : A → Euc ι ≃ₗᵢ[ℝ] Euc ι) (P : A → MvPolynomial ι ℂ) :
    (observationLaw J r Q P : Measure Z) =
      (stdGaussian (Seeds (Euc ι))).map (fun p => (twoPhaseAt J r p, observe Q P p)) := by
  rfl
end Laws

/-- If a simultaneous weak limit of the actual Gaussian phases and countable
polynomial observations is supplied, its two phase factors are Haar and
independent of the entire observation law. Bounds can vary by coordinate,
and no independence of the finite Gaussian readouts is assumed. -/
theorem gaussian_polynomial_phase_factor {B A I : Type*} [AddCommGroup B] [Countable B]
    [Countable A] {ι : I → Type*} [∀ i, Fintype (ι i)]
    {L : Filter I} [L.NeBot]
    (J : ∀ i, Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i))
    (hS : ∀ i x, x + (J i).symm x + J i x = 0)
    (r : ∀ i, B →+ Euc (ι i)) (hr : ∀ a ≠ 0, Tendsto (fun i => ‖r i a‖) L atTop)
    (Q : ∀ i, A → Euc (ι i) ≃ₗᵢ[ℝ] Euc (ι i)) (P : ∀ i, A → MvPolynomial (ι i) ℂ)
    (D : A → ℕ) (hD : ∀ i a, (P i a).totalDegree ≤ D a)
    (M : A → ℝ) (hM : ∀ a, 0 ≤ M a)
    (hM' : ∀ i a, (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ)) (P i a)‖^2
        ∂BKLMHermiteTensor.law (ι i)) ≤ M a)
    (ξ : ProbabilityMeasure ((Phase (Multiplicative B) × Phase (Multiplicative B)) × (A → ℂ)))
    (hlim : Tendsto (fun i => observationLaw (J i) (r i) (Q i) (P i)) L (𝓝 ξ)) :
    let μ := ξ.toMeasure.map (fun p : (Phase (Multiplicative B) × Phase (Multiplicative B)) × (A → ℂ) => p.1.1)
    μ.IsHaarMeasure ∧ ξ.toMeasure = (μ.prod μ).prod (ξ.toMeasure.map Prod.snd) := by
  refine BKLMPhaseWeakLimit.haar_factor_of_weak_limit (ξ := ξ) _ hlim ?_
  intro g hg n j f hf
  obtain ⟨K,hK⟩ := hf
  let D' := ∑ a : Fin n, D (j a)
  let M' := ∑ a : Fin n, M (j a)
  have hD' (i : I) (a : Fin n) : (P i (j a)).totalDegree ≤ D' :=
    (hD i (j a)).trans (Finset.single_le_sum (f := fun b => D (j b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  have hM₀ : 0 ≤ M' := Finset.sum_nonneg (fun a _ => hM (j a))
  have hM₁ (i : I) (a : Fin n) : (∫ x, ‖MvPolynomial.eval (fun k => (x k : ℂ))
          (P i (j a))‖^2 ∂BKLMHermiteTensor.law (ι i)) ≤ M' :=
    (hM' i (j a)).trans (Finset.single_le_sum (fun a _ => hM (j a)) (Finset.mem_univ a))
  have hg' : (g.1.toAdd,g.2.toAdd) ≠ ((0:B),0) := by
    intro he
    apply hg
    exact Prod.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hdiv := BKLMTwoPhase.variance_tendsto J hS r hr _ _ hg'
  simp only [BKLMJointPhaseRefresh.roleProbe_norm_sq] at hdiv
  have hh := joint_polynomial_phase_decay J
    (fun i => r i (g.1.toAdd-g.2.toAdd)) (fun i => r i g.2.toAdd) (fun _ => 0) hdiv
    (fun i a => Q i (j a)) (fun i a => P i (j a)) D' hD' M' hM₀ hM₁
    f K hK ‖f‖ f.norm_coe_le_norm
  simp_rw [observationLaw_map]
  convert hh using 2
  rename_i i
  have hc := (continuous_twoPhaseAt (J i) (r i)).prodMk
    (continuous_observe (Q i) (P i))
  have hf₁ : Continuous (fun p : (Phase (Multiplicative B) × Phase (Multiplicative B)) × (A → ℂ) => evalPair g p.1 * f (fun k => p.2 (j k))) :=
    ((evalPair g).continuous.comp continuous_fst).mul
      (f.continuous.comp ((BKLMCylinderTests.read j).continuous.comp continuous_snd))
  rw [integral_map hc.measurable.aemeasurable hf₁.measurable.aestronglyMeasurable]
  simp_rw [eval_twoPhaseAt]
  apply integral_congr_ae
  filter_upwards [] with p
  exact mul_comm _ _

#print axioms gaussian_readout
#print axioms observationLaw_map
#print axioms gaussian_polynomial_phase_factor
end BKLMPairPolynomialLimit
