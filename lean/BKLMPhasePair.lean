module

public import BKLMCompactPhases
public import BKLMPhaseJointLaw
public import BKLMTwoPhase

@[expose] public section


open BoundedContinuousFunction MeasureTheory
open scoped BoundedContinuousFunction

noncomputable section
namespace BKLMPhasePair
open BKLMCompactPhases

variable {G : Type*} [Group G]

/-- Pull back a character along a frequency homomorphism. -/
def precomp (s : G →* G) (x : Phase G) : Phase G := by
  refine ⟨x.val ∘ s, ?_⟩
  change x.val (s 1) = 1 ∧ ∀ a b, x.val (s (a*b)) = x.val (s a) * x.val (s b)
  simp [x.property.1, x.property.2]

theorem continuous_precomp (s : G →* G) : Continuous (precomp s) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply (s i)).comp continuous_subtype_val

/-- The third phase is read continuously from the common base and shift. -/
def readout (s : G →* G) (x : Phase G × Phase G) : Phase G × Phase G × Phase G :=
  (x.1, x.1*x.2, x.1*precomp s x.2)

theorem continuous_readout (s : G →* G) : Continuous (readout s) :=
  continuous_fst.prodMk ((continuous_fst.mul continuous_snd).prodMk
    (continuous_fst.mul ((continuous_precomp s).comp continuous_snd)))

def fromAddChar {A : Type*} [AddCommGroup A] (P : AddChar A Circle) : Phase (Multiplicative A) :=
  ⟨fun g => P g.toAdd, P.map_zero_eq_one, fun a b => P.map_add_eq_mul a.toAdd b.toAdd⟩

/-- The phase-pair model represents all three phase roles exactly at each
index whenever the cyclic resonance holds, not just in the weak limit. -/
theorem readout_exact {A : Type*} [AddCommGroup A]
    (T : A →+ A) (h3 : ∀ a, T (T (T a)) = a)
    (hs : ∀ a, a + T a + T (T a) = 0)
    (P₀ P₁ P₂ : AddChar A Circle)
    (h : ∀ a, P₀ a * P₁ (T a) * P₂ (T (T a)) = 1) :
    readout (-(T.comp T)).toMultiplicative (fromAddChar P₀, fromAddChar (P₁ / P₀)) =
      (fromAddChar P₀, fromAddChar P₁, fromAddChar P₂) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply Subtype.ext
    funext a
    change P₀ a.toAdd * (P₁ / P₀) a.toAdd = P₁ a.toAdd
    rw [AddChar.div_apply, AddChar.map_neg_eq_inv, ← mul_assoc,
      mul_comm (P₀ a.toAdd) (P₁ a.toAdd), mul_assoc, mul_inv_cancel, mul_one]
  · apply Subtype.ext
    funext a
    exact (BKLMTwoPhase.third_phase T h3 hs P₀ P₁ P₂ h a.toAdd).symm

def evalPair : G × G →* ((Phase G × Phase G) →ᵇ ℂ) where
  toFun g := (evaluation g.1).compContinuous ⟨Prod.fst, continuous_fst⟩ *
    (evaluation g.2).compContinuous ⟨Prod.snd, continuous_snd⟩
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_mul_mul_comm]

@[simp] theorem evalPair_apply (g : G × G) (x : Phase G × Phase G) :
    evalPair g x = evaluation g.1 x.1 * evaluation g.2 x.2 := rfl

theorem evalPair_star (g : G × G) : star (evalPair g) = evalPair g⁻¹ := by
  ext x
  simp only [star_apply, evalPair_apply, star_mul, Prod.fst_inv, Prod.snd_inv]
  have h₁ := DFunLike.congr_fun (evaluation_star g.1) x.1
  have h₂ := DFunLike.congr_fun (evaluation_star g.2) x.2
  simp only [star_apply] at h₁ h₂
  rw [h₁,h₂,mul_comm]

theorem evalPair_sep (x y : Phase G × Phase G) (hxy : x ≠ y) :
    ∃ g : G × G, evalPair g x ≠ evalPair g y := by
  by_cases h : x.1 = y.1
  · obtain ⟨g,hg⟩ := evaluation_sep x.2 y.2 (fun hh => hxy (Prod.ext h hh))
    exact ⟨(1,g), by simpa using hg⟩
  · obtain ⟨g,hg⟩ := evaluation_sep x.1 y.1 h
    exact ⟨(g,1), by simpa using hg⟩

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y]

/-- The full two-phase/observable Fourier tests imply two independent
copies of the phase marginal, independent jointly of the observables. -/
theorem pair_factor [Countable G]
    (hy : ∀ x y : Y, x ≠ y → ∃ f : Y →ᵇ ℂ, f x ≠ f y)
    (μ : Measure (Phase G)) [IsProbabilityMeasure μ]
    (ξ : Measure ((Phase G × Phase G) × Y)) [IsFiniteMeasure ξ]
    (hμ : ∀ g ≠ 1, ∫ x, evaluation g x ∂μ = 0)
    (hξ : ∀ g : G × G, g ≠ 1 → ∀ f : Y →ᵇ ℂ, ∫ p, evalPair g p.1 * f p.2 ∂ξ = 0) :
    ξ = (μ.prod μ).prod (ξ.map Prod.snd) := by
  apply BKLMPhaseJointLaw.factor_of_mixed_zero evalPair evalPair_star evalPair_sep hy (μ.prod μ) ξ _ hξ
  intro g hg
  simp_rw [evalPair_apply]
  rw [integral_prod_mul]
  by_cases h : g.1 = 1
  · have hn : g.2 ≠ 1 := fun hh => hg (Prod.ext h hh)
    rw [hμ _ hn, mul_zero]
  · rw [hμ _ h, zero_mul]

#print axioms readout_exact
#print axioms continuous_readout
#print axioms pair_factor
end BKLMPhasePair
