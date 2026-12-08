module

public import BKLMFiniteSeedUpdate

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace BKLMSeedScore
open BKLMFiniteSeedUpdate BKLMHilbertSeedResidualWitness

variable {I : Type*} (ι : I → Type*) [∀ i, Fintype (ι i)]
abbrev Samples := ∀ i, EuclideanSpace ℝ (ι i) → ℝ
abbrev Rotation := ∀ i, EuclideanSpace ℝ (ι i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι i)

def realTriple (J : Rotation ι) (u : Samples ι) (i : I) : ℝ :=
  (triple (J i) (fun x => (u i x : ℂ))).re

theorem triple_im_zero (J : Rotation ι) (u : Samples ι) (i : I) :
    (triple (J i) (fun x => (u i x : ℂ))).im = 0 := by
  unfold triple
  have h (x : WithLp 2 (EuclideanSpace ℝ (ι i) × EuclideanSpace ℝ (ι i))) :
      ((u i (BKLMRolePolynomialPhase.roleMap (LinearIsometryEquiv.refl ℝ _) x) : ℂ) *
        (u i (BKLMRolePolynomialPhase.roleMap (J i) x) : ℂ) *
        (u i (BKLMRolePolynomialPhase.roleMap (J i).symm x) : ℂ)) =
      (↑(u i (BKLMRolePolynomialPhase.roleMap (LinearIsometryEquiv.refl ℝ _) x) *
        u i (BKLMRolePolynomialPhase.roleMap (J i) x) *
        u i (BKLMRolePolynomialPhase.roleMap (J i).symm x)) : ℂ) := by push_cast; rfl
  simp_rw [h, integral_complex_ofReal]
  exact Complex.ofReal_im _

theorem triple_norm_eq_abs (J : Rotation ι) (f a : Samples ι) (i : I) :
    ‖triple (J i) (fun x => (f i x : ℂ)) - triple (J i) (fun x => (a i x : ℂ))‖ =
      |realTriple ι J f i - realTriple ι J a i| := by
  have h (u : Samples ι) :
      ((realTriple ι J u i : ℝ) : ℂ) = triple (J i) (fun x => (u i x : ℂ)) := by
    apply Complex.ext
    · simp [realTriple]
    · rw [Complex.ofReal_im, triple_im_zero ι J u i]
  rw [← h f, ← h a, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

variable {ι}
theorem eventual_update {l : Filter I} {S : Set (Samples ι)} (J : Rotation ι)
    (hJ : ∀ i x, x + J i x + (J i).symm x = 0)
    (f : Samples ι) (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1)
    (hS : ∀ a ∈ S, (∀ i, Measurable (a i)) ∧ (∀ i x, a i x ∈ Set.Icc 0 1))
    (hclosed : ∀ (a : Samples ι) (_ha : a ∈ S) (R b : ℝ) (_ : 0 < R) (D : ℕ)
      (ξ : ∀ i, ι i → ℝ) (p : ∀ i, MvPolynomial (ι i) ℂ),
      (∀ i, degreeWitness D (p i) ∧ energy (p i) ≤ 1) →
      (fun i => update R b (ξ i) (p i) (a i)) ∈ S) :
    ∀ ε > 0, ∃ d > 0, ∀ a ∈ S,
      (∀ᶠ i in l, ε ≤ |realTriple ι J f i-realTriple ι J a i|) →
      ∃ a' ∈ S, ∀ᶠ i in l, loss (f i) (a' i) ≤ loss (f i) (a i) - d := by
  classical
  intro ε hε
  obtain ⟨D,b,R,hb,hR,H⟩ := finite_seed_update ε hε
  refine ⟨b ^ 2 / 4,by positivity,?_⟩
  intro a ha hlarge
  have wit (i : I) : ∃ (ξ : ι i → ℝ) (p : MvPolynomial (ι i) ℂ),
      (degreeWitness D p ∧ energy p ≤ 1) ∧
      (ε ≤ |realTriple ι J f i-realTriple ι J a i| →
        loss (f i) (update R b ξ p (a i)) ≤ loss (f i) (a i) - b^2/4) := by
    by_cases hi : ε ≤ |realTriple ι J f i-realTriple ι J a i|
    · rw [← triple_norm_eq_abs ι] at hi
      obtain ⟨ξ,p,hD,hp,hl⟩ := H (ι i) (J i) (hJ i) (f i) (a i) (hf i) ((hS a ha).1 i)
        (hf' i) ((hS a ha).2 i) hi
      exact ⟨ξ,p,⟨hD,hp⟩,fun _ => hl⟩
    · exact ⟨0,0,⟨degreeWitness_zero D,by rw [energy_zero]; norm_num⟩,fun h => (hi h).elim⟩
  choose ξ p hp using wit
  exact ⟨_,hclosed a ha R b hR D ξ p (fun i => (hp i).1),
    hlarge.mono fun i hi => (hp i).2 hi⟩

/-- Exact characteristic equality of triple counts, once the explicitly specified
finite-feature class and its selected compact readouts are supplied. -/
theorem actual_triple_agrees {l : Filter I} [l.NeBot] {S : Set (Samples ι)}
    (J : Rotation ι) (hJ : ∀ i x, x + J i x + (J i).symm x = 0)
    (f : Samples ι) (hf : ∀ i, Measurable (f i)) (hf' : ∀ i x, f i x ∈ Set.Icc 0 1)
    (hS : ∀ a ∈ S, (∀ i, Measurable (a i)) ∧ (∀ i x, a i x ∈ Set.Icc 0 1))
    (hclosed : ∀ (a : Samples ι) (_ha : a ∈ S) (R b : ℝ) (_ : 0 < R) (D : ℕ)
      (ξ : ∀ i, ι i → ℝ) (p : ∀ i, MvPolynomial (ι i) ℂ),
      (∀ i, degreeWitness D (p i) ∧ energy (p i) ≤ 1) →
      (fun i => update R b (ξ i) (p i) (a i)) ∈ S)
    (score : S → ℝ) (m orig approx : ℝ) (a : ℕ → S)
    (hlow : ∀ z, m ≤ score z)
    (hscore : ∀ z, Tendsto (fun i => loss (f i) (z.1 i)) l (𝓝 (score z)))
    (hnear : Tendsto (score ∘ a) atTop (𝓝 m))
    (hOrig : Tendsto (realTriple ι J f) l (𝓝 orig))
    (v : ℕ → ℝ) (hval : ∀ n, Tendsto (realTriple ι J (a n).1) l (𝓝 (v n)))
    (hv : Tendsto v atTop (𝓝 approx)) : orig = approx := by
  apply BKLMCharacteristicScore.limit_agrees
    (fun z i => loss (f i) (z.1 i)) (fun z : S => realTriple ι J z.1)
    score (realTriple ι J f) m orig approx a hlow hscore hnear hOrig v hval hv
  intro ε hε
  obtain ⟨d,hd,H⟩ := eventual_update J hJ f hf hf' hS hclosed (l := l) ε hε
  refine ⟨d,hd,?_⟩
  intro z hz
  obtain ⟨a',ha',hh⟩ := H z.1 z.2 hz
  exact ⟨⟨a',ha'⟩,hh⟩

#print axioms actual_triple_agrees
end BKLMSeedScore
