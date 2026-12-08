module

public import BKLMOriginalScalarApprox

@[expose] public section


open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace BKLMScalarCylinderReadout
open BKLMActualFeatureClass BKLMFiniteSeedUpdate BKLMPrimitiveScalarBridge
open BKLMOriginalScalarApprox BKLMApproxTightExpression BKLMBoxTestStability
open BKLMCountableExpression BKLMFiniteCylinderApprox BKLMRolePolynomialPhase
open BKLMCompactPhases BKLMPairPolynomialLimit BKLMTwoPhase BKLMActualCountablePrimitives

local instance {B : Type*} [Countable B] : Countable (Multiplicative B) :=
  inferInstanceAs (Countable B)
local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩

variable {ω : ℕ → Type*} [∀ i, Fintype (ω i)] [∀ i, DecidableEq (ω i)]
local notation "V" => fun i => EuclideanSpace ℝ (ω i)
local notation "γ" => fun i : ℕ => stdGaussian (V i)
variable {B : Type*} [AddCommGroup B] [Countable B]
local notation "K" => Phase (Multiplicative B)

def phaseOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : B →+ E) (x : E) : K :=
  BKLMPhasePair.fromAddChar {
    toFun := fun c => Circle.exp ⟪r c,x⟫
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by intro a b; rw [map_add,inner_add_left,Circle.exp_add] }

omit [Countable B] in
theorem continuous_phaseOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : B →+ E) : Continuous (phaseOn r) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun x : E => Circle.exp ⟪r j.toAdd,x⟫)
  exact Circle.exp.continuous.comp (continuous_const.inner continuous_id)

omit [Countable B] in
theorem phaseOn_role {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : B →+ E) (Q : E ≃ₗᵢ[ℝ] E) (p : Seeds E) :
    phaseOn r (roleMap Q p) = phaseAt Q r p := by
  ext j
  rfl

abbrev FinFeat (N : ℕ) := Fin N × Fin 3

def fromFinite (N : ℕ) (hi : ℕ → B) (k : K) (z : FinFeat N → ℝ) : CompactFeatures :=
  (fun n => if h : n < N then ((z (⟨n,h⟩,0) : EReal),(z (⟨n,h⟩,1) : EReal)) else (0,0),
   fun n => if h : n < N then k.val (Multiplicative.ofAdd (hi n)) * Circle.exp (z (⟨n,h⟩,2)) else 1)

omit [Countable B] in
theorem continuous_fromFinite (N : ℕ) (hi : ℕ → B) :
    Continuous (fun k : K × (FinFeat N → ℝ) => fromFinite N hi k.1 k.2) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro n
    by_cases hn : n < N
    · simp only [dif_pos hn]
      exact
        ((continuous_coe_real_ereal.comp ((continuous_apply ((⟨n,hn⟩,0) : FinFeat N)).comp continuous_snd)).prodMk
         (continuous_coe_real_ereal.comp ((continuous_apply ((⟨n,hn⟩,1) : FinFeat N)).comp continuous_snd)) :
          Continuous (fun k : K × (FinFeat N → ℝ) =>
            ((k.2 (⟨n,hn⟩,0) : EReal),(k.2 (⟨n,hn⟩,1) : EReal))))
    · simpa only [fromFinite,dif_neg hn] using
        (continuous_const : Continuous (fun _ : K × (FinFeat N → ℝ) => ((0 : EReal),(0 : EReal))))
  · apply continuous_pi
    intro n
    by_cases hn : n < N
    · simp only [dif_pos hn]
      exact
        ((((continuous_apply (Multiplicative.ofAdd (hi n))).comp continuous_subtype_val).comp
          continuous_fst).mul (Circle.exp.continuous.comp ((continuous_apply ((⟨n,hn⟩,2) : FinFeat N)).comp continuous_snd)) :
          Continuous (fun k : K × (FinFeat N → ℝ) =>
            k.1.val (Multiplicative.ofAdd (hi n)) * Circle.exp (k.2 (⟨n,hn⟩,2))))
    · simpa only [fromFinite,dif_neg hn] using
        (continuous_const : Continuous (fun _ : K × (FinFeat N → ℝ) => (1 : Circle)))

abbrev RawRow := K × (Slot → ℂ)

def decodeBlock (q : Slot → ℂ) (j : ℕ) : ℝ :=
  (q ((Encodable.decode (α := Slot) j).getD ((0,0),0))).re

theorem continuous_decodeBlock : Continuous (decodeBlock : (Slot → ℂ) → (ℕ → ℝ)) :=
  continuous_pi fun j => Complex.continuous_re.comp
    (continuous_apply ((Encodable.decode (α := Slot) j).getD ((0,0),0)))

def actualRaw (U : Ultrafilter ℕ) (T : ∀ i, V i ≃ₗᵢ[ℝ] V i) (p : ℕ → Label ω)
    (r : ∀ i, B →+ V i) (i : ℕ) (x : V i) : RawRow (B := B) :=
  (phaseOn (r i) x,fun s => (BKLMCanonicalBlockArray.sequence U T
    (BKLMCanonicalLabeledPrimitives.graded U p) ⟨s.1.1,s.1.2,s.2,0⟩ i).eval x)

omit [Countable B] in
theorem actualRaw_decode (U : Ultrafilter ℕ) (T : ∀ i, V i ≃ₗᵢ[ℝ] V i) (p : ℕ → Label ω)
    (r : ∀ i, B →+ V i) (i : ℕ) (x : V i) (j : ℕ) :
    decodeBlock (actualRaw U T p r i x).2 j = blockSeq U T p j i x := rfl

def pack (x : CompactFeatures) (j : ℕ) : (EReal × EReal) × Circle := (x.1 j,x.2 j)
def unpack (x : ℕ → (EReal × EReal) × Circle) : CompactFeatures :=
  (fun j => (x j).1,fun j => (x j).2)

theorem continuous_unpack : Continuous unpack :=
  (continuous_pi fun j => continuous_fst.comp (continuous_apply j)).prodMk
    (continuous_pi fun j => continuous_snd.comp (continuous_apply j))

omit [Countable B] in
theorem scalar_approximation (U : Ultrafilter ℕ) (T : ∀ i, V i ≃ₗᵢ[ℝ] V i)
    (F : Feature ω) (lo : ℕ → ∀ i, V i) (p : ℕ → Label ω)
    (r : ∀ i, B →+ V i) (hi : ℕ → B)
    (hphase : ∀ c, ∀ᶠ i in (U : Filter ℕ), ∀ x : V i,
      phasePoint (F.phaseVector c i) x =
        Circle.exp ⟪r i (hi c),x⟫ * Circle.exp ⟪lo c i,x⟫)
    (hApprox : ∀ j, (∀ i, Measurable (value F lo j i)) ∧ Tight (U : Filter ℕ) γ (value F lo j) ∧
      Approx (U : Filter ℕ) γ (blockSeq U T p) (value F lo j))
    (a : CompactFeatures → ℝ) (ha : Continuous a) (ha' : ∀ x, a x ∈ Set.Icc 0 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : RawRow (B := B) → ℝ, Continuous b ∧ (∀ x, b x ∈ Set.Icc 0 1) ∧
      ∀ᶠ i in (U : Filter ℕ), (∫ x, |a (readFeatures ω F i x)-b (actualRaw U T p r i x)| ∂γ i) < ε := by
  obtain ⟨N,hN⟩ := finite_coordinates (ha.comp continuous_unpack) (ε/3) (by positivity)
  let c : FinFeat N → ℕ := fun j => Nat.pair j.1.val j.2.val
  let test : K × (FinFeat N → ℝ) → ℝ := fun w => a (fromFinite N hi w.1 w.2)
  have htest : Continuous test := ha.comp (continuous_fromFinite N hi)
  obtain ⟨e,he⟩ := expectation_control htest (fun x => ha' _) (fun i => phaseOn (r i))
    (fun i => (continuous_phaseOn (r i)).measurable) (fun j => value F lo (c j))
    (fun j => (hApprox (c j)).1) (fun j => (hApprox (c j)).2.1)
    (measurable_blockSeq U T p) (fun j => (hApprox (c j)).2.2) (ε/3) (by positivity)
  let b : RawRow (B := B) → ℝ :=
    fun z => test (z.1,fun j => (e j).eval (decodeBlock z.2))
  have hb : Continuous b := htest.comp (continuous_fst.prodMk (continuous_pi fun j =>
    (e j).continuous_eval.comp (continuous_decodeBlock.comp continuous_snd)))
  refine ⟨b,hb,fun _ => ha' _,?_⟩
  have hphase' : ∀ᶠ i in (U : Filter ℕ), ∀ j : Fin N, ∀ x : V i,
      phasePoint (F.phaseVector j.val i) x =
        Circle.exp ⟪r i (hi j.val),x⟫ * Circle.exp ⟪lo j.val i,x⟫ :=
    eventually_all.2 fun j => hphase j.val
  filter_upwards [he,hphase'] with i hI hP
  let mid : V i → ℝ := fun x => test (phaseOn (r i) x,fun j => value F lo (c j) i x)
  have hmid : Measurable mid := htest.measurable.comp ((continuous_phaseOn (r i)).measurable.prodMk
    (measurable_pi_lambda _ fun j => (hApprox (c j)).1 i))
  have herr (x : V i) : |a (readFeatures ω F i x)-mid x| < ε/3 := by
    have hxy (n : ℕ) (hn : n < N) :
        pack (readFeatures ω F i x) n =
        pack (fromFinite N hi (phaseOn (r i) x) (fun j => value F lo (c j) i x)) n := by
      obtain ⟨h₀,h₁,h₂⟩ := actual_coordinates F lo n i x
      simp only [pack,readFeatures,fromFinite,dif_pos hn,c,show ((0 : Fin 3) : ℕ) = 0 from rfl,
        show ((1 : Fin 3) : ℕ) = 1 from rfl,show ((2 : Fin 3) : ℕ) = 2 from rfl]
      rw [h₀,h₁,h₂,hP ⟨n,hn⟩]
      rfl
    exact hN (pack (readFeatures ω F i x))
      (pack (fromFinite N hi (phaseOn (r i) x) (fun j => value F lo (c j) i x))) hxy
  have bM : Measurable (fun x => b (actualRaw U T p r i x)) := hb.measurable.comp
    ((continuous_phaseOn (r i)).measurable.prodMk (measurable_pi_lambda _ fun s =>
      (BKLMCanonicalBlockArray.sequence U T (BKLMCanonicalLabeledPrimitives.graded U p)
        ⟨s.1.1,s.1.2,s.2,0⟩ i).measurable_eval.complex_ofReal))
  have aM : Measurable (fun x => a (readFeatures ω F i x)) := ha.measurable.comp
    (measurable_readFeatures ω F i)
  have h1 : Integrable (fun x => |a (readFeatures ω F i x)-mid x|) (γ i) := by
    apply Integrable.of_bound (aM.sub hmid).abs.aestronglyMeasurable (ε/3)
    filter_upwards with x
    simpa only [Real.norm_eq_abs,abs_abs,Pi.sub_apply] using (herr x).le
  have h2 : Integrable (fun x => |mid x-b (actualRaw U T p r i x)|) (γ i) := by
    apply Integrable.of_bound (hmid.sub bM).abs.aestronglyMeasurable 1
    filter_upwards with x
    have hx : mid x ∈ Set.Icc 0 1 := ha' _
    have hy : b (actualRaw U T p r i x) ∈ Set.Icc 0 1 := ha' _
    change ‖|mid x-b (actualRaw U T p r i x)|‖ ≤ 1
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have htri (x : V i) : |a (readFeatures ω F i x)-b (actualRaw U T p r i x)| ≤
      |a (readFeatures ω F i x)-mid x|+|mid x-b (actualRaw U T p r i x)| := by
    have hh := abs_add_le (a (readFeatures ω F i x)-mid x) (mid x-b (actualRaw U T p r i x))
    rw [show (a (readFeatures ω F i x)-mid x)+(mid x-b (actualRaw U T p r i x)) =
      a (readFeatures ω F i x)-b (actualRaw U T p r i x) by ring] at hh
    exact hh
  have h3 : Integrable (fun x => |a (readFeatures ω F i x)-b (actualRaw U T p r i x)|) (γ i) :=
    (h1.add h2).mono' ((aM.sub bM).abs.aestronglyMeasurable) (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs,abs_abs,Pi.add_apply] using htri x)
  have hbound := integral_mono h1 (integrable_const (ε/3)) (fun x => (herr x).le)
  have hc : (∫ x, |mid x-b (actualRaw U T p r i x)| ∂γ i) < ε/3 := by
    have hEq (x : V i) : b (actualRaw U T p r i x) =
        test (phaseOn (r i) x, fun j => BKLMCountableExpression.read (blockSeq U T p) (e j) i x) := by
      unfold b
      change test (phaseOn (r i) x,fun j => (e j).eval (decodeBlock (actualRaw U T p r i x).2)) = _
      rw [show decodeBlock (actualRaw U T p r i x).2 = (fun j => blockSeq U T p j i x) from
        funext (actualRaw_decode U T p r i x)]
      rfl
    simpa only [mid,hEq] using hI
  have H := integral_mono h3 (h1.add h2) htri
  have hIeq := integral_add h1 h2
  simp only [Pi.add_apply] at H
  rw [hIeq] at H
  simp at hbound
  linarith

#print axioms scalar_approximation
end BKLMScalarCylinderReadout
